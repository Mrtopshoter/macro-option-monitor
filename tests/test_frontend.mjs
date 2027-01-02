import test from 'node:test';
import assert from 'node:assert/strict';
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import vm from 'node:vm';

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const REPO_ROOT = path.resolve(__dirname, '..');
const MACRO_HTML_PATH = path.resolve(REPO_ROOT, 'index.html');

const MACRO_HTML = fs.readFileSync(MACRO_HTML_PATH, 'utf8');

// Normalize objects/arrays created inside vm.runInNewContext to host realm prototypes for deepStrictEqual
const toHost = (v) => structuredClone(v);

// =============================================================================
// Helpers: Script Extraction & Lightweight Offline DOM Harness for vm Contexts
// =============================================================================

function extractMacroParts() {
  const dataMatch = MACRO_HTML.match(
    /\/\* __EMBEDDED_DATA_START__ \*\/([\s\S]*?)\/\* __EMBEDDED_DATA_END__ \*\//
  );
  assert.ok(dataMatch, 'Failed to locate embedded market data block in index.html');

  const coreMatch = MACRO_HTML.match(
    /<script id="macro-core-script">([\s\S]*?)<\/script>/
  );
  assert.ok(coreMatch, 'Failed to locate #macro-core-script in index.html');

  const appMatch = MACRO_HTML.match(
    /<script id="macro-app-script">([\s\S]*?)<\/script>/
  );
  assert.ok(appMatch, 'Failed to locate #macro-app-script in index.html');

  const themeInitMatch = MACRO_HTML.match(
    /<script id="macro-theme-init-script">([\s\S]*?)<\/script>/
  );
  assert.ok(themeInitMatch, 'Failed to locate #macro-theme-init-script in index.html');

  return {
    themeInitScript: themeInitMatch[1],
    dataScript: dataMatch[1],
    coreScript: coreMatch[1],
    appScript: appMatch[1]
  };
}

function loadMacroCore() {
  const { dataScript, coreScript } = extractMacroParts();
  const sandbox = {
    console,
    Date,
    Math,
    Intl,
    JSON,
    Number,
    String,
    Boolean,
    Array,
    Object,
    Set,
    Map,
    RegExp,
    Error,
    RangeError,
    TypeError,
    isFinite,
    isNaN,
    parseFloat,
    parseInt
  };
  sandbox.window = sandbox;
  sandbox.globalThis = sandbox;
  vm.runInNewContext(dataScript, sandbox, { filename: 'index.html#embedded-data' });
  vm.runInNewContext(coreScript, sandbox, { filename: 'index.html#macro-core' });
  return {
    Core: sandbox.__MACRO_CORE__,
    embeddedData: structuredClone(sandbox.__INITIAL_MARKET_DATA__)
  };
}

const VOID_TAGS = new Set([
  'area', 'base', 'br', 'col', 'embed', 'hr', 'img', 'input',
  'link', 'meta', 'param', 'source', 'track', 'wbr'
]);

function camelToDataAttr(prop) {
  return 'data-' + prop.replace(/[A-Z]/g, (m) => '-' + m.toLowerCase());
}

function dataAttrToCamel(attr) {
  return attr.slice(5).replace(/-([a-z])/g, (_, c) => c.toUpperCase());
}

function matchesSimpleSelector(el, sel) {
  if (!el || el.nodeType !== 1) return false;
  let rest = sel.trim();
  if (!rest) return false;

  // Tag prefix
  const tagM = /^[a-zA-Z][a-zA-Z0-9-]*/.exec(rest);
  if (tagM) {
    if (el.tagName !== tagM[0].toUpperCase()) return false;
    rest = rest.slice(tagM[0].length);
  }

  while (rest.length > 0) {
    if (rest[0] === '#') {
      const m = /^#([a-zA-Z0-9_-]+)/.exec(rest);
      if (!m || el.id !== m[1]) return false;
      rest = rest.slice(m[0].length);
    } else if (rest[0] === '.') {
      const m = /^\.([a-zA-Z0-9_-]+)/.exec(rest);
      if (!m || !el.classList.contains(m[1])) return false;
      rest = rest.slice(m[0].length);
    } else if (rest[0] === '[') {
      const m = /^\[([a-zA-Z0-9_-]+)(?:=(?:"([^"]*)"|'([^']*)'|([^\]]*)))?\]/.exec(rest);
      if (!m) return false;
      const attrName = m[1];
      const expected = m[2] ?? m[3] ?? m[4];
      const actual = el.getAttribute(attrName);
      if (actual === null) return false;
      if (expected !== undefined && actual !== expected) return false;
      rest = rest.slice(m[0].length);
    } else {
      return false;
    }
  }
  return true;
}

function matchesSelectorChain(el, selector) {
  const parts = selector.trim().split(/\s+/);
  if (!matchesSimpleSelector(el, parts[parts.length - 1])) return false;
  let cur = el.parentNode;
  for (let i = parts.length - 2; i >= 0; i--) {
    let found = false;
    while (cur) {
      if (matchesSimpleSelector(cur, parts[i])) {
        found = true;
        cur = cur.parentNode;
        break;
      }
      cur = cur.parentNode;
    }
    if (!found) return false;
  }
  return true;
}

function createMiniDom(htmlSource) {
  const idIndex = new Map();

  function indexSubtree(node) {
    if (node.id) idIndex.set(node.id, node);
    for (const c of node.children) indexSubtree(c);
  }

  function unindexSubtree(node) {
    if (node.id && idIndex.get(node.id) === node) idIndex.delete(node.id);
    for (const c of node.children) unindexSubtree(c);
  }

  function parseHtmlInto(parent, html) {
    const cleaned = String(html || '')
      .replace(/<!--[\s\S]*?-->/g, '')
      .replace(/<script\b[^>]*>[\s\S]*?<\/script>/gi, '')
      .replace(/<style\b[^>]*>[\s\S]*?<\/style>/gi, '');

    const stack = [parent];
    const tokenRe = /<(\/?)([a-zA-Z][a-zA-Z0-9-]*)([^>]*?)(\/?)>|([^<]+)/g;
    let match;
    while ((match = tokenRe.exec(cleaned)) !== null) {
      const top = stack[stack.length - 1];
      if (match[5] !== undefined) {
        const txt = match[5];
        if (txt) {
          top._textParts.push(txt);
        }
        continue;
      }
      const isClose = match[1] === '/';
      const tag = match[2].toLowerCase();
      const rawAttrs = match[3] || '';
      const selfClosing = match[4] === '/' || VOID_TAGS.has(tag);

      if (isClose) {
        for (let i = stack.length - 1; i > 0; i--) {
          if (stack[i].tagName.toLowerCase() === tag) {
            stack.length = i;
            break;
          }
        }
        continue;
      }

      const el = createElement(tag);
      const attrRe = /([a-zA-Z_:][a-zA-Z0-9_.:-]*)(?:\s*=\s*(?:"([^"]*)"|'([^']*)'|([^\s"'=<>`]+)))?/g;
      let am;
      while ((am = attrRe.exec(rawAttrs)) !== null) {
        const k = am[1];
        const v = am[2] ?? am[3] ?? am[4] ?? '';
        el.setAttribute(k, v);
      }
      top.appendChild(el);
      if (!selfClosing) {
        stack.push(el);
      }
    }
  }

  function createElement(tag) {
    const attrs = new Map();
    const listeners = new Map();
    const classSet = new Set();

    const el = {
      nodeType: 1,
      tagName: String(tag).toUpperCase(),
      parentNode: null,
      children: [],
      _textParts: [],
      _value: '',
      checked: false,
      disabled: false,
      style: {},
      get id() {
        return attrs.get('id') || '';
      },
      set id(v) {
        const oldId = attrs.get('id');
        if (oldId && idIndex.get(oldId) === el) idIndex.delete(oldId);
        const nv = String(v || '');
        if (nv) {
          attrs.set('id', nv);
          idIndex.set(nv, el);
        } else {
          attrs.delete('id');
        }
      },
      get value() {
        return el._value;
      },
      set value(v) {
        el._value = String(v ?? '');
      },
      get className() {
        return Array.from(classSet).join(' ');
      },
      set className(v) {
        classSet.clear();
        String(v || '').split(/\s+/).filter(Boolean).forEach((c) => classSet.add(c));
        attrs.set('class', el.className);
      },
      classList: {
        add(...cls) {
          cls.forEach((c) => c && classSet.add(c));
          attrs.set('class', Array.from(classSet).join(' '));
        },
        remove(...cls) {
          cls.forEach((c) => classSet.delete(c));
          attrs.set('class', Array.from(classSet).join(' '));
        },
        toggle(c, force) {
          if (force === undefined) {
            if (classSet.has(c)) {
              classSet.delete(c);
              attrs.set('class', Array.from(classSet).join(' '));
              return false;
            }
            classSet.add(c);
            attrs.set('class', Array.from(classSet).join(' '));
            return true;
          }
          if (force) classSet.add(c);
          else classSet.delete(c);
          attrs.set('class', Array.from(classSet).join(' '));
          return Boolean(force);
        },
        contains(c) {
          return classSet.has(c);
        }
      },
      dataset: new Proxy({}, {
        get(_, prop) {
          if (typeof prop !== 'string') return undefined;
          const attr = camelToDataAttr(prop);
          return attrs.has(attr) ? attrs.get(attr) : undefined;
        },
        set(_, prop, val) {
          if (typeof prop === 'string') {
            attrs.set(camelToDataAttr(prop), String(val));
          }
          return true;
        },
        ownKeys() {
          return Array.from(attrs.keys())
            .filter((k) => k.startsWith('data-'))
            .map(dataAttrToCamel);
        },
        getOwnPropertyDescriptor(_, prop) {
          const attr = camelToDataAttr(String(prop));
          if (!attrs.has(attr)) return undefined;
          return { enumerable: true, configurable: true, value: attrs.get(attr) };
        }
      }),
      setAttribute(name, value) {
        const k = String(name).toLowerCase();
        const v = String(value ?? '');
        if (k === 'id') {
          el.id = v;
        } else if (k === 'class') {
          el.className = v;
        } else if (k === 'value') {
          el._value = v;
          attrs.set(k, v);
        } else if (k === 'checked') {
          el.checked = true;
          attrs.set(k, v);
        } else {
          attrs.set(k, v);
        }
      },
      getAttribute(name) {
        const k = String(name).toLowerCase();
        return attrs.has(k) ? attrs.get(k) : null;
      },
      closest(selector) {
        let cur = el;
        while (cur && cur.nodeType === 1) {
          if (matchesSelectorChain(cur, selector)) return cur;
          cur = cur.parentNode;
        }
        return null;
      },
      get textContent() {
        const parts = [...el._textParts];
        for (const c of el.children) parts.push(c.textContent);
        return parts.join('');
      },
      set textContent(v) {
        for (const c of el.children) unindexSubtree(c);
        el.children = [];
        el._textParts = [String(v ?? '')];
      },
      get innerHTML() {
        return el._rawInnerHtml ?? el.textContent;
      },
      set innerHTML(html) {
        for (const c of el.children) unindexSubtree(c);
        el.children = [];
        el._textParts = [];
        el._rawInnerHtml = String(html ?? '');
        parseHtmlInto(el, el._rawInnerHtml);
      },
      appendChild(child) {
        child.parentNode = el;
        el.children.push(child);
        indexSubtree(child);
        return child;
      },
      remove() {
        if (!el.parentNode) return;
        const idx = el.parentNode.children.indexOf(el);
        if (idx >= 0) el.parentNode.children.splice(idx, 1);
        unindexSubtree(el);
        el.parentNode = null;
      },
      addEventListener(type, fn) {
        if (!listeners.has(type)) listeners.set(type, []);
        listeners.get(type).push(fn);
      },
      dispatchEvent(evt) {
        const e = {
          target: el,
          currentTarget: el,
          preventDefault() {},
          ...evt
        };
        const fns = listeners.get(e.type) || [];
        for (const fn of fns) fn(e);
        return true;
      },
      click() {
        el.dispatchEvent({ type: 'click', target: el, currentTarget: el });
      },
      focus() {},
      select() {},
      getContext() {
        return { canvas: el };
      },
      getBoundingClientRect() {
        return { width: 120, height: 40, left: 0, top: 0 };
      },
      querySelectorAll(selector) {
        const out = [];
        const selectors = selector.split(',').map((s) => s.trim()).filter(Boolean);
        function walk(node) {
          for (const c of node.children) {
            if (selectors.some((sel) => matchesSelectorChain(c, sel))) {
              out.push(c);
            }
            walk(c);
          }
        }
        walk(el);
        return out;
      },
      querySelector(selector) {
        return el.querySelectorAll(selector)[0] || null;
      }
    };
    return el;
  }

  const root = createElement('html');
  parseHtmlInto(root, htmlSource);
  const body = root.querySelector('body') || root;

  const docListeners = new Map();
  const document = {
    documentElement: root,
    body,
    hidden: false,
    activeElement: null,
    createElement,
    getElementById(id) {
      return idIndex.get(id) || null;
    },
    querySelectorAll(selector) {
      return root.querySelectorAll(selector);
    },
    querySelector(selector) {
      return root.querySelector(selector);
    },
    addEventListener(type, fn) {
      if (!docListeners.has(type)) docListeners.set(type, []);
      docListeners.get(type).push(fn);
    },
    dispatchEvent(evt) {
      const fns = docListeners.get(evt.type) || [];
      for (const fn of fns) fn(evt);
    },
    execCommand() {
      return false;
    }
  };

  return { document };
}

function mountMacroApp({
  location,
  fetchImpl,
  localStorageData,
  prefersDark = false,
  withMockChart = false
} = {}) {
  const { themeInitScript, dataScript, coreScript, appScript } = extractMacroParts();
  const { document } = createMiniDom(MACRO_HTML);
  const winListeners = new Map();
  const vvListeners = new Map();
  const mqListeners = new Set();
  const pendingTimers = new Map();
  let timerSeq = 0;
  let currentPrefersDark = Boolean(prefersDark);

  const storageMap = new Map(Object.entries(localStorageData || {}));
  const localStorageMock = {
    getItem(k) {
      return storageMap.has(String(k)) ? storageMap.get(String(k)) : null;
    },
    setItem(k, v) {
      storageMap.set(String(k), String(v));
    },
    removeItem(k) {
      storageMap.delete(String(k));
    },
    clear() {
      storageMap.clear();
    },
    _map: storageMap
  };

  const matchMediaMock = (query) => {
    const isDarkQuery = String(query).includes('prefers-color-scheme: dark');
    return {
      media: String(query),
      get matches() {
        return isDarkQuery ? currentPrefersDark : false;
      },
      addEventListener(type, fn) {
        if (type === 'change' && isDarkQuery) mqListeners.add(fn);
      },
      removeEventListener(type, fn) {
        if (type === 'change') mqListeners.delete(fn);
      },
      addListener(fn) {
        if (isDarkQuery) mqListeners.add(fn);
      }
    };
  };

  const chartInstances = {};
  const resizeObserverCallbacks = [];
  let MockChart = undefined;
  if (withMockChart) {
    MockChart = class MockChart {
      static defaults = { font: {}, color: '#666', borderColor: '#ccc' };
      constructor(ctx, config) {
        this.ctx = ctx;
        this.config = config;
        this.data = config.data;
        this.options = config.options;
        this.updateCount = 0;
        this.resizeCount = 0;
        const canvasId = ctx && ctx.canvas && ctx.canvas.id;
        if (canvasId) chartInstances[canvasId] = this;
      }
      update() {
        this.updateCount += 1;
      }
      resize() {
        this.resizeCount += 1;
      }
    };
  }

  class MockResizeObserver {
    constructor(cb) {
      this._cb = cb;
      this.observed = [];
      resizeObserverCallbacks.push(this);
    }
    observe(target) {
      this.observed.push(target);
    }
    disconnect() {}
  }

  const windowObj = {
    document,
    location: location || { protocol: 'file:', hostname: '', search: '' },
    isSecureContext: false,
    innerWidth: 1440,
    innerHeight: 900,
    navigator: {},
    localStorage: localStorageMock,
    matchMedia: matchMediaMock,
    ResizeObserver: MockResizeObserver,
    visualViewport: {
      addEventListener(type, fn) {
        if (!vvListeners.has(type)) vvListeners.set(type, []);
        vvListeners.get(type).push(fn);
      },
      dispatchEvent(evt) {
        const fns = vvListeners.get(evt.type) || [];
        for (const fn of fns) fn(evt);
      }
    },
    ...(MockChart ? { Chart: MockChart } : {}),
    fetch: fetchImpl || (async () => { throw new Error('offline mock fetch'); }),
    addEventListener(type, fn) {
      if (!winListeners.has(type)) winListeners.set(type, []);
      winListeners.get(type).push(fn);
    },
    dispatchEvent(evt) {
      const fns = winListeners.get(evt.type) || [];
      for (const fn of fns) fn(evt);
    },
    setTimeout: (fn) => {
      const id = ++timerSeq;
      if (typeof fn === 'function') pendingTimers.set(id, fn);
      return id;
    },
    clearTimeout: (id) => {
      pendingTimers.delete(id);
    },
    setInterval: () => ++timerSeq,
    clearInterval: () => {},
    URL: { createObjectURL: () => 'blob:mock', revokeObjectURL: () => {} },
    Blob: class MockBlob { constructor(parts) { this.parts = parts; } },
    console,
    Date,
    Math,
    Intl,
    JSON,
    Number,
    String,
    Boolean,
    Array,
    Object,
    Set,
    Map,
    RegExp,
    Error,
    RangeError,
    TypeError,
    Promise,
    isFinite,
    isNaN,
    parseFloat,
    parseInt
  };
  windowObj.window = windowObj;
  windowObj.globalThis = windowObj;

  // Expose internal hooks cleanly at the end of macro-app-script IIFE for test introspection
  const instrumentedAppScript = appScript.replace(
    /window\.addEventListener\('DOMContentLoaded'/,
    `window.__APP_HOOKS__ = {
       getDataset: () => dataset,
       getState: () => state,
       getActiveScenarioKey: () => activeScenarioKey,
       getManualChecklist: () => manualChecklist,
       getLastEvaluation: () => lastEvaluation,
       getCurrentTheme,
       applyTheme,
       applyChartTheme,
       resizeAllCharts,
       applyIncomingDataset,
       syncLiveMarketData,
       fetchRealtimeTickOverlay,
       updateAll
     };
     window.addEventListener('DOMContentLoaded'`
  );

  // Execute zero-FOUC theme bootstrapper in <head> before app scripts
  vm.runInNewContext(themeInitScript, windowObj, { filename: 'index.html#macro-theme-init' });
  vm.runInNewContext(dataScript, windowObj, { filename: 'index.html#embedded-data' });
  vm.runInNewContext(coreScript, windowObj, { filename: 'index.html#macro-core' });
  vm.runInNewContext(instrumentedAppScript, windowObj, { filename: 'index.html#macro-app' });

  windowObj.dispatchEvent({ type: 'DOMContentLoaded' });
  return {
    window: windowObj,
    document,
    Core: windowObj.__MACRO_CORE__,
    hooks: windowObj.__APP_HOOKS__,
    localStorage: localStorageMock,
    charts: chartInstances,
    Chart: MockChart,
    triggerSystemThemeChange(darkBool) {
      currentPrefersDark = Boolean(darkBool);
      for (const fn of mqListeners) {
        fn({ matches: currentPrefersDark, media: '(prefers-color-scheme: dark)' });
      }
    },
    flushTimers() {
      const fns = Array.from(pendingTimers.values());
      pendingTimers.clear();
      for (const fn of fns) fn();
    },
    triggerChartsGridResize(width, height) {
      for (const ro of resizeObserverCallbacks) {
        ro._cb([{ contentRect: { width, height } }]);
      }
    }
  };
}

// =============================================================================
// Suite 1: 23/5 Session Discipline & NYSE Holiday / Early-Close Calendar
// =============================================================================

test('1.1 Christmas Day 2026-12-25 (Fri) at 11:00 ET always fails closed as holiday', () => {
  const { Core } = loadMacroCore();
  const xmas11amEt = new Date('2026-12-25T11:00:00-05:00');

  assert.equal(Core.isNyseHoliday('2026-12-25'), true);

  for (const tick of ['2026-12-24', '', 'UNCH', '2026-12-25T10:59:00', null, undefined]) {
    const sess = Core.classifySession(tick, xmas11amEt);
    assert.equal(sess.scoring, false, `Expected scoring=false for tick=${String(tick)}`);
    assert.equal(sess.key, 'holiday', `Expected key='holiday' for tick=${String(tick)}`);
    assert.equal(sess.etDateStr, '2026-12-25');
  }
});

test('1.2 Christmas Eve 2026-12-24 (13:00 ET early close): 12:55 regular vs 13:05/14:30 post (never mislabeled holiday)', () => {
  const { Core } = loadMacroCore();
  assert.equal(Core.isNyseEarlyClose('2026-12-24'), true);
  assert.equal(Core.isNyseHoliday('2026-12-24'), false);

  // 12:55 ET with fresh tick -> regular & scoring:true
  const eve1255 = new Date('2026-12-24T12:55:00-05:00');
  const s1255 = Core.classifySession('2026-12-24T12:54:00', eve1255);
  assert.equal(s1255.key, 'regular');
  assert.equal(s1255.scoring, true);
  assert.equal(s1255.earlyClose, true);
  assert.equal(s1255.tickAgeMin, 1);

  // 12:55 ET with date-only -> fail-closed unverified (NOT regular scoring)
  const s1255DateOnly = Core.classifySession('2026-12-24', eve1255);
  assert.equal(s1255DateOnly.scoring, false);
  assert.equal(s1255DateOnly.key, 'unverified');

  // 13:05 ET and 14:30 ET with frozen 13:20 tick or date-only -> scoring:false & NOT holiday
  const eve1305 = new Date('2026-12-24T13:05:00-05:00');
  const eve1430 = new Date('2026-12-24T14:30:00-05:00');

  for (const [label, now] of [['13:05 ET', eve1305], ['14:30 ET', eve1430]]) {
    for (const tick of ['2026-12-24T13:20:00', '2026-12-24T18:20:00Z', '2026-12-24', '']) {
      const sess = Core.classifySession(tick, now);
      assert.equal(sess.scoring, false, `${label} tick=${tick} must fail closed`);
      assert.equal(sess.key, 'post', `${label} tick=${tick} must be post (early close), not ${sess.key}`);
      assert.notEqual(sess.key, 'holiday', `${label} tick=${tick} must NOT be mislabeled holiday`);
      assert.equal(sess.earlyClose, true);
      assert.equal(Core.getSessionDisplay(sess).text, Core.SESSION_INFO.post_early.text);
    }
  }
});

test('1.3 Non-ISO timestamp "12/24/2026 1:15 PM EST" and malformed strings never throw RangeError and fail closed', () => {
  const { Core } = loadMacroCore();

  // Valid US slash format with AM/PM & EST
  let parsed;
  assert.doesNotThrow(() => {
    parsed = Core.parseTickTimestamp('12/24/2026 1:15 PM EST');
  });
  assert.equal(parsed.valid, true);
  assert.equal(parsed.hasTime, true);
  assert.equal(parsed.dateStr, '2026-12-24');
  assert.equal(parsed.timeStr, '13:15:00');
  assert.equal(parsed.epochMs, Date.parse('2026-12-24T13:15:00-05:00'));

  // Fails closed at 14:30 ET on 12/24 (early close post) and at 12:55 ET (future tick age -20m < -5m)
  const sPost = Core.classifySession('12/24/2026 1:15 PM EST', new Date('2026-12-24T14:30:00-05:00'));
  assert.equal(sPost.scoring, false);
  assert.notEqual(sPost.key, 'holiday');

  const sFuture = Core.classifySession('12/24/2026 1:15 PM EST', new Date('2026-12-24T12:55:00-05:00'));
  assert.equal(sFuture.scoring, false);

  const sWrongDay = Core.classifySession('12/24/2026 1:15 PM EST', new Date('2026-12-28T11:00:00-05:00'));
  assert.equal(sWrongDay.scoring, false);

  // Garbage / out-of-range dates never throw RangeError and fail closed
  for (const bad of ['13/45/2026 99:99 PM EST', '2026-02-30T10:00:00', 'UNCH', 'not-a-date', '12/24/2026']) {
    assert.doesNotThrow(() => {
      const s = Core.classifySession(bad, new Date('2026-12-28T11:00:00-05:00'));
      assert.equal(s.scoring, false, `Expected fail-closed for bad input: ${bad}`);
    });
  }
});

test('1.4 UTC "2026-12-24T18:20:00Z" at 14:30 ET computes accurate positive ageMin (70m) and fails closed', () => {
  const { Core } = loadMacroCore();

  const eve1430 = new Date('2026-12-24T14:30:00-05:00'); // 19:30:00Z
  const parsed = Core.parseTickTimestamp('2026-12-24T18:20:00Z');
  assert.equal(parsed.valid, true);
  assert.equal(parsed.hasTime, true);
  assert.equal(parsed.dateStr, '2026-12-24');
  assert.equal(parsed.timeStr, '13:20:00');

  const ageMin = (eve1430.getTime() - parsed.epochMs) / 60000;
  assert.equal(ageMin, 70);

  // On Christmas Eve 14:30 ET (after 13:00 early close) -> fails closed as post
  const sessEve = Core.classifySession('2026-12-24T18:20:00Z', eve1430);
  assert.equal(sessEve.scoring, false);
  assert.equal(sessEve.key, 'post');

  // On a regular full trading day (2026-12-23) with same 70-min stale UTC tick -> positive tickAgeMin=70 & fails closed
  const reg1430 = new Date('2026-12-23T14:30:00-05:00');
  const sessReg = Core.classifySession('2026-12-23T18:20:00Z', reg1430);
  assert.equal(sessReg.scoring, false);
  assert.equal(sessReg.tickAgeMin, 70);
  assert.equal(sessReg.reason, 'stale_or_wrong_day_tick');
});

test('1.5 23/5 Session Boundaries (Sun 20:55 closed vs 21:05 night, Mon 20:30 pause) & DST transitions', () => {
  const { Core } = loadMacroCore();

  // Sun 2026-12-27 (Mon 12-28 is a normal trading day)
  const sun2055 = Core.classifySession('', new Date('2026-12-27T20:55:00-05:00'));
  assert.equal(sun2055.key, 'closed');
  assert.equal(sun2055.scoring, false);

  const sun2105 = Core.classifySession('', new Date('2026-12-27T21:05:00-05:00'));
  assert.equal(sun2105.key, 'night');
  assert.equal(sun2105.scoring, false);

  // Sun before a Monday NYSE holiday (Labor Day 2026-09-07) stays closed even after 21:00 ET
  const sunPreHoliday = Core.classifySession('', new Date('2026-09-06T21:05:00-04:00'));
  assert.equal(sunPreHoliday.key, 'closed');
  assert.equal(sunPreHoliday.scoring, false);

  // Mon 20:30 ET maintenance pause (20:00-21:00 ET)
  const mon2030 = Core.classifySession('', new Date('2026-12-28T20:30:00-05:00'));
  assert.equal(mon2030.key, 'pause');
  assert.equal(mon2030.scoring, false);

  // DST Spring-Forward (2026-03-08: EST -05:00 -> EDT -04:00)
  // 2026-03-08 Sun 20:55 EDT vs 21:05 EDT
  assert.equal(Core.classifySession('', new Date('2026-03-08T20:55:00-04:00')).key, 'closed');
  assert.equal(Core.classifySession('', new Date('2026-03-08T21:05:00-04:00')).key, 'night');

  // Mon 2026-03-09 09:30 ET in EDT is 13:30 UTC (not 14:30 UTC)
  assert.equal(
    Core.etWallToEpoch('2026-03-09', '09:30:00'),
    Date.parse('2026-03-09T13:30:00Z')
  );
  const dstSpringReg = Core.classifySession(
    '2026-03-09T09:31:00',
    new Date('2026-03-09T13:32:00Z') // 09:32 EDT
  );
  assert.equal(dstSpringReg.key, 'regular');
  assert.equal(dstSpringReg.scoring, true);
  assert.equal(dstSpringReg.tickAgeMin, 1);

  // DST Fall-Back (2026-11-01: EDT -04:00 -> EST -05:00)
  assert.equal(Core.classifySession('', new Date('2026-11-01T20:55:00-05:00')).key, 'closed');
  assert.equal(Core.classifySession('', new Date('2026-11-01T21:05:00-05:00')).key, 'night');

  // Mon 2026-11-02 09:30 ET in EST is 14:30 UTC (not 13:30 UTC)
  assert.equal(
    Core.etWallToEpoch('2026-11-02', '09:30:00'),
    Date.parse('2026-11-02T14:30:00Z')
  );
  const dstFallReg = Core.classifySession(
    '2026-11-02T09:31:00',
    new Date('2026-11-02T14:32:00Z') // 09:32 EST
  );
  assert.equal(dstFallReg.key, 'regular');
  assert.equal(dstFallReg.scoring, true);
  assert.equal(dstFallReg.tickAgeMin, 1);
});

// =============================================================================
// Suite 2: Non-Regular Isolation Invariant
// =============================================================================

test('2. Non-Regular Isolation Invariant: canScore === false leaves dataset.history, spxChain.spot, spxChain.spotVsFlipPct, and state deeply unchanged', () => {
  const { Core, embeddedData } = loadMacroCore();

  const extremeQuotes = {
    '.SPX': 5555.55,
    'NVDA': 77.77,
    '.VIX': 66.66,
    '.VVIX': 180.0,
    '.VIX9D': 72.0,
    '.VIX3M': 45.0,
    '.COR1M': 59.5,
    '.VIXEQ': 88.0,
    '.DSPX': 60.0
  };

  const nonRegularCases = [
    { name: 'Sunday night thin session', tick: '2026-12-27T21:10:00', now: new Date('2026-12-27T21:11:00-05:00') },
    { name: 'Pre-market session', tick: '2026-12-28T08:15:00', now: new Date('2026-12-28T08:16:00-05:00') },
    { name: 'Christmas Eve early-close post', tick: '2026-12-24T13:20:00', now: new Date('2026-12-24T14:30:00-05:00') },
    { name: 'Christmas Day holiday', tick: '2026-12-24', now: new Date('2026-12-25T11:00:00-05:00') },
    { name: 'Regular hours but date-only unverified tick', tick: '2026-12-28', now: new Date('2026-12-28T11:00:00-05:00') }
  ];

  for (const tc of nonRegularCases) {
    const dataset = structuredClone(embeddedData);
    const state = structuredClone(dataset.scenarios.live.values);
    const beforeDataset = structuredClone(dataset);
    const beforeState = structuredClone(state);

    const res = Core.applyRealtimeTickOverlay(dataset, state, 'live', extremeQuotes, tc.tick, tc.now);

    assert.equal(res.scored, false, `${tc.name}: expected scored === false`);
    assert.equal(res.session.scoring, false, `${tc.name}: expected session.scoring === false`);
    assert.deepEqual(toHost(res.offHoursRef.quotes), extremeQuotes, `${tc.name}: offHoursRef must isolate quotes`);

    // Critical invariants: deeply unchanged
    assert.deepEqual(toHost(dataset.history), beforeDataset.history, `${tc.name}: dataset.history mutated`);
    assert.equal(dataset.spxChain.spot, beforeDataset.spxChain.spot, `${tc.name}: spxChain.spot mutated`);
    assert.equal(
      dataset.spxChain.spotVsFlipPct,
      beforeDataset.spxChain.spotVsFlipPct,
      `${tc.name}: spxChain.spotVsFlipPct mutated`
    );
    assert.deepEqual(toHost(dataset), beforeDataset, `${tc.name}: dataset mutated`);
    assert.deepEqual(toHost(state), beforeState, `${tc.name}: state mutated`);
    assert.deepEqual(toHost(res.state), beforeState, `${tc.name}: returned state mutated`);
  }

  // Positive control: Regular session with fresh tick on next trading day AFTER embedded history DOES update spot, spotVsFlipPct, history, and live state
  const regDataset = structuredClone(embeddedData);
  const regState = structuredClone(regDataset.scenarios.live.values);
  const lastHistDate = regDataset.history[regDataset.history.length - 1].date;
  let nextTradingDate = null;
  let nextTradingTick = null;
  let nextTradingNow = null;
  const cursor = new Date(`${lastHistDate}T12:00:00Z`);
  for (let step = 1; step <= 10; step++) {
    cursor.setUTCDate(cursor.getUTCDate() + 1);
    const cand = cursor.toISOString().slice(0, 10);
    const tick = `${cand}T11:00:00`;
    const parsed = Core.parseTickTimestamp(tick);
    const nowAt = new Date(parsed.epochMs + 60_000);
    if (Core.classifySession(tick, nowAt).scoring) {
      nextTradingDate = cand;
      nextTradingTick = tick;
      nextTradingNow = nowAt;
      break;
    }
  }
  assert.ok(nextTradingDate, `Failed to locate next regular trading day after ${lastHistDate}`);

  const regRes = Core.applyRealtimeTickOverlay(
    regDataset,
    regState,
    'live',
    { '.SPX': 7200.0, '.VIX': 25.0 },
    nextTradingTick,
    nextTradingNow
  );
  assert.equal(regRes.scored, true);
  assert.equal(regDataset.spxChain.spot, 7200.0);
  assert.notEqual(regDataset.spxChain.spotVsFlipPct, embeddedData.spxChain.spotVsFlipPct);
  assert.equal(regDataset.history[regDataset.history.length - 1].date, nextTradingDate);
  assert.equal(regRes.state.vix, 25.0);
});

// =============================================================================
// Suite 3: Scenario Exploration, Manual Checklist & Race Protection
// =============================================================================

test('3.1 Selecting stage3_ext + toggling manualChecklist survives applyIncomingDataset() and manual checkbox triggers update', () => {
  const { document, hooks, Core } = mountMacroApp();

  // Select stage3_ext via scenario button click
  const stage3Btn = document.querySelector('.scenario-btn[data-key="stage3_ext"]');
  assert.ok(stage3Btn, 'stage3_ext scenario button must exist');
  stage3Btn.click();

  assert.equal(hooks.getActiveScenarioKey(), 'stage3_ext');
  const expectedStage3 = toHost(hooks.getDataset().scenarios.stage3_ext.values);
  assert.deepEqual(toHost(hooks.getState()), expectedStage3);

  // Check auto-evaluated checklist on stage3_ext before manual toggle
  const beforeEval = Core.evaluateChecklists(hooks.getState(), hooks.getManualChecklist());
  const beforeResetSummary = document.getElementById('chk-reset-summary').textContent;
  assert.equal(beforeResetSummary, `修复满足: ${beforeEval.resetCnt} / 4`);

  // Toggle reset_1 checkbox manually (flipping its effective state) and verify immediate updateAll()
  const reset1Input = document.getElementById('chk-inp-reset_1');
  const reset1Tag = document.getElementById('chk-tag-reset_1');
  assert.ok(reset1Input && reset1Tag, 'reset_1 checklist DOM elements must exist');
  const targetChecked = !reset1Input.checked;
  reset1Input.checked = targetChecked;
  reset1Input.dispatchEvent({ type: 'change' });

  assert.equal(hooks.getManualChecklist().reset_1, targetChecked);
  const afterToggleEval = Core.evaluateChecklists(hooks.getState(), hooks.getManualChecklist());
  assert.equal(
    document.getElementById('chk-reset-summary').textContent,
    `修复满足: ${afterToggleEval.resetCnt} / 4`,
    'Manual checkbox change must trigger updateAll() and refresh summary count'
  );
  assert.equal(
    reset1Tag.textContent,
    targetChecked ? '人工复核满足' : '人工复核取消',
    'Manual checkbox change must mark item as manually overridden'
  );

  // Also toggle risk_1 manually (invert auto hit)
  const risk1Input = document.getElementById('chk-inp-risk_1');
  const risk1Target = !risk1Input.checked;
  risk1Input.checked = risk1Target;
  risk1Input.dispatchEvent({ type: 'change' });
  assert.equal(hooks.getManualChecklist().risk_1, risk1Target);
  const expectedRiskSummary = document.getElementById('chk-risk-summary').textContent;

  // Simulate background auto-sync arriving with a completely different live snapshot
  const incoming = structuredClone(hooks.getDataset());
  incoming.generatedAt = '2026-12-26 16:00 ET (AUTO REFRESH)';
  incoming.scenarios.live.values.vix = 13.5;
  incoming.scenarios.live.values.cor1m = 10.0;
  incoming.scenarios.live.values.dealerGamma = 4.5;

  const applied = hooks.applyIncomingDataset(incoming, { isAuto: true });
  assert.equal(applied, true);

  // Both stage3_ext selection AND manualChecklist overrides MUST survive!
  assert.equal(hooks.getActiveScenarioKey(), 'stage3_ext', 'activeScenarioKey must remain stage3_ext');
  assert.deepEqual(toHost(hooks.getState()), expectedStage3, 'stage3_ext slider state must NOT be overwritten by incoming live');
  assert.equal(hooks.getManualChecklist().reset_1, targetChecked, 'manualChecklist.reset_1 must survive applyIncomingDataset');
  assert.equal(hooks.getManualChecklist().risk_1, risk1Target, 'manualChecklist.risk_1 must survive applyIncomingDataset');
  assert.equal(document.getElementById('chk-inp-reset_1').checked, targetChecked);
  assert.equal(document.getElementById('chk-inp-risk_1').checked, risk1Target);
  assert.equal(document.getElementById('chk-risk-summary').textContent, expectedRiskSummary);
  assert.equal(
    document.querySelector('.scenario-btn[data-key="stage3_ext"]').classList.contains('active'),
    true
  );
});

test('3.2 Async syncRequestSeq race protection discards stale out-of-order responses', async () => {
  const { embeddedData } = loadMacroCore();
  const deferreds = [];

  const fetchMock = (url) => {
    if (String(url).includes('quote.cnbc.com')) {
      return Promise.reject(new Error('offline quotes disabled in race test'));
    }
    return new Promise((resolve) => {
      deferreds.push(resolve);
    });
  };

  const { hooks } = mountMacroApp({
    location: { protocol: 'https:', hostname: 'mrtopshoter.github.io', search: '' },
    fetchImpl: fetchMock
  });

  // Initial mount triggers 1 silent auto-sync; clear its slot cleanly by starting two explicit competing syncs
  const snapOld = structuredClone(embeddedData);
  snapOld.generatedAt = 'OLD_SNAPSHOT_A';
  snapOld.scenarios.live.values.vix = 19.11;

  const snapNew = structuredClone(embeddedData);
  snapNew.generatedAt = 'NEW_SNAPSHOT_B';
  snapNew.scenarios.live.values.vix = 33.77;

  const p1 = hooks.syncLiveMarketData(true);
  const p2 = hooks.syncLiveMarketData(true);

  // Resolve the LATEST request (p2) FIRST, then resolve the STALE request (p1)
  const resolveLatest = deferreds[deferreds.length - 1];
  const resolveStale = deferreds[deferreds.length - 2];

  resolveLatest({ ok: true, json: async () => snapNew });
  await p2;
  assert.equal(hooks.getDataset().generatedAt, 'NEW_SNAPSHOT_B');
  assert.equal(hooks.getState().vix, 33.77);

  resolveStale({ ok: true, json: async () => snapOld });
  await p1;

  // Stale response MUST be ignored by syncRequestSeq guard
  assert.equal(hooks.getDataset().generatedAt, 'NEW_SNAPSHOT_B');
  assert.equal(hooks.getState().vix, 33.77);
});

// =============================================================================
// Suite 4: L0-L4 Asymmetric Hysteresis & Velocity Replay Determinism
// =============================================================================

test('4.1 Velocity triggers & L0-L4 asymmetric hysteresis (fast-up, slow-down cooldown rules)', () => {
  const { Core } = loadMacroCore();

  // Velocity trigger boundaries
  assert.equal(Core.computeVelHits({ d1Cor1mPct: 11.9, d3Cor1mPct: 24.9, d1Vix: 2.9, d3Vix: 4.9, d1Vvix: 7.9, d1Ts: 0.039, d3Ts: 0.069 }).hits, 0);
  const all4 = Core.computeVelHits({ d1Cor1mPct: 12.0, d1Vix: 3.0, d1Vvix: 8.0, d1Ts: 0.04 });
  assert.equal(all4.hits, 4);
  assert.equal(all4.corHit && all4.vixHit && all4.vvixHit && all4.tsHit, true);

  // Fast-up: L0 jumps directly to L3 on single spike (no delay)
  const up = Core.stepHysteresisState(0, 0, 3, 68.0, 60.0, 2, 1.04);
  assert.deepEqual(toHost(up), { level: 3, coolDays: 0, reqDays: 0 });

  // Slow-down L4 -> L3 requires 3 consecutive cooling days (stress<=74, velHits===0)
  let st = Core.stepHysteresisState(4, 0, 2, 50, 40, 0, 0.95);
  assert.deepEqual(toHost(st), { level: 4, coolDays: 1, reqDays: 3 });
  st = Core.stepHysteresisState(st.level, st.coolDays, 2, 50, 40, 0, 0.95);
  assert.deepEqual(toHost(st), { level: 4, coolDays: 2, reqDays: 3 });
  // A velocity hit interrupts cooldown back to 0!
  st = Core.stepHysteresisState(st.level, st.coolDays, 2, 50, 40, 1, 0.95);
  assert.deepEqual(toHost(st), { level: 4, coolDays: 0, reqDays: 3 });
  // 3 clean days finally step down by exactly 1 level (L4 -> L3, never L4 -> L2)
  st = Core.stepHysteresisState(4, 2, 0, 30, 20, 0, 0.90);
  assert.deepEqual(toHost(st), { level: 3, coolDays: 0, reqDays: 3 });

  // L3 -> L2 blocked while term structure remains inverted (vixVix3m >= 1.00)
  const blockedTs = Core.stepHysteresisState(3, 2, 1, 40, 30, 0, 1.01);
  assert.deepEqual(toHost(blockedTs), { level: 3, coolDays: 0, reqDays: 3 });
  const clearedTs = Core.stepHysteresisState(3, 2, 1, 40, 30, 0, 0.98);
  assert.deepEqual(toHost(clearedTs), { level: 2, coolDays: 0, reqDays: 3 });

  // L1 -> L0 requires fragilityScore <= 38 & stressScore <= 20 for 2 consecutive days
  const blockedFrag = Core.stepHysteresisState(1, 1, 0, 15, 42, 0, 0.88);
  assert.deepEqual(toHost(blockedFrag), { level: 1, coolDays: 0, reqDays: 2 });
  const clearedL0 = Core.stepHysteresisState(1, 1, 0, 15, 35, 0, 0.88);
  assert.deepEqual(toHost(clearedL0), { level: 0, coolDays: 0, reqDays: 2 });

  // Unified margin-account LOCKDOWN_POLICY matrix & VIX-calibrated stressIvShockPts parity
  const expectedPolicy = [
    [0, 1.60, true, 0.00, 15.0, 19],
    [1, 1.50, false, 0.05, 14.82, 19],
    [2, 1.35, false, 0.10, 22.0, 16],
    [3, 1.15, false, 0.20, 30.0, 10],
    [4, 1.00, false, 0.30, 30.0, 18]
  ];
  for (const [lv, cap, putOk, mmAdd, vixIn, expIv] of expectedPolicy) {
    assert.equal(Core.LOCKDOWN_POLICY[lv].netLeverageCap, cap);
    assert.equal(Core.LOCKDOWN_POLICY[lv].shortPutAllowed, putOk);
    assert.equal(Core.LOCKDOWN_POLICY[lv].stressMmAdder, mmAdd);
    const sig = Core.buildRiskControlSignal({
      lockLevel: lv,
      rawLevel: lv,
      coolDays: 0,
      stressScore: 20,
      fragilityInfo: { vrpScore: 10, divScore: 10, lowVolSkewScore: 10, fragilityScore: 30 },
      velHits: 0,
      cor1mLive: 20,
      vixeqLive: 37,
      vixLive: vixIn
    });
    assert.equal(sig.netLeverageCap, cap);
    assert.equal(sig.shortPutAllowed, putOk);
    assert.equal(sig.stressMmAdder, mmAdd);
    assert.equal(sig.stressIvShockPts, expIv);
  }
});

test('4.2 Deterministic & causal replay of embedded 65-day history (zero mutation, zero look-ahead)', () => {
  const { Core, embeddedData } = loadMacroCore();
  const originalHistory = structuredClone(embeddedData.history);

  const run1 = Core.runHistoryHysteresis(embeddedData.history, embeddedData.marketContext);
  const run2 = Core.runHistoryHysteresis(embeddedData.history, embeddedData.marketContext);

  // Bit-for-bit determinism, input immutability, and exact backend/frontend parity
  assert.deepEqual(run1, run2);
  assert.deepEqual(embeddedData.history, originalHistory);
  assert.ok(run1.rows.length >= 60, `Expected >=60 history rows, got ${run1.rows.length}`);
  assert.equal(run1.rows.length, embeddedData.history.length);
  assert.equal(run1.lastRow.date, embeddedData.history[embeddedData.history.length - 1].date);
  if (embeddedData.riskControlSignal) {
    assert.equal(run1.lockLevel, embeddedData.riskControlSignal.lockLevel);
    assert.equal(run1.rawLevel, embeddedData.riskControlSignal.rawLevel);
    assert.equal(run1.coolDays, embeddedData.riskControlSignal.coolDays);
  }

  // Monotonic step-down invariant: lockLevel NEVER drops by more than 1 in a single trading day
  for (let i = 1; i < run1.rows.length; i++) {
    const prev = run1.rows[i - 1];
    const cur = run1.rows[i];
    assert.ok(
      cur.lockLevel >= prev.lockLevel - 1,
      `Row ${cur.date}: lockLevel dropped from L${prev.lockLevel} to L${cur.lockLevel} in 1 day`
    );
    assert.ok(cur.fragilityScore >= 0 && cur.fragilityScore <= 100);
    assert.ok(cur.stressScore >= 0 && cur.stressScore <= 100);
    assert.ok(cur.velHits >= 0 && cur.velHits <= 4);
  }

  // Known historical checkpoints whenever present in the rolling 65D series
  const oct16 = run1.rows.find((r) => r.date === '2026-10-16');
  if (oct16) {
    assert.equal(oct16.skew, 168.59);
    assert.equal(oct16.velHits, 4);
    assert.equal(oct16.lockLevel, 2);
  }
  const nov20 = run1.rows.find((r) => r.date === '2026-11-20');
  if (nov20) {
    assert.equal(nov20.lockLevel, 4);
  }
  const dec24 = run1.rows.find((r) => r.date === '2026-12-24');
  if (dec24) {
    assert.ok(dec24.fragilityScore >= 60, `Expected elevated fragility on 2026-12-24, got ${dec24.fragilityScore}`);
    assert.ok(dec24.lockLevel >= 1, `Expected L1+ watch on 2026-12-24, got L${dec24.lockLevel}`);
  }

  // Causal prefix invariance: replaying only first k days matches full replay on every row 0..k-1
  for (const k of [10, 25, 41, 55]) {
    const prefix = Core.runHistoryHysteresis(embeddedData.history.slice(0, k), embeddedData.marketContext);
    assert.equal(prefix.rows.length, k);
    for (let i = 0; i < k; i++) {
      assert.deepEqual(
        prefix.rows[i],
        run1.rows[i],
        `Look-ahead leak detected at prefix k=${k}, row i=${i} (${run1.rows[i].date})`
      );
    }
  }
});

// =============================================================================
// Suite 5: Public riskControlSignal Contract & L0-L4 Policy Calibration
// =============================================================================

test('5.1 L0-L4 LOCKDOWN_POLICY monotonicity, COR1M->rho & VIX->IV shock calibration', () => {
  const { Core, embeddedData } = loadMacroCore();
  const caps = [0, 1, 2, 3, 4].map((lvl) => Core.LOCKDOWN_POLICY[lvl].netLeverageCap);
  assert.deepEqual(toHost(caps), [1.60, 1.50, 1.35, 1.15, 1.00]);
  assert.equal(Core.LOCKDOWN_POLICY[0].shortPutAllowed, true);
  for (const lvl of [1, 2, 3, 4]) {
    assert.equal(Core.LOCKDOWN_POLICY[lvl].shortPutAllowed, false);
  }

  const histRes = Core.runHistoryHysteresis(embeddedData.history, embeddedData.marketContext);
  const sess = Core.classifySession('', new Date('2026-12-25T11:00:00-05:00'));

  for (const [scKey, sc] of Object.entries(embeddedData.scenarios)) {
    const evalRes = Core.computeActiveEvaluation(embeddedData, sc.values, scKey, histRes, sess);
    const sig = evalRes.riskControlSignal;
    assert.ok(sig && /^L[0-4]$/.test(sig.lockdownLevel), `Invalid lockdownLevel for ${scKey}`);
    assert.equal(sig.netLeverageCap, Core.LOCKDOWN_POLICY[sig.lockLevel].netLeverageCap);
    assert.equal(sig.shortPutAllowed, Core.LOCKDOWN_POLICY[sig.lockLevel].shortPutAllowed);
    assert.ok(sig.recommendedRho >= 0.35 && sig.recommendedRho <= 0.92);
    assert.ok(sig.volScale > 0.2 && sig.volScale < 4.0);
    assert.ok(sig.stressIvShockPts >= 10 && sig.stressIvShockPts <= 30);
  }
});

test('5.2 Export button & fallback modal emit valid schema-complete riskControlSignal JSON', async () => {
  const { document, embeddedData } = { ...mountMacroApp(), embeddedData: loadMacroCore().embeddedData };
  const exportBtn = document.getElementById('btn-export-risk-signal');
  assert.ok(exportBtn, '#btn-export-risk-signal must exist');

  exportBtn.click();
  await new Promise((r) => setTimeout(r, 10));

  const ta = document.getElementById('risk-export-textarea');
  assert.ok(ta && ta.value.trim().startsWith('{'), 'Export modal textarea must contain JSON');
  const parsed = JSON.parse(ta.value);
  assert.equal(parsed.lockdownLevel, embeddedData.riskControlSignal.lockdownLevel);
  assert.equal(parsed.netLeverageCap, embeddedData.riskControlSignal.netLeverageCap);
  assert.equal(parsed.shortPutAllowed, embeddedData.riskControlSignal.shortPutAllowed);
  assert.equal(parsed.recommendedRho, embeddedData.riskControlSignal.recommendedRho);
  assert.equal(parsed.stressIvShockPts, embeddedData.riskControlSignal.stressIvShockPts);
});

// =============================================================================
// Suite 6: Institutional Dark Mode Toggle, Chart.js Re-Theming & iPhone Duo Adaptation
// =============================================================================

test('6.1 Dark/Light toggle button flips data-theme, aria-pressed, label, #meta-theme-color, persists to localStorage, and re-themes all 4 Chart.js charts (incl. SPX line)', () => {
  const { document, localStorage, charts, Chart } = mountMacroApp({
    prefersDark: false,
    withMockChart: true
  });

  const btn = document.getElementById('btn-theme-toggle');
  const label = document.getElementById('theme-toggle-label');
  const meta = document.getElementById('meta-theme-color');
  assert.ok(btn && label && meta, 'Theme toggle button, label, and #meta-theme-color must exist');

  // Initial state: light mode
  assert.equal(document.documentElement.getAttribute('data-theme'), 'light');
  assert.equal(btn.getAttribute('aria-pressed'), 'false');
  assert.equal(label.textContent.trim(), '深色模式');
  assert.equal(meta.getAttribute('content'), '#f8fafc');
  assert.equal(localStorage.getItem('macro_option_monitor_theme'), null);

  // Switch history chart to skew_spx mode and verify light-mode SPX line color
  const skewTab = document.querySelector('#hist-tabs .tab-btn[data-mode="skew_spx"]');
  assert.ok(skewTab, 'skew_spx tab button must exist');
  skewTab.click();
  assert.equal(charts.historyChart.data.datasets[1].borderColor, '#0f172a');
  assert.equal(charts.termChart.data.datasets[0].pointBackgroundColor, '#ffffff');
  assert.equal(charts.termChart.options.scales.y.grid.color, '#f1f5f9');

  // Click toggle -> dark mode
  btn.click();
  assert.equal(document.documentElement.getAttribute('data-theme'), 'dark');
  assert.equal(btn.getAttribute('aria-pressed'), 'true');
  assert.equal(label.textContent.trim(), '浅色模式');
  assert.equal(meta.getAttribute('content'), '#0b1120');
  assert.equal(localStorage.getItem('macro_option_monitor_theme'), 'dark');

  // Chart.js defaults and all 4 chart instances must reflect institutional dark palette
  assert.equal(Chart.defaults.color, '#cbd5e1');
  assert.equal(Chart.defaults.borderColor, '#334563');
  assert.equal(charts.historyChart.data.datasets[1].borderColor, '#e2e8f0', 'SPX line must be bright #e2e8f0 in dark mode');
  assert.equal(charts.termChart.data.datasets[0].pointBackgroundColor, '#111827');
  assert.equal(charts.termChart.options.scales.y.grid.color, '#1f2d42');
  assert.equal(charts.strikeGexChart.options.scales.y.grid.color, '#1f2d42');
  assert.equal(charts.flowChart.options.scales.y.grid.color, '#1f2d42');
  assert.ok(
    charts.flowChart.data.datasets[1].backgroundColor.every((c) => String(c).startsWith('rgba(')),
    'flowChart 5D-avg bars must use readable translucent fills in dark mode'
  );
  assert.equal(charts.termChart.options.plugins.legend.labels.color, '#cbd5e1');
  assert.equal(charts.termChart.options.plugins.tooltip.borderColor, '#334563');

  // Also verify COR1M blue series brightens to #60a5fa in dark mode
  const corTab = document.querySelector('#hist-tabs .tab-btn[data-mode="cor_vix"]');
  corTab.click();
  assert.equal(charts.historyChart.data.datasets[1].borderColor, '#60a5fa');

  // Click toggle again -> light mode
  btn.click();
  assert.equal(document.documentElement.getAttribute('data-theme'), 'light');
  assert.equal(btn.getAttribute('aria-pressed'), 'false');
  assert.equal(label.textContent.trim(), '深色模式');
  assert.equal(meta.getAttribute('content'), '#f8fafc');
  assert.equal(localStorage.getItem('macro_option_monitor_theme'), 'light');
  assert.equal(charts.historyChart.data.datasets[1].borderColor, '#1d4ed8');
  skewTab.click();
  assert.equal(charts.historyChart.data.datasets[1].borderColor, '#0f172a');
});

test('6.2 System prefers-color-scheme fallback when localStorage is empty & user override precedence', () => {
  // Empty localStorage + system prefers dark -> boots directly into dark mode (zero-FOUC)
  const darkSys = mountMacroApp({ prefersDark: true, withMockChart: true });
  assert.equal(darkSys.document.documentElement.getAttribute('data-theme'), 'dark');
  assert.equal(darkSys.document.getElementById('meta-theme-color').getAttribute('content'), '#0b1120');
  assert.equal(darkSys.document.getElementById('btn-theme-toggle').getAttribute('aria-pressed'), 'true');
  assert.equal(darkSys.document.getElementById('theme-toggle-label').textContent.trim(), '浅色模式');
  assert.equal(darkSys.localStorage.getItem('macro_option_monitor_theme'), null);

  // Live OS switch to light follows system because no explicit user override is saved
  darkSys.triggerSystemThemeChange(false);
  assert.equal(darkSys.document.documentElement.getAttribute('data-theme'), 'light');
  assert.equal(darkSys.document.getElementById('meta-theme-color').getAttribute('content'), '#f8fafc');

  // User clicks toggle to save explicit dark override; subsequent OS switch to light must NOT override it
  darkSys.document.getElementById('btn-theme-toggle').click();
  assert.equal(darkSys.localStorage.getItem('macro_option_monitor_theme'), 'dark');
  darkSys.triggerSystemThemeChange(false);
  assert.equal(darkSys.document.documentElement.getAttribute('data-theme'), 'dark');

  // Saved light override in localStorage beats prefersDark: true on initial boot
  const savedLight = mountMacroApp({
    prefersDark: true,
    localStorageData: { macro_option_monitor_theme: 'light' }
  });
  assert.equal(savedLight.document.documentElement.getAttribute('data-theme'), 'light');
  assert.equal(savedLight.document.getElementById('meta-theme-color').getAttribute('content'), '#f8fafc');
});

test('6.3 iPhone Duo CSS/HTML adaptation rules & debounced live fold/unfold Chart.js resize', () => {
  // Viewport & theme-color meta tags
  assert.match(
    MACRO_HTML,
    /<meta\s+name="viewport"\s+content="width=device-width,\s*initial-scale=1\.0,\s*viewport-fit=cover"\s*\/>/,
    'Must declare viewport-fit=cover for edge-to-edge Dynamic Island / safe-area'
  );
  assert.match(
    MACRO_HTML,
    /<meta\s+name="theme-color"\s+id="meta-theme-color"\s+content="#f8fafc"\s*\/>/,
    'Must declare #meta-theme-color for dynamic status bar blending'
  );

  // CSS Viewport Segments hinge alignment (IACVT-safe env() fallbacks, symmetric safe-area padding, all multi-col grids & modal alignment)
  assert.match(MACRO_HTML, /@media\s*\(horizontal-viewport-segments:\s*2\)/, 'Must include horizontal-viewport-segments: 2 media query');
  assert.match(MACRO_HTML, /env\(viewport-segment-left\s+1\s+0,\s*0px\)/, 'Must provide IACVT-safe fallback for viewport-segment-left 1 0');
  assert.match(MACRO_HTML, /env\(viewport-segment-right\s+0\s+0,\s*0px\)/, 'Must provide IACVT-safe fallback for viewport-segment-right 0 0');
  assert.doesNotMatch(MACRO_HTML, /env\(viewport-segment-(?:left|right)\s+[01]\s+0\)/, 'Must never omit fallback inside viewport-segment env()');

  const duoBlockMatch = MACRO_HTML.match(/@media\s*\(horizontal-viewport-segments:\s*2\)\s*\{([\s\S]*?)\n    \}/);
  assert.ok(duoBlockMatch, 'Must extract @media (horizontal-viewport-segments: 2) CSS block');
  const duoBlock = duoBlockMatch[1];
  for (const sel of ['.charts-grid', '.checklist-grid', '.indicators-grid', '.stages-grid', '.hysteresis-strip', '.pillar-strip', '.tech-chains-grid', '.audit-grid']) {
    assert.ok(duoBlock.includes(sel), `Dual-segment hinge rule must include ${sel}`);
  }
  assert.match(duoBlock, /--duo-pad-x:\s*max\(16px,\s*env\(safe-area-inset-left,\s*0px\),\s*env\(safe-area-inset-right,\s*0px\)\)/, 'Dual-segment container must use symmetric safe-area padding to keep 2-col gap centered on hinge');
  assert.match(duoBlock, /\.tech-chain-card:last-child:nth-child\(odd\)\s*\{\s*grid-column:\s*auto;/, 'Dual-segment mode must prevent odd tech-chain card from straddling hinge');
  assert.match(duoBlock, /\.modal-backdrop\s*\{[\s\S]*?justify-content:\s*flex-start;/, 'Dual-segment modal must align inside segment (0,0) instead of straddling hinge');

  // Dual-pane 700px breakpoints & unfolded book posture fixes
  assert.match(
    MACRO_HTML,
    /@media\s*\(max-width:\s*699px\)\s*\{\s*\.charts-grid\s*\{\s*grid-template-columns:\s*1fr;/,
    '.charts-grid must remain 2 columns down to 700px and collapse only at max-width: 699px'
  );
  assert.match(
    MACRO_HTML,
    /@media\s*\(max-width:\s*699px\)\s*\{\s*\.checklist-grid\s*\{\s*grid-template-columns:\s*1fr;/,
    '.checklist-grid must remain 2 columns down to 700px and collapse only at max-width: 699px'
  );
  assert.match(
    MACRO_HTML,
    /\.tab-group\s*\{[\s\S]*?max-width:\s*100%;[\s\S]*?overflow-x:\s*auto;/,
    '.tab-group / #hist-tabs must apply horizontal scroll protection unconditionally (not only at <=420px)'
  );
  assert.match(
    MACRO_HTML,
    /@media\s*\(max-width:\s*1080px\)\s*and\s*\(min-width:\s*640px\)\s*\{\s*\.tech-chains-grid\s*\{\s*grid-template-columns:\s*repeat\(2,\s*minmax\(0,\s*1fr\)\);/,
    '.tech-chains-grid must stay 2 columns across unfolded 768x840 / 840x880 viewports'
  );
  assert.match(
    MACRO_HTML,
    /\.chk-panel-head\s*\{[\s\S]*?flex-wrap:\s*wrap;[\s\S]*?gap:/,
    'Checklist panel headers must wrap cleanly with gap'
  );

  // Folded cover portrait (360x780 & 390x844) overflow & tap-target fixes
  assert.match(
    MACRO_HTML,
    /#flow-consistency-warning,\s*#hysteresis-badge,[\s\S]*?white-space:\s*normal;/,
    'Long warning and hysteresis badges must wrap to avoid horizontal overflow on cover portrait'
  );
  assert.match(
    MACRO_HTML,
    /@media\s*\(max-width:\s*600px\)\s*\{\s*\.pillar-strip\s*\{\s*grid-template-columns:\s*1fr;/,
    '.pillar-strip must collapse to 1 column at <=600px'
  );
  assert.match(
    MACRO_HTML,
    /\.scenario-group\s*\{[\s\S]*?padding:\s*0\s+28px\s+2px\s+0;[\s\S]*?calc\(100%\s*-\s*24px\)/,
    '.scenario-group must reserve trailing padding-right wider than its fade mask'
  );

  // Safe-area insets & touch ergonomics
  for (const inset of ['safe-area-inset-top', 'safe-area-inset-bottom', 'safe-area-inset-left', 'safe-area-inset-right']) {
    assert.ok(MACRO_HTML.includes(`env(${inset})`), `Must apply env(${inset}) protection`);
  }
  assert.match(MACRO_HTML, /@media\s*\(pointer:\s*coarse\)/, 'Must include coarse-pointer touch ergonomics');
  assert.match(MACRO_HTML, /touch-action:\s*pan-y/, 'Range sliders must set touch-action: pan-y on touch screens');
  assert.match(
    MACRO_HTML,
    /@media\s*\(pointer:\s*coarse\)[\s\S]*?input\[type="range"\]\.slider\s*\{[\s\S]*?height:\s*40px;[\s\S]*?padding:\s*17px\s+0;/,
    'Coarse-pointer range slider must provide clickable vertical padding'
  );
  assert.match(
    MACRO_HTML,
    /@media\s*\(pointer:\s*coarse\)[\s\S]*?\.num-input\s*\{[\s\S]*?min-height:\s*55px;[\s\S]*?transform:\s*scale\(0\.8125\);/,
    'Coarse-pointer .num-input must maintain >=44px scaled tap height after scale(0.8125)'
  );

  // Live fold / unfold reflow triggers resize() on all 4 Chart.js charts & ignores height-only RO no-ops
  const { window, charts, flushTimers, triggerChartsGridResize } = mountMacroApp({ withMockChart: true });
  const chartList = [charts.termChart, charts.strikeGexChart, charts.historyChart, charts.flowChart];
  assert.equal(chartList.filter(Boolean).length, 4, 'All 4 Chart.js instances must be mounted');
  chartList.forEach((ch) => assert.equal(ch.resizeCount, 0));

  window.dispatchEvent({ type: 'orientationchange' });
  window.visualViewport.dispatchEvent({ type: 'resize' });
  flushTimers();
  chartList.forEach((ch) => assert.equal(ch.resizeCount, 1, 'Debounced fold/unfold reflow must invoke chart.resize()'));

  // Height-only ResizeObserver notification (width unchanged at mock 120) must be ignored
  triggerChartsGridResize(120, 620);
  flushTimers();
  chartList.forEach((ch) => assert.equal(ch.resizeCount, 1, 'Height-only ResizeObserver change must not trigger redundant chart.resize()'));

  // Width change (fold/unfold transition) must trigger chart.resize()
  triggerChartsGridResize(736, 620);
  flushTimers();
  chartList.forEach((ch) => assert.equal(ch.resizeCount, 2, 'Width change on .charts-grid must invoke chart.resize()'));
});
