#!/usr/bin/env node
/* Checks the figures inside the blog posts (site/js/heroes.js and site/js/heroes/), by running them on a
   stand-in page without a browser. Three things are checked: the frame (each figure has its own state, stops
   out of view, follows the size of its canvas), every figure at two widths with every control tried, and
   what each figure claims, worked out here a second time. The settings each post asks for are checked too.
   Run from the repository root:  node scripts/test_heroes.js   (no packages, no network) */
"use strict";
const fs = require("fs"), path = require("path"), vm = require("vm"), assert = require("assert");
const ROOT = path.join(__dirname, ".."), DIR = path.join(ROOT, "site", "js"), POSTS = path.join(ROOT, "content", "blog");
const NAMES = fs.readdirSync(path.join(DIR, "heroes")).filter((f) => f.endsWith(".js")).map((f) => f.slice(0, -3)).sort();
let checks = 0;
const ok = (v, what) => { assert.ok(v, what); checks++; };
const same = (a, b, what) => { assert.strictEqual(a, b, what); checks++; };

// ------------------------------------------------------------------ a stand-in page

class Element {
  constructor(tag) { Object.assign(this, { tag, className: "", textContent: "", children: [], attrs: {}, dataset: {}, listeners: {}, props: {} }); this.style = { setProperty: (k, v) => { this.props[k] = v; } }; this.classList = { add: (c) => { this.className += ` ${c}`; } }; }
  append(...nodes) { this.children.push(...nodes); }
  setAttribute(k, v) { this.attrs[k] = v; }
  addEventListener(type, f) { (this.listeners[type] ||= []).push(f); }
  fire(type, e = {}) { for (const f of this.listeners[type] || []) f({ preventDefault() {}, pointerId: 1, ...e }); }
  click() { this.fire("click"); }
  all() { return this.children.flatMap((x) => [x, ...x.all()]); }
  querySelector(sel) { return this.all().find((x) => (sel[0] === "." ? x.className.split(" ").includes(sel.slice(1)) : x.tag === sel)); }
}

/** A 2D context that draws nothing and refuses a number that is not finite, or text and colours made from one. */
function context(log) {
  const good = (k, args) => { for (const a of args) if (typeof a === "number" ? !Number.isFinite(a) : typeof a === "string" ? /NaN|undefined|Infinity/.test(a) : a === undefined) throw new Error(`${log.name}: ${k}(${args.join(", ")})`); };
  const state = {};
  return new Proxy({}, {
    set(_, k, v) { good(`${String(k)} =`, [v]); state[k] = v; return true; },
    get(_, k) {
      if (k in state) return state[k];
      return (...args) => {
        good(String(k), args); log.calls++;
        if (k === "arc" && args[2] < 0) throw new Error(`${log.name}: negative radius`);
        if (k === "fillText") log.text.push(args[0]);
        if (k === "clearRect") { log.text = []; log.frames++; }
        if (k === "measureText") return { width: args[0].length * 7 };
        if (k === "createLinearGradient") return { addColorStop: (...a) => good("addColorStop", a) };
      };
    },
  });
}

/** A page with these figures, given as [name, settings]. Time moves only when run() is called. */
function open(figures, { reduced = false, width = 820, observers = true } = {}) {
  const frames = [], page = { now: 0, errors: [], media: [], views: [], sizes: [] };
  const media = (q) => { const m = new Element("media"); m.query = q; m.matches = q.includes("reduced-motion") ? reduced : true; page.media.push(m); return m; };
  const observer = (list) => class { constructor(f) { this.f = f; } observe(el) { list.push({ el, tell: (e) => this.f([e]) }); } };
  page.figs = figures.map(([name, params = {}]) => {
    const fig = new Element("figure"), cv = new Element("canvas"), out = new Element("p"), bar = new Element("div"), log = { name, calls: 0, frames: 0, text: [] }, c = context(log);
    out.className = "fig-read"; bar.className = "fig-bar"; fig.dataset = { visual: name, params: JSON.stringify(params) }; fig.append(cv, out, bar);
    Object.assign(cv, { getContext: () => c, setPointerCapture() {}, getBoundingClientRect: () => ({ left: 0, top: 0 }) });
    cv.clientWidth = width; Object.defineProperty(cv, "clientHeight", { get: () => (cv.high ? cv.high : cv.clientWidth / (cv.clientWidth > 620 ? cv.props["--wide"] || 1.7 : cv.props["--narrow"] || 0.95)) });
    return Object.assign(fig, { cv, out, bar, log });
  });
  const document = new Element("document");
  Object.assign(document, { hidden: false, createElement: (t) => new Element(t), querySelectorAll: (sel) => page.figs.filter((f) => sel === `figure.blog-inline-figure[data-visual="${f.dataset.visual}"]`) });
  const box = Object.assign(new Element("window"), { document, console: { error: (...a) => page.errors.push(a.join(" ")) }, matchMedia: media, devicePixelRatio: 2, performance: { now: () => page.now },
    requestAnimationFrame: (f) => frames.push(f), cancelAnimationFrame: () => { frames.length = 0; } });
  if (observers) Object.assign(box, { IntersectionObserver: observer(page.views), ResizeObserver: observer(page.sizes) });
  box.window = box; vm.createContext(box);
  const run = (f) => vm.runInContext(fs.readFileSync(path.join(DIR, f), "utf8"), box, { filename: f });
  run("heroes.js"); [...new Set(figures.map(([n]) => n))].forEach((n) => run(`heroes/${n}.js`));
  Object.assign(page, {
    window: box, document, H: box.M0H, live: box.M0H.live,
    see: (i, isIntersecting = true) => page.views.filter((v) => v.el === page.figs[i].cv).forEach((v) => v.tell({ isIntersecting })),
    resize(i, wide, high) { const cv = page.figs[i].cv; cv.clientWidth = wide; cv.high = high; page.sizes.filter((v) => v.el === cv).forEach((v) => v.tell({})); },
    run(seconds) { for (const end = page.now + seconds * 1000; page.now < end;) { page.now += 20; frames.splice(0).forEach((f) => f(page.now)); } },
    get waiting() { return frames.length; },
  });
  if (page.live.length !== figures.length && !page.errors.length) throw new Error(`${figures.map((f) => f[0])}: not every figure started`);
  if (observers) page.figs.forEach((_, i) => page.see(i));
  return page;
}
/** One figure and what it carries. */
function one(name, params, how) {
  const page = open([[name, params]], how), f = page.live[0];
  assert.ok(f, page.errors.join());
  return { page, f, data: page.H.figures[name].data, read: () => f.read, text: () => page.figs[0].log.text, at: (t) => { f.seek(t); return f.read; } };
}

// ------------------------------------------------------------------ the frame

const press = (page, i, name) => page.figs[i].bar.all().find((b) => b.tag === "button" && b.textContent === name).click();
{   // two copies of every figure on one page: what is done to one leaves the other alone
  for (const name of NAMES) {
    const page = open([[name], [name]]), [a, b] = page.live, other = [b.read, JSON.stringify(b.ui.v), b.time];
    ok(a.fig !== b.fig && a.hero !== b.hero && a.ui !== b.ui, `${name}: two copies share nothing`);
    page.see(1, false);
    const specs = Object.entries(page.H.figures[name].controls);
    for (const [k, s] of specs) if (s.type === "choice") a.change(k, s.options.at(-1)[0]); else if (s.type === "toggle") a.change(k, !s.value); else if (s.type === "range") a.change(k, s.value === s.max ? s.min : s.max); else a.press(k);
    a.ui.yaw = 1; page.run(0.5);
    ok(JSON.stringify(a.ui.v) !== other[1], `${name}: the first copy changed`);
    assert.deepStrictEqual([b.read, JSON.stringify(b.ui.v), b.time, b.ui.yaw], [...other, 0], `${name}: the second copy did not`); checks++;
    const fresh = open([[name]]).live[0];
    a.reset();
    ok(a.read === fresh.read && JSON.stringify(a.ui.v) === JSON.stringify(fresh.ui.v) && a.ui.yaw === 0, `${name}: Reset goes back to the first state`);
  }
}
{   // a figure runs only while it can be seen
  const page = open([["blow-up"], ["golden-clock"]]), [a, b] = page.live, [fa, fb] = page.figs.map((f) => f.log);
  page.see(1, false); page.run(1);
  const [ta, tb, nb] = [a.time, b.time, fb.frames];
  ok(ta > 0.9 && a.running, "the figure in view runs");
  page.run(1);
  ok(b.time === tb && fb.frames === nb && !b.running, "the figure out of view stands still and draws nothing");
  page.see(0, false); page.run(0.1);
  same(page.waiting, 0, "with every figure out of view no frame is asked for");
  page.see(0); page.see(1); page.run(1);
  ok(a.time > ta + 1.9 && a.time < ta + 2.2 && b.time > tb + 0.9 && b.time < tb + 1.2, "back in view, each goes on from where it stopped");
  page.document.hidden = true; page.run(0.1); same(page.waiting, 0, "a hidden tab stops them all");
  page.document.hidden = false; page.document.fire("visibilitychange"); page.run(0.1); ok(a.running && b.running, "and they start again");
  press(page, 0, "Pause"); const stop = a.time, before = fa.frames; page.run(1);
  ok(a.time === stop && fa.frames - before <= 1 && b.running, "Pause stops one figure");
  press(page, 0, "Step"); ok(a.time > stop && !a.running, "Step moves it on once");
  press(page, 0, "Play"); page.run(0.1); ok(a.running, "Play starts it again");
}
{   // the canvas follows its box and the screen
  const page = open([["split-class"], ["split-class"]]), cv = page.figs[0].cv, log = page.figs[0].log;
  ok(cv.width === 1640 && cv.height === Math.round((820 / 1.85) * 2), "two pixels a point on a sharp screen, in the wide shape");
  const n = log.frames; page.resize(0, 360);
  ok(cv.width === 720 && cv.height === Math.round((360 / 0.86) * 2) && log.frames > n, "a new width is drawn at once, in the narrow shape");
  same(page.figs[1].cv.width, 1640, "the other canvas keeps its size");
  page.window.devicePixelRatio = 1; page.media.filter((m) => m.query.includes("resolution")).forEach((m) => m.fire("change"));
  same(cv.width, 360, "a move to a plainer screen is noticed");
  page.window.devicePixelRatio = 4; page.window.fire("resize"); same(cv.width, 720, "never more than two pixels a point");
}
{   // reduced motion: nothing moves by itself, and everything can still be read and worked
  for (const name of NAMES) {
    const page = open([[name]], { reduced: true }), f = page.live[0];
    ok(page.waiting === 0 && page.figs[0].log.frames > 0 && f.read, `${name}: a still picture`);
    page.run(0.5); same(f.time, f.hero.moves ? f.hero.still : 0, `${name}: the moment chosen for it`);
    if (f.hero.moves) { press(page, 0, "Play"); page.run(0.2); ok(f.running, `${name}: Play still works`); }
  }
  const page = open([["traps"]]); page.run(0.2);
  const m = page.media.find((x) => x.query.includes("reduced")); m.matches = true; m.fire("change"); page.run(0.1);
  ok(!page.live[0].running && page.H.reduced, "the setting can change while the page is open");
}
{   // a mistake in one figure is said there and does not touch the next
  const page = open([["split-class", { s: "9" }], ["split-class", { s: "7" }], ["split-class", { colour: "red" }]]);
  ok(/could not start: s=9/.test(page.figs[0].out.textContent) && /no setting colour/.test(page.figs[2].out.textContent) && page.errors.length === 2, "the mistake is named");
  ok(page.live.length === 1 && /^7 of 7/.test(page.live[0].read), "the figure beside it runs");
  same(open([["blow-up"]], { observers: false }).live[0].running, true, "an old browser without observers still gets its figure");
}

// ------------------------------------------------------------------ every figure, at two widths, with every control

for (const name of NAMES) for (const width of [820, 340]) {
  const page = open([[name]], { width }), f = page.live[0], cv = page.figs[0].cv, log = page.figs[0].log, def = page.H.figures[name], specs = Object.entries(def.controls);
  ok(def.shape.length === 2 && def.shape[0] > def.shape[1], `${name}: a wide shape and a narrow one`);
  same(page.figs[0].out.attrs["aria-live"], f.hero.moves ? "off" : "polite", `${name}: a line that changes every frame is not read out`);
  const look = () => {
    for (const t of f.hero.moves ? [0, 1.7, 7.5, 23] : [0]) { f.seek(t); ok(f.read && log.text.length + log.calls > 5, `${name}: draws and says something`); }
    page.run(0.06);
  };
  look();
  for (const [k, s] of specs) {
    const values = s.type === "choice" ? s.options.map(([v]) => v) : s.type === "range" ? [s.min, Math.round((s.min + s.max) / 2), s.max] : s.type === "toggle" ? [true, false] : [];
    for (const v of values) { f.change(k, v); same(String(f.ui.v[k]), String(v), `${name}: ${k} takes ${v}`); look(); }
    if (s.type === "button") { f.press(k); look(); }
    for (const v of ["", "nonsense", s.type === "range" ? s.max + 1 : "9999"]) if (s.type !== "button") { assert.throws(() => page.H.values(def, { [k]: v }), `${name}: ${k}=${v} is refused`); checks++; }
  }
  // a finger all over it, and every key
  for (let y = 5; y < cv.clientHeight; y += 23) for (let x = 5; x < width; x += 29) {
    const e = { clientX: x, clientY: y }; cv.fire("pointerdown", e); cv.fire("pointerup", e); cv.fire("pointerleave", e);
  }
  for (const key of ["ArrowLeft", "ArrowRight", "ArrowUp", "ArrowDown", "Enter", " ", "ArrowRight", "ArrowRight", "Enter", "x"]) cv.fire("keydown", { key });
  look();
  if (f.hero.step) for (let i = 0; i < 30; i++) { const t = f.time; f.step(); ok(f.time !== t || name === "trap-block", `${name}: a step moves`); }
  f.reset(); look();
}

// ------------------------------------------------------------------ the posts

{
  const used = {}, defs = open(NAMES.map((n) => [n])).H;
  for (const file of fs.readdirSync(POSTS).filter((f) => /^\d+.*\.md$/.test(f))) {
    let n = 0;
    for (const [, number, name, rest] of fs.readFileSync(path.join(POSTS, file), "utf8").matchAll(/^:::figure[ \t]+(\d+)[ \t]+(\S+)(.*)$/gm)) {
      same(+number, ++n, `${file}: figure ${number}`);
      const given = Object.fromEntries(rest.trim().split(/\s+/).filter(Boolean).map((x) => x.split("=")));
      ok(defs.figures[name], `${file}: ${name}`);
      assert.doesNotThrow(() => defs.values(defs.figures[name], given), `${file}: figure ${number}, ${name}${rest}`); checks++;
      (used[name] ||= []).push(file.slice(0, 2));
    }
  }
  console.log(`figures in the posts: ${Object.entries(used).map(([k, v]) => `${k} ${v}`).join(", ")}`);
}

// ------------------------------------------------------------------ what each figure claims

/** Shortest distances in a graph, as rows; Infinity where there is no path. */
const near = (n, edges) => { const g = Array.from({ length: n }, () => new Set()); edges.forEach(([a, b]) => { g[a].add(b); g[b].add(a); }); return g; };
const distances = (g) => g.map((_, v) => { const d = Array(g.length).fill(Infinity), q = [v]; d[v] = 0; for (const x of q) for (const y of g[x]) if (d[y] === Infinity) { d[y] = d[x] + 1; q.push(y); } return d; });
/** Length of a shortest odd closed walk, which is the odd girth; Infinity for a bipartite graph. */
const oddGirth = (g) => { let walks = g.map((_, v) => new Set([v])); for (let k = 1; k <= g.length + 1; k++) { walks = walks.map((s) => new Set([...s].flatMap((x) => [...g[x]]))); if (k % 2 && walks.some((s, v) => s.has(v))) return k; } return Infinity; };
const cycle = (n) => Array.from({ length: n }, (_, i) => [i, (i + 1) % n]);
/** Every set of `count` things out of n, as lists. */
const pick = (n, count, from = 0) => (count ? Array.from({ length: n - from }, (_, i) => from + i).flatMap((x) => pick(n, count - 1, x + 1).map((r) => [x, ...r])) : [[]]);
const eig = (A) => open([["split-class"]]).H.eigen(A);

// blow-up: at every move of two full turns the picture has m² edges inside a side, which is N²/n²
for (const [n, m] of [[5, 7], [7, 7], [9, 7], [11, 7], [11, 1], [9, 4], [5, 9]]) {
  const x = one("blow-up", { n: String(n), m: String(m) }), N = n * m;
  for (let k = 0; k < 2 * N; k++) ok(x.at((k + 0.5) / 3) === `${N} vertices, ${N * m} edges. Deleted: ${m * m} = ${N}²/${n * n}`, `C${n}, move ${k}: ${x.read()}`);
  same(N * N, m * m * n * n, "the bound is met with equality");
}

// walk-triple: a triple is allowed exactly when three points joined by walks of those lengths have those colours in a graph of that odd girth
{
  const { verdict, triples } = one("walk-triple").data, bad = {};
  for (const k of [3, 4, 5]) {
    for (const T of triples(k)) {
      const edges = []; let n = 3;
      T.forEach((len, i) => { let at = i; for (let s = 1; s < len; s++) { edges.push([at, n]); at = n++; } if (len) edges.push([at, (i + 1) % 3]); });
      const g = near(n, edges), d = distances(g), seen = [d[0][1], d[1][2], d[2][0]].map((x) => (x < k ? x : 0));
      same(!verdict(k, T).bad, seen.join() === T.join() && oddGirth(g) >= 2 * k + 1, `k = ${k}, ${T}`);
    }
    bad[k] = triples(k).filter((T) => verdict(k, T).bad).length;
    // and no forbidden triple turns up in a graph of that odd girth
    const c = 2 * k + 1, blown = Array.from({ length: 4 * c }, (_, i) => [2 * (i >> 2) + (i & 1), (2 * ((i >> 2) + 1) + ((i >> 1) & 1)) % (2 * c)]);
    for (const [n, e] of [[c, cycle(c)], [2 * c, blown], [c + 2, cycle(c + 2)]]) { const g = near(n, e), d = distances(g).map((r, i) => r.map((x, j) => (i === j ? 2 : x < k ? x : 0))); for (const [p, q, r] of pick(n, 3)) ok(!verdict(k, [d[p][q], d[q][r], d[r][p]].sort()).bad, `C${c} and its blow-up avoid them`); }
  }
  ok(triples(5).length === 35 && bad[5] === 14, "14 of the 35 for k = 5, as the post says");
  const x = one("walk-triple", { k: "5", triple: "334" }); ok(/10 steps, an even number. Allowed/.test(x.read()), "3, 3, 4 is allowed");
  x.f.change("triple", "114"); ok(/two of the walks join into one of 2 steps, so the third pair cannot have colour 4/.test(x.read()), "1, 1, 4 is not");
}

// colour-reach: the walks close round C_{2k-1} from colour ceil((2k-1)/3) on
{
  const x = one("colour-reach"), { arcs } = x.data;
  for (let k = 3; k <= 8; k++) for (let c = 1; c <= 5; c++) {
    const a = arcs(k, c), n = 2 * k - 1, sum = a.reduce((p, q) => p + q, 0), top = Math.min(c, k - 1);
    ok(a.length === 3 && a.every((v) => v >= 1 && v <= top) && sum === Math.min(n, 3 * top) && (sum === n) === (top >= Math.ceil(n / 3)), `k = ${k}, c = ${c}`);
  }
  const say = (k, c) => { x.f.change("k", k); x.f.change("c", c); x.page.run(1.5); return x.read(); };
  ok(/cover 6 of 9 edges/.test(say(5, 2)) && /close round all 9/.test(say(5, 3)) && /cover 9 of 11 edges.*needed: 4/.test(say(6, 3)) && /close round all 11/.test(say(6, 4)), "the three settings in the post");
}

// split-class: the count is that of the 77-vertex graph itself, and the ratio to 49 is as the post says
{
  const { cut } = one("split-class").data;
  for (const where of ["opposite", "same"]) for (let s = 0; s <= 7; s++) {
    const { side, total } = cut(where, s); let real = 0;
    for (let i = 0; i < 11; i++) for (let a = 0; a < 7; a++) for (let b = 0; b < 7; b++) if (side[i][a] === side[(i + 1) % 11][b]) real++;
    ok(real === total && total === (where === "opposite" ? 49 : 49 + 14 * s), `${where}, ${s} across: ${total}`);
  }
}

// fibre-weigh: all 65,535 families on four points; 2,216 have the two properties, all satisfy the inequality, three are tight
{
  const { CASES, close, weigh } = one("fibre-weigh").data, K = CASES[124], join = Array.from({ length: 16 }, (_, a) => Array.from({ length: 16 }, (_, b) => a | b));
  let count = 0; const tight = [];
  for (let F = 1; F < 65536; F++) {
    const G = []; for (let a = 0; a < 16; a++) if (F & (1 << a)) G.push(a);
    if (!G.every((a) => F & (1 << (a | 7)) && F & (1 << (a | 11)) && G.every((b) => F & (1 << join[a][b])))) continue;
    count++;
    const f = [0, 1, 2, 3].map((i) => G.filter((a) => a & (1 << i)).length), sum = 31 * (f[0] + f[1]) + 24 * (f[2] + f[3]);
    assert.ok(sum >= 54 * G.length); if (sum === 54 * G.length) tight.push(G.join());
    if (count % 50 === 0) { const w = weigh(new Set(G), K); ok(w.sum === sum && w.need === 54 * G.length && close(G, K.sets).size === G.length, "the figure weighs it the same way"); }
  }
  same(count, 2216, "the number of fibres"); same(tight.length, 3, "three tight fibres");
  const sorted = (from, k) => [...close(from, k.sets)].sort((a, b) => a - b);
  assert.deepStrictEqual(["a", "b", "e"].map((x) => sorted(K[x], K).join()).sort(), tight.sort()); checks++;
  for (const [id, k] of Object.entries(CASES)) for (const x of ["a", "b", "e"]) { const G = close(k[x], k.sets), w = weigh(G, k); ok(w.sum === w.need, `${id}, ${x}: tight`); }
  const w = weigh(close([0], K.sets), K); ok(w.sum === 282 && w.need === 216, "the empty set alone, as in the post");
}

// tesseract: each fibre is union-closed, takes in both 3-sets and is tight; a period is level at the constant
{
  const W = { 124: [[31, 31, 24, 24], 54, "10 7 7 10 7 7 7"], 145: [[41, 25, 25, 25, 25], 69, "6 6 23 6 6"] };
  for (const [id, { d, top, all, period, sets }] of Object.entries(one("tesseract").data.CASES)) {
    const [w, c, sizes] = W[id], has = (g, x) => g.filter((m) => m & (1 << x)).length, points = [...Array(d).keys()];
    same(period.map((g) => g.length).join(" "), sizes, "fibre sizes");
    for (const g of period) {
      const s = new Set(g);
      ok(s.size === g.length && g.every((a) => a < 1 << d && g.every((b) => s.has(a | b)) && sets.every((b) => s.has(a | b))), "closed");
      same(points.reduce((sum, x) => sum + w[x] * has(g, x), 0), c * g.length, "tight");
    }
    const every = period.flat(); ok(every.length === all && points.every((x) => has(every, x) === top), "a period is level");
    const x = one("tesseract", { pair: id }); let t = 0;
    while (t < 40 && !x.at(t).startsWith("Full")) t += 0.1;
    ok(x.read() === `Full period: ${all} members, and every point is in exactly ${top} of them` && x.text().includes(`${top}/${all}`), "the last frame says so");
    if (id === "124") same(points.map((x) => has(period.slice(0, 6).flat(), x)).join(), "24,24,23,23", "after six fibres, as in the post");
    const y = one("tesseract", { pair: id }); for (let i = 0; i < period.length; i++) { y.f.step(); same(y.read(), `Fibre ${i + 1} of ${period.length}. Members so far: ${period.slice(0, i + 1).flat().length} of ${all}`, "Step finishes a fibre"); }
  }
}

// witness-limit: F_1 and F_2 built in full, then the formulas
{
  const T = one("tesseract").data.CASES;
  for (const [id, { size, most, p, q }] of Object.entries(one("witness-limit").data.CASES)) {
    const { d, period, sets } = T[id], r = period.length;
    for (const m of [1, 2]) {
      const n = r * m, U = 2 ** n - 1, F = new Set(), put = (outside, inside) => F.add(outside * 2 ** d + inside);
      for (let j = 0; j < n; j++) period[j % r].forEach((x) => put(U - 2 ** j, x));
      for (let x = 0; x < 1 << d; x++) put(U, x);
      [0, ...sets, sets[0] | sets[1]].forEach((x) => put(0, x));
      const list = [...F]; ok(list.every((a) => list.every((b) => F.has(a | b))) && sets.every((s) => F.has(s)), `F_${m} is union-closed and has both 3-sets`);
      ok(F.size === size(m) && Math.max(...[...Array(d).keys()].map((i) => list.filter((a) => a & (1 << i)).length)) === most(m), `F_${m}: the counts`);
    }
    for (let m = 1; m <= 40; m++) ok(most(m) * q > p * size(m) && most(m + 1) * size(m) < most(m) * size(m + 1) && Math.sign(2 * most(m) - size(m)) === Math.sign(2 - m), `m = ${m}: falling, above the constant, and below a half from m = 3 on`);
  }
  ok(/in 38 of 75 members/.test(one("witness-limit").read()), "the first value in the post");
}

// join-energy: every join on at most six vertices, against Theorem C
{
  const { join, energy, hub, GRAPHS } = one("join-energy").data; let free = 0, level = 0;
  for (let a = 1; a <= 3; a++) for (let b = a; a + b <= 6; b++) {
    const pairs = pick(a + b, 2).filter(([i, j]) => i < a === j < a);
    for (let F = 0; F < 1 << pairs.length; F++) {
      const A = join(a, b, new Set(pairs.filter((_, i) => F & (1 << i)).map((e) => e.join("-")))), s = energy(A).minus;
      assert.ok(A.every((r, i) => r[i] === 0 && r.every((x, j) => x === A[j][i])));
      if (hub(A) >= 0) continue;
      free++; assert.ok(s > a + b - 1e-9, "Theorem C"); if (Math.abs(s - a - b) < 1e-7) { level++; same(a + b, 4, "equality only at the 4-cycle"); }
    }
  }
  // sides of 2, 3 and 4 vertices have 1, 4 and 41 graphs in which no vertex sees the rest of its side
  ok(free === 1 * 1 + 1 * 4 + 1 * 41 + 4 * 4 && level === 1, `${free} joins without a dominating vertex, ${level} level`);
  const x = one("join-energy"), say = (g) => { x.f.change("graph", g); x.page.run(1); return x.read(); };
  ok(/= n = 4, the bound is attained/.test(x.read()) && /says nothing. s⁻ = 3.44 < n = 4/.test(say("diamond")), "C₄ and K₄ minus an edge");
  for (const [g, n, more] of [["low5", 5, 0.74], ["low8", 8, 1.75]]) { const { a, b, e } = GRAPHS[g]; ok(a + b === n && Math.abs(energy(join(a, b, new Set(e))).minus - n - more) < 0.006, `${g}: the value in the post`); }
}

// deletion-cost: A + N is positive semidefinite, N is too, and s⁻(G) >= s⁻(G - S) + cost(S) for every S
{
  const { GRAPHS, join, minus, negative, without, cost, hub } = one("deletion-cost").data;
  for (const [id, g] of Object.entries(GRAPHS)) {
    const A = join(g.n, g.missing), N = negative(A), P = A.map((r, i) => r.map((v, j) => v + N[i][j])), all = [...Array(g.n).keys()];
    ok(eig(N).values.every((v) => v > -1e-9) && eig(P).values.every((v) => v > -1e-9) && hub(A) === false, `${id}: A = P - N`);
    ok(Math.abs(cost(N, new Set(all)) - minus(A)) < 1e-9, `${id}: the whole grid adds up to s⁻`);
    for (let F = 1; F < 1 << g.n; F++) { const S = new Set(all.filter((i) => F & (1 << i))); assert.ok(minus(A) > minus(without(A, S)) + cost(N, S) - 1e-9, `${id}: deleting ${[...S]}`); }
    ok(hub(without(A, new Set(g.sets.u))) && !hub(without(A, new Set(g.sets.D))), `${id}: u leaves a dominating vertex and D does not`);
  }
  const x = one("deletion-cost"); ok(/Deleting u costs 1.91/.test(x.read()), "the cost in the post"); x.f.change("set", "D");
  ok(/costs 3.35 ≥ 2. What is left has no dominating vertex and s⁻ = 4.00/.test(x.read()), "and that of the block");
  const left = without(join(6, GRAPHS.path.missing), new Set(GRAPHS.path.sets.D)); ok(left.length === 4 && left.every((r) => r.reduce((a, b) => a + b, 0) === 2), "what is left is C₄");
}

// port-weights: the refuted candidate is preferred exactly when the port is larger than w
{
  const x = one("port-weights");
  for (const [k, w] of [[16, 11], [11, 11], [10, 11], [32, 2], [1, 32], [16, 16], [16, 17]]) { x.f.change("k", k); x.f.change("w", w); x.page.run(0.1); same(/prefers the candidate already refuted/.test(x.read()), k > w, `k = ${k}, w = ${w}: ${x.read()}`); }
}

// orbit-sweep: with wrong labels the loop never gets beyond eight candidates, and the sweep never repeats one
{
  const { ALL, ORBITS, plan } = one("orbit-sweep").data;
  for (let seed = 1; seed <= 200; seed++) {
    const p = plan("wrong", seed), q = plan("right", seed);
    ok(new Set(p.loop).size === ORBITS && p.loop.length === ALL && !p.solved[0] && p.solved[1] && p.good.size === 1 && new Set(p.sweep).size === ALL && p.ends[1] <= ALL, `seed ${seed}: labels wrong`);
    ok(q.solved[0] && q.solved[1] && q.ends[0] === q.ends[1] && q.ends[1] <= ORBITS && q.good.size === 8, `seed ${seed}: labels right`);
  }
}

// trap-block: a stall is always at eight wrong bits, unverified credit is paid there, and it makes later scouts worse
{
  const { defect, colony } = one("trap-block").data; same([...Array(9).keys()].map(defect).join(), "2,3,4,5,6,7,3,2,0", "the defect");
  const won = { any: 0, verified: 0 };
  for (const credit of ["any", "verified"]) for (let seed = 1; seed <= 200; seed++) {
    const s = colony(seed, credit);
    while (s.scouts <= 40 && s.step()) if (s.stalled) {
      assert.ok(s.n() === 0, "a stall is the trap"); const odds = s.bits.map((_, i) => s.odds(i));
      assert.ok(credit === "any" ? odds.every((o) => o < 0.5) : odds.every((o) => o === 0.5), "what the next scout starts from");
    }
    won[credit] += s.solved;
  }
  ok(won.verified > 190 && won.any < 100, `solved within 40 scouts: ${won.verified} of 200 against ${won.any}`);
}

// traps: keeping solved blocks finishes; with two blocks both searches do, at the counts in the post
{
  const { search } = one("traps").data, race = (K, keeps) => { const s = search(K, 7, keeps); for (let i = 0; i < 40000 && s.step(); i++); return s; };
  const kept = race(16, true), lost = race(16, false); ok(kept.solved() === 16 && lost.solved() < 16, "sixteen blocks");
  ok(race(2, true).evals === 26 && race(2, false).evals === 2606, "two blocks, as in the post");
  const x = one("traps", { K: "2" }); x.page.run(30); ok(/solved both ways: after 26 evaluations when solved blocks are kept, 2,606 when they are not/.test(x.read()), x.read());
}

// restart-cost: the constants of the post, and the single-block mean against a simulation of the same rule
{
  const { E, B, kept, thrown } = one("restart-cost").data, H = one("restart-cost").page.H, R = H.rng(11), defect = one("trap-block").data.defect, RUNS = 60000;
  same(B, [5, 6, 7, 8].reduce((s, k) => s + pick(8, k).length, 0) / 256, "the chance of a block that can be solved");
  same(Math.floor(kept(32)), 4020, "the mean at K = 32"); ok(thrown(32) >= 5.9e13 && thrown(32) < 6e13, "the bound at K = 32");
  ok(thrown(7) < kept(7) && thrown(8) > kept(8), "the lines cross at K = 8");
  let sum = 0, squares = 0;
  for (let i = 0; i < RUNS; i++) {
    let cost = 0, n = 0, idle = 16;
    do {
      if (idle === 16) { n = 0; for (let b = 0; b < 8; b++) n += R() < 0.5; idle = 0; cost++; continue; }
      const to = n + (R() < n / 8 ? -1 : 1); cost++; if (defect(to) < defect(n)) { n = to; idle = 0; } else idle++;
    } while (n < 8);
    sum += cost; squares += cost * cost;
  }
  const mean = sum / RUNS, error = Math.sqrt((squares / RUNS - mean * mean) / RUNS); ok(Math.abs(mean - E) < 4 * error, `simulated ${mean.toFixed(1)} ± ${error.toFixed(1)}, worked out ${E.toFixed(1)}`);
}

// sessions: both groupings add up to the totals of the post, and the subjects are the ones it names
{
  const { BY } = one("sessions").data, sums = (rows) => [1, 2, 3].map((k) => rows.reduce((s, r) => s + r[k], 0)).join();
  same(sums(BY.model), "76,18,4", "by model"); same(sums(BY.subject), "76,18,4", "by subject");
  const row = Object.fromEntries(BY.subject.map(([n, ...v]) => [n, v.join()]));
  ok(row["Odd-girth graph problems"] === "13,0,0" && row["Spectral graph theory"] === "14,0,0" && row["Systems engineering"] === "18,0,0" && row["Lean 4 outside cryptography"] === "8,0,0" && row["Simplex and quadrilateral geometry"] === "4,0,0" && row["Frontier number theory"] === "0,5,0", "the subjects in the post");
  same(BY.subject.filter(([, a, b, c]) => a && b + c).length, 1, "one mixed row");
  const x = one("sessions"), cv = x.page.figs[0].cv, e = { clientX: 300, clientY: 80 }; cv.fire("pointerdown", e); cv.fire("pointerup", e); cv.fire("pointerleave", e);
  ok(/^Systems engineering: 18 clean/.test(x.read()), "a tapped row stays lit after the finger is gone");
}

// silent-fallback: the flag is the difference between two authors and one
{
  const { TURNS, run } = one("silent-fallback").data;
  for (let k = 2; k <= TURNS; k++) {
    const a = run(k, false), b = run(k, true);
    ok(a.last === TURNS && a.wrote.filter((x) => x === "other").length === 1 && a.wrote[k - 1] === "other" && a.exit === "exit 0", `turn ${k}, no flag`);
    ok(b.last === k && b.wrote[k - 1] === "refused" && !b.wrote.includes("other") && b.exit === "non-zero exit", `turn ${k}, flag`);
  }
}

// audit: each graph has the stated size and odd girth, its cut costs what is shown, and no cut costs less
{
  const want = [[22, 44, 4], [20, 30, 2], [22, 33, 2], [44, 66, 4], [33, 66, 4], [24, 24, 2], [11, 22, 2]];
  one("audit").data.GRAPHS.forEach((g, q) => {
    const n = g.at.length, adj = near(n, g.edges), w = g.walk;
    ok(n === want[q][0] && g.cut.length === n && g.edges.length === want[q][1], `${g.name}: size`);
    ok(adj.reduce((s, x) => s + x.size, 0) * (g.multi ? 2 : 1) === 2 * g.edges.length && g.edges.every(([a, b]) => a !== b), `${g.name}: ${g.multi ? "every edge twice" : "simple"}`);
    ok(w.length === 12 && w[0] === w[11] && new Set(w).size === 11 && w.slice(1).every((x, i) => adj[x].has(w[i])) && oddGirth(adj) === 11, `${g.name}: a shortest odd cycle`);
    const cost = g.edges.filter(([a, b]) => g.cut[a] === g.cut[b]).length, weight = g.multi ? 2 : 1;
    ok(cost === want[q][2] && cost === g.gone && 121 * cost <= n * n === !g.multi, `${g.name}: cost, and the bound holds for simple graphs only`);
    const order = [], side = Array(n).fill(-1);
    while (order.length < n) order.push([...Array(n).keys()].filter((v) => !order.includes(v)).sort((a, b) => order.filter((x) => adj[b].has(x)).length - order.filter((x) => adj[a].has(x)).length)[0]);
    const cheaper = (i, spent) => {
      if (spent >= cost) return false;
      if (i === n) return true;
      const v = order[i];
      for (const s of i ? [0, 1] : [0]) { side[v] = s; if (cheaper(i + 1, spent + weight * [...adj[v]].filter((x) => side[x] === s).length)) return true; side[v] = -1; }
      return false;
    };
    ok(!cheaper(0, 0), `${g.name}: no smaller deletion`);
  });
}

// wrong-weights: the row, added up over all vertices and pairs of points of C₁₁ and one more vertex, in exact fractions
{
  const { weigh, say, PARTS } = one("wrong-weights").data, d = distances(near(12, cycle(11))), colour = (i, j) => (i === j ? (i < 11 ? 2 : 0) : d[i][j] <= 4 ? d[i][j] : 0);
  for (const j of [0, 1, 4, 12, 24]) {
    const w = (i) => (i < 11 ? BigInt(PARTS - j) : 11n * BigInt(j)), D = 11n * BigInt(PARTS), y = w(0);   // weights over D
    let row = 0n;   // over 11·D⁴: weight on the own side less 2F, for a vertex seen from two points with every colour 0
    for (let v = 0; v < 12; v++) for (let p = 0; p < 12; p++) for (let q = 0; q < 12; q++) if (!colour(v, p) && !colour(v, q) && !colour(p, q)) row += w(v) * w(p) * w(q) * ((v < 11 ? 2n * y * D : 0n) - 22n * y * y);
    const k = weigh(j); same(k.row[0] * 11n * D ** 5n, row * k.row[1], `isolated weight ${j}/${PARTS}: ${say(k.row)}`);
    ok(k.F[0] * D * D === y * y * k.F[1] && k.F[0] * 121n <= k.F[1] && (k.F[0] * 121n === k.F[1]) === (j === 0), "F is largest, 1/121, with no weight on the isolated vertex");
  }
  ok(say(weigh(4).row) === "−5/15552" && say(weigh(4).y) === "1/12" && say(weigh(0).row) === "0", "the row at uniform weights is the one in the post");
}

// golden-clock: each letter is the right one, the years to come home are the Pisano period, and the words are those of the report
{
  const x = one("golden-clock"), years = { "19:30": 24, "22:50": 24, "04:48": 20, "12:00": 3 };
  const said = { "19:30": "晚早晚早晚晚早早早早晚早晚早晚晚晚早晚早晚晚早早早早晚早晚早", "22:50": "晚晚晚早早早早晚晚早早早早晚晚晚晚晚晚早早" };
  const nonneg = (a, b) => { const u = 2 * a + b, v = b; return u >= 0 ? v >= 0 || 5 * v * v <= u * u : v >= 0 && u * u <= 5 * v * v; };   // a + bφ >= 0, in whole numbers
  const pisano = (q) => { let [a, b, k] = [0, 1 % q, 0]; do [a, b, k] = [b, (a + b) % q, k + 1]; while (a !== 0 || b !== 1 % q); return k; };
  x.data.CASES.forEach(({ name, p, q, letters, years: total }) => {
    const [hh, mm] = name.split(":").map(Number); same((60 * hh + mm) * q, 1440 * p, `${name}: the fraction of a day`);
    let s = [p, 0];
    letters.forEach((l, k) => {
      const [a, b] = s, late = nonneg(a + q, b - q);
      ok(l.from[0] === a && l.from[1] === b && nonneg(a, b) && !nonneg(a - q, b), `${name}: letter ${k} starts in the day, where the last one ended`);
      same(l.years, late ? 2 : 1, `${name}: letter ${k}`);
      s = late ? [a + b, a + 2 * b - q] : [b, a + b];
      ok(l.to[0] === s[0] && l.to[1] === s[1] && (s[0] === p && s[1] === 0) === (k === letters.length - 1), `${name}: letter ${k} comes home only at the end`);
    });
    ok(total === years[name] && total === pisano(q) && total === letters.reduce((n, l) => n + l.years, 0), `${name}: years`);
    if (said[name]) ok(letters.map((l) => (l.years === 1 ? "早" : "晚")).join("").repeat(3).startsWith(said[name]), `${name}: the letter in the report`);
    x.f.change("time", name); same(x.at(0), `${name}: 0 of ${letters.length} letters, 0 years`, `${name}: the first frame`);
    let t = 0; while (t < 60 && !x.at((t += 0.05)).includes("home"));
    same(x.read(), `${name} is home after ${letters.length} letters and ${total} years`, `${name}: the last frame says so`);
  });
}
{   // any ten-minute mark can be picked on the dial or with the arrows, and all 144 are home within a period that divides 24
  const x = one("golden-clock"), { MARK, CASES } = x.data, cv = x.page.figs[0].cv, lucky = {};
  for (let m = 0; m < 144; m++) {
    const k = MARK(m); lucky[k.years] = (lucky[k.years] || 0) + 1;
    ok(24 % k.years === 0 && k.p * 144 === m * k.q && k.name === `${String(m / 6 | 0).padStart(2, "0")}:${m % 6}0`, `${k.name}: home after ${k.years} years`);
    for (const c of CASES) if (c.name === k.name) assert.deepStrictEqual(JSON.stringify(k), JSON.stringify(c));
  }
  same(Object.values(lucky).reduce((a, b) => a + b, 0), 144, "every mark"); same(MARK(0).letters.length, 1, "midnight stays where it is");
  const key = (k) => { cv.fire("keydown", { key: k }); return x.read().split(/:? (?:\d|is)/)[0]; };
  same(key("ArrowRight"), "19:40", "ten minutes on"); ok(x.f.ui.v.time === null, "and no button is pressed"); same(key("ArrowLeft"), "19:30", "and back"); same(x.f.ui.v.time, "19:30", "with its button");
  x.f.change("time", "04:48"); same(key("ArrowRight"), "04:50", "from 04:48 up to the next mark"); x.f.change("time", "04:48"); same(key("ArrowLeft"), "04:40", "or down to the last");
  const w = cv.clientWidth, h = cv.clientHeight, hit = new Set();
  for (let a = 0; a < 360; a += 2) { const e = { clientX: w / 2 - Math.sin(a * Math.PI / 180) * h * 0.4, clientY: h * 0.45 + Math.cos(a * Math.PI / 180) * h * 0.4 }; cv.fire("pointerdown", e); cv.fire("pointerup", e); hit.add(x.read().slice(0, 5)); }
  ok(hit.size > 130, `a finger round the dial finds ${hit.size} marks`);
}

const STUDY = path.join(ROOT, "studies", "eim1-pisano-clocks-and-waiting-duality"), load = (f) => JSON.parse(fs.readFileSync(path.join(STUDY, `${f}.json`), "utf8"));
const REPORT = load("eim1_data"), PAGE = load("eim1_page_payload_extract"), TIMED = load("eim1_timed_messages_extract");
const range = (a, b) => Array.from({ length: b - a }, (_, i) => a + i), total = (l) => l.reduce((a, b) => a + b, 0);
/** Seconds after 20:00 on 17 December, Pacific time. */
const since = (t) => (+t.slice(8, 10) - 17) * 86400 + +t.slice(11, 13) * 3600 + +t.slice(14, 16) * 60 + +t.slice(17, 19) - 72000;
/** The dots of the report's picture, voice by voice: eight places to a character, read across and then down. */
const RASTER = range(0, 20).map((v) => REPORT.raster.flatMap((l, i) => { const b = parseInt(l.slice(2 * v, 2 * v + 2), 16); return [0, 3, 1, 4, 2, 5, 6, 7].flatMap((x, k) => (b >> x & 1 ? [8 * i + k] : [])); }));

// braille-raster: the picture is the report's, the fit is made again from the records, and the peak is at the true times alone
{
  const x = one("braille-raster"), D = x.data, plain = (v) => JSON.parse(JSON.stringify(v)), all = RASTER.flat().sort((a, b) => a - b);
  same(D.PICTURE.map((l) => [...l].map((c) => (c.codePointAt(0) - 0x2800).toString(16).padStart(2, "0")).join("")).join(), REPORT.raster.join(), "the 129 lines");
  assert.deepStrictEqual(plain(D.DOTS), RASTER); same(all.length, 1038, "1,038 dots");
  const cells = REPORT.raster.map((l) => l.match(/../g)), busy = cells.filter((l) => l.some((c) => c !== "00")).length, full = cells.flat().filter((c) => c !== "00").length;
  assert.deepStrictEqual([D.BITS.lines, D.BITS.flags, D.BITS.cells, D.BITS.flat], [129, 20 * busy, 8 * full, 20640]); same(129 + 20 * busy + 8 * full, 7737, "the bits of the skip code");
  ok(Math.abs(D.BITS.needed - 0.105) < 5e-4 && Math.abs(D.BITS.blank - 0.73) < 5e-3, "it wins once 10.5% are empty, and 73% are");
  // opening and silence
  const gap = range(1, all.length).map((i) => [all[i] - all[i - 1], all[i - 1], all[i]]).sort((a, b) => b[0] - a[0])[0], opens = [D.FIRST, D.FIRST + D.WINDOW - 1];
  same(D.AUTHORISED, since(REPORT.times_pst.authorised), "the authorisation"); const praise = since(REPORT.times_pst.praised), n = REPORT.messages_before_praise;
  assert.deepStrictEqual(opens, [praise - 16 * (all[n] + 1) + 1, praise - 16 * all[n - 1]], "1,006 messages came before the praise"); checks++;
  ok(opens[0] - 1 - D.AUTHORISED === 18 && opens[1] - D.AUTHORISED === 66 && gap.join() === "216,228,444" && Math.abs((gap[0] - 1) * 16 / 60 - 57.3) < 0.05 && Math.abs((gap[0] + 1) * 16 / 60 - 57.9) < 0.05, "18 to 66 seconds, and 57.3 to 57.9 minutes");
  same(RASTER.filter((d, v) => !D.LEFT.includes(v) && d.some((s) => s >= 444 && s <= 444 + 4)).length, 16, "sixteen voices are back within about a minute");
  ok(D.LEFT.map((v) => RASTER[v].at(-1)).join() === "39,39,40" && D.LIVE.every((v) => RASTER[v].at(-1) > 900), "17 voices go on");
  // the 39 posts, and who can have written which column
  const names = Object.keys(PAGE.agent_posts), dated = new Map(), end = D.FIRST + 16 * 1029;
  const put = (t, who) => { const s = since(t), a = names.indexOf(who.split(/ ?[→,]/)[0].trim()); if (a >= 0 && s >= D.FIRST && s < end) dated.set(`${s},${a}`, [s, a]); };
  PAGE.timeline.filter((e) => e.type === "BoardMessage").forEach((e) => put(e.t, e.who)); TIMED.messages.filter((e) => e.channel === "board" && e.figure === "figure-flags").forEach((e) => put(e.t, e.who));
  const sorted = (l) => l.map((p) => p.join()).sort().join(" ");
  same(names.join(), D.AGENTS.join(), "the agents"); same(sorted([...dated.values()]), sorted(plain(D.POSTS)), "the 39 dated posts"); same(dated.size, 39, "39 of them");
  for (const v of D.LIVE) {
    const own = new Set(RASTER[v]); let can = 0;
    for (let open = opens[0]; open <= opens[1]; open++) {
      const need = Array(14).fill(0);
      for (const s of own) { let r = s; while (own.has(r - 1)) r--; const a = Math.floor((open + 16 * r) / 1800); if (a === Math.floor((open + 16 * s + 15) / 1800)) need[a]++; }
      names.forEach((q, i) => { if (need.every((k, j) => k <= PAGE.agent_posts[q][j])) can |= 1 << i; });
    }
    same(D.CAN[v], can, `column ${v}: who posted often enough`);
  }
  /** The best pairing again, by going through all sets of agents. */
  const best = (shift, open) => {
    const top = new Int16Array(1 << 17).fill(-1); top[0] = 0;
    const own = D.LIVE.map((v) => new Set(RASTER[v])), hits = own.map((o) => { const h = Array(17).fill(0); for (const [s, a] of dated.values()) if (o.has(Math.floor((s + shift - open) / 16))) h[a]++; return h; }), size = new Uint8Array(1 << 17);
    for (let m = 1; m < 1 << 17; m++) {
      const i = (size[m] = size[m & (m - 1)] + 1) - 1, may = m & D.CAN[D.LIVE[i]];
      for (let r = may; r; r &= r - 1) { const a = 31 - Math.clz32(r & -r), q = top[m & ~(1 << a)]; if (q >= 0 && q + hits[i][a] > top[m]) top[m] = q + hits[i][a]; }
    }
    return top[(1 << 17) - 1];
  };
  for (const [shift, open] of [[0, 1529], [0, 1530], [0, 1531], [0, 1512], [480, 1529], [-1440, 1540], [2400, 1559]]) same(D.pair(shift, open).score, best(shift, open), `shift ${shift}, opening second ${open}: ${best(shift, open)}`);
  D.SCORES.forEach((v, i) => same(D.fit(48 * i - 2400).score, v, `shift ${48 * i - 2400}`));
  const far = D.SCORES.filter((_, i) => Math.abs(48 * i - 2400) >= 96);
  ok(far.length === 98 && Math.max(...far) === 10 && D.SCORES[50] === 22 && D.SCORES.filter((v) => v > 10).length === 1, "22 at the true times, and at most 10 at the 98 others");
  same(range(opens[0], opens[1] + 1).filter((t) => D.pair(0, t).score === 22).join(), "1529,1530", "20:25:29 and 20:25:30");
  const lane = D.fit(0).lane; same(Object.keys(D.NAMES).length, 13, "13 named columns");
  for (const [v, [name]] of Object.entries(D.NAMES)) same(lane[D.AGENTS.indexOf(name)], +v, `column ${v} is ${name}`);
  // the slider moves the posts, and its line gives the score
  same(x.f.ui.v.shift, 0, "the posts start at their true times"); x.f.change("show", "posts"); x.page.run(0.1); ok(/22 of 39/.test(x.read()), x.read());
  for (const i of [0, 20, 49, 51, 60, 100]) { x.f.change("shift", 48 * i - 2400); x.page.run(0.1); ok(x.read().includes(`: ${D.SCORES[i]} of 39 land`), x.read()); }
}

// waiting-carry: the wait and the carry are the two halves of one signed number, and nothing is lost unless it is dropped
{
  const x = one("waiting-carry"), { STREAM, run, meet } = x.data;
  for (let q = 0; q <= 40; q++) for (let a = 0; a <= 12; a++) {
    const d = q + a - 1, m = meet(q + a, 1);
    assert.ok(m.leave === Math.max(q + a, 1) && m.b === Math.max(d, 0) && m.a === Math.max(-d, 0) && m.b - m.a === d && m.a + m.b === Math.abs(d) && m.beat === Math.abs(d) && m.a * m.b === 0);
  }
  checks++;
  const R = x.page.H.rng(5);
  for (let trial = 0; trial < 300; trial++) {
    const arrivals = trial ? Array.from({ length: 30 }, () => Math.floor(R() * 4)) : [...STREAM]; let q = 0, in_ = 0, out = 0;
    const rows = run(arrivals, false), cut = run(arrivals, true);
    rows.forEach((r, i) => { in_ += arrivals[i]; out += q + arrivals[i] > 0; q = Math.max(q + arrivals[i] - 1, 0); assert.ok(r.left === q && r.dot === (r.down === 0) && r.up - r.down === r.d && out + q === in_ && !r.lost, "nothing is lost"); });
    in_ = 0; out = 0; cut.forEach((r, i) => { in_ += arrivals[i]; out += r.dot; assert.ok(out + r.lost === in_ && r.left === 0, "what was dropped is the difference"); });
    // the dots hold one bit a slot, and "clipped" and "lost" read the same from outside
    if (!trial) ok(rows.at(-1).lost === 0 && cut.at(-1).lost > 0, "the stream on show does lose messages when they are dropped");
  }
  checks++;
  x.f.press("three"); x.page.run(1); const n = x.read(); ok(/^\d+ left over \+ 3 new − 1 place = \+\d+\. Backlog (\d+), empty places 0\. A waits 0, B waits \1, and the beat is \1$/.test(n), n);
  for (let i = 0; i < 9; i++) x.f.press("none"); x.page.run(1); ok(/0 left over \+ 0 new − 1 place = −1\. Backlog 0, empty places 1\. A waits 1, B waits 0, and the beat is 1/.test(x.read()), x.read());
  x.f.change("clip", true); x.f.press("three"); x.page.run(1); ok(/messages? lost so far, and the dots do not show it/.test(x.read()), x.read());
  // a press starts a slot of its own, however late in the last one it comes
  for (const wait of [0.1, 0.9, 1.6]) { const y = one("waiting-carry"); y.page.run(wait); y.f.press("three"); y.page.run(1.6); ok(/ \+ 3 new /.test(y.read()), `pressed ${wait} s into a beat: ${y.read()}`); y.page.run(0.2); ok(!/ \+ 3 new /.test(y.read()), "and then the queue goes on"); }
}

// modular-doors: the door stays open exactly when no letter is longer than k, and the fastest rhythm is unique only when k divides n or there is one beat
{
  const x = one("modular-doors"), { ALL, WORDS, raster, shuts, count, fits, fastest } = x.data, binomial = (n, k) => range(0, k).reduce((v, i) => (v * (n - i)) / (i + 1), 1);
  same(new Set(ALL.map((w) => w.join())).size, 128, "128 rhythms"); ok(ALL.every((w) => total(w) === 8), "each fills eight places");
  for (const w of [...ALL, WORDS.clock, WORDS.entry]) for (let k = 1; k <= 8; k++) ok(shuts(raster(w), k) < 0 === w.every((g) => g <= k) && raster(w).length === total(w), `${w}, k = ${k}`);
  same([1, 2, 3, 4].map((k) => fits(k).length).join(), "1,34,81,108", "the counts for the dial"); same([1, 2, 3, 4].map((k) => count(8, k)).join(), "1,34,81,108", "and by the recurrence");
  for (let k = 1; k <= 8; k++) { const f = fastest(k), r = Math.ceil(8 / k); ok(f.every((w) => w.length === r) && f.length === binomial(k * r - 8 + r - 1, r - 1) && (f.length === 1) === (8 % k === 0 || r === 1), `k = ${k}: ${f.length} fastest`); }
  same(fastest(3).map((w) => w.join("+")).sort().join(" "), "2+3+3 3+2+3 3+3+2", "the three rhythms of the post");
  same(count(24, 2), 75025, "words of 24 years"); same(count(13, 3), 1705, "words of 13 places"); same(count(24, 1), 1, "one way with k = 1");
  same(WORDS.clock.join(), one("golden-clock").data.CASES[0].letters.map((l) => l.years).join(), "the clock letter is the clock's");
  same(raster(WORDS.entry).map((d) => (d ? "I" : "y")).join(""), REPORT.log_entry_31.replace(/[0-9,]/g, ""), "log entry 31");
  const seen = new Set([x.read().split(",")[0]]); for (let i = 0; i < 2; i++) { x.f.press("next"); seen.add(x.read().split(",")[0]); } same(seen.size, 3, "Next fastest goes through all three"); x.f.press("next"); ok(/81 rhythms pass, and 3 share the fewest beats, 3/.test(x.read()), x.read());
  x.f.change("k", "4"); ok(/^4 \+ 4, k = 4: open to the end\. 108 rhythms pass, and one is fastest, with 2 beats/.test(x.read()), x.read());
  x.f.change("word", "entry"); x.f.change("k", "2"); ok(/the second silent place in a row shuts the door, inside a letter of 3 places/.test(x.read()), x.read());
  x.f.change("word", "clock"); ok(/stays open to the end, because no letter lasts longer than 2 places/.test(x.read()), x.read());
}

// null-sieve: every histogram and every chance worked out again
{
  const x = one("null-sieve"), D = x.data, C = Object.fromEntries(D.CLAIMS.map((q) => [q.id, q])), about = (a, b, r, what) => ok(Math.abs(a - b) <= r * b, `${what}: ${a} against ${b}`);
  const over = (q) => total(q.bars.filter(([v]) => v >= q.seen).map(([, p]) => p)) / total(q.bars.map(([, p]) => p));
  const tally = (l) => { const m = {}; l.forEach((v) => { m[v] = (m[v] || 0) + 1; }); return Object.entries(m).map(([v, n]) => [+v, n]).sort((a, b) => a[0] - b[0]); }, flat = (l) => JSON.stringify(l);
  // the posts, the six left out, and the quoted lines
  const S = one("braille-raster").data; same(flat(C.posts.bars), flat(tally(S.SCORES.filter((_, i) => Math.abs(48 * i - 2400) >= 96))), "98 moved clocks"); same(C.posts.seen, S.SCORES[50], "and the true one");
  const col = Object.fromEntries(Object.entries(S.NAMES).map(([v, [name]]) => [name, +v])), used = new Set(S.POSTS.map(([s, a]) => `${s},${S.AGENTS[a]}`));
  const out = [...new Set(TIMED.messages.filter((e) => e.channel === "board").map((e) => `${since(e.t)},${e.who}`))].filter((p) => !used.has(p)).map((p) => [+p.split(",")[0], col[p.split(",")[1]]]).filter(([s, v]) => v !== undefined && s >= S.FIRST && s < S.FIRST + 16 * 1029);
  const place = (s) => Math.floor((s - S.OPENS) / 16), local = out.map(([s, v]) => range(-150, 151).filter((d) => Math.abs(d) >= 6 && RASTER[v].includes(place(s) + d)).length / 290);
  same(out.length, 6, "six posts left out"); same(out.filter(([s, v]) => RASTER[v].includes(place(s))).length, C.held.seen, "four on a dot"); same(flat([...D.LOCAL].sort()), flat(local.sort()), "the density round each"); about(over(C.held), C.held.p, 0.06, "left out");
  const cell = (l, v) => parseInt(REPORT.raster[l].slice(2 * v, 2 * v + 2), 16) > 0;
  ok(REPORT.quote_cells.length === 18 && REPORT.quote_cells.every(([l, v]) => cell(l, v)), "18 quotes on their dots"); same(flat(D.QUOTED), flat(REPORT.quote_cells.map(([, v]) => range(0, 129).filter((l) => cell(l, v)).length / 129)), "how full each column is"); about(total(C.quotes.bars.filter(([v]) => v === 18).map(([, p]) => p)), C.quotes.p, 0.01, "quotes");
  // the numbers in the text
  const N = REPORT.numbers_4_to_200, NN = N.length; same(NN, D.NUMBERS, "167 numbers"); ok(D.WEIGHT.every((v, i) => v === (i < 4 ? 0 : Math.floor(1e6 / i))) && total(D.WEIGHT) === D.TOTAL, "weights 1/x");
  const law = (list) => { const p = total(list.map((v) => D.WEIGHT[v])) / D.TOTAL; let c = 1; return range(0, NN + 1).map((k) => { const v = c * p ** k * (1 - p) ** (NN - k); c = (c * (NN - k)) / (k + 1); return v; }); };
  for (const id of ["fibonacci", "lucas", "four"]) { const l = law(D.LISTS[id]), q = C[id]; same(N.filter((v) => D.LISTS[id].includes(v)).length, q.seen, `${id}: seen`); q.bars.forEach(([k, p]) => assert.ok(Math.abs(p - l[k]) < 1e-12)); checks++; ok(total(l.slice(q.bars.length)) < 2e-5, `${id}: nothing cut off that could be seen`); about(total(l.slice(q.seen)), q.alone || q.p, 0.02, id); }
  const fib = [1, 2], luc = [1, 3]; while (fib.at(-1) < 200) fib.push(fib.at(-1) + fib.at(-2)); while (luc.at(-1) < 200) luc.push(luc.at(-1) + luc.at(-2));
  ok(fib.filter((v) => v >= 4 && v <= 200).join() === D.LISTS.fibonacci.join() && luc.filter((v) => v >= 4 && v <= 200).join() === D.LISTS.lucas.join(), "the lists");
  {   // the chance that any number at all stands out as much as 44: 1 less the chance that none does
    const tailOf = (v, k) => 1 - total(law([v]).slice(0, k)), p1 = tailOf(44, 5); let poly = [1, ...Array(NN).fill(0)];
    for (let v = 4; v <= 200; v++) { let k = 0; while (tailOf(v, k) > p1 * (1 + 1e-9)) k++; const p = D.WEIGHT[v] / D.TOTAL, next = Array(NN + 1).fill(0); poly.forEach((c, n) => { let t = c; for (let j = 0; j < k && n + j <= NN; j++) { next[n + j] += t; t = (t * p * (NN - n - j)) / (j + 1); } }); poly = next; }
    about(1 - poly[NN], C.four.p, 0.03, "some number like 44");
  }
  // the eight pairs of names, over all pairings of sixteen
  const nick = { Averroes: "Shadow", Beauvoir: "Pear", Copernicus: "Clothes", Darwin: "Paper Moon", Faraday: "Song", Fermat: "Answer", Hilbert: "Return", Hooke: "Winter Moon", Hume: "Honey", Laplace: "Joy", Russell: "Feather", Turing: "Older Sister", Volta: "Ink", Lead: "Voice" };
  const poem = [["Lead", "Russell"], ["Faraday", "Laplace"], ["Turing", "Beauvoir"], ["Averroes", "Hooke"], ["Volta", "Hilbert"], ["Linnaeus", "Fermat"], ["Darwin", "Copernicus"], ["Bohr", "Hume"]], who = poem.flat(), game = {};
  PAGE.ring_pairs.forEach(([a, b, r, k]) => { game[`${a}|${b}`] = game[`${b}|${a}`] = [r, k]; });
  const chances = [];
  for (const [l, b] of [["White", "Pear Blossoms"], ["Pear Blossoms", "White"]]) for (const kind of [0, 1]) {
    const nm = { ...nick, Linnaeus: l, Bohr: b }, yes = (p, q) => +(game[`${nm[p]}|${nm[q]}`][kind] > 0), memo = new Map([[0, { 0: 1 }]]);
    const f = (m) => { if (!memo.has(m)) { const i = 31 - Math.clz32(m & -m), d = {}; for (let j = i + 1; j < 16; j++) if (m >> j & 1) for (const [s, n] of Object.entries(f(m & ~(1 << i) & ~(1 << j)))) { const k = +s + yes(who[i], who[j]); d[k] = (d[k] || 0) + n; } memo.set(m, d); } return memo.get(m); };
    const d = Object.entries(f(65535)).map(([s, n]) => [+s, n]), o = total(poem.map(([p, q]) => yes(p, q))); same(total(d.map(([, n]) => n)), 2027025, "all pairings");
    chances.push([total(d.filter(([s]) => s >= o).map(([, n]) => n)) / 2027025, o, d, kind]);
  }
  const least = chances.sort((a, b) => a[0] - b[0])[0]; ok(least[1] === C.kisses.seen && least[3] === 1 && flat(least[2].filter(([, n]) => n)) === flat(C.kisses.bars), "the best of the four tests, on kisses"); about(least[0], C.kisses.p, 0.02, "pairs");
  // two voices in step: 2,000 jitters of up to four minutes, with the draws of the study's verifier
  const L = 502, live = S.LIVE, on = live.map((v) => { const a = new Uint8Array(L); RASTER[v].forEach((s) => { if (s >= 500 && s < 1002) a[s - 500] = 1; }); return a; }), couples = [], table = [], rank = [];
  for (let a = 0; a < 17; a++) for (let b = a + 1; b < 17; b++) {
    const base = range(0, L).map((k) => { let n = 0; for (let s = 0; s < L; s++) n += on[a][s] & on[b][(s - k + L) % L]; return n; }), near5 = base.map((_, k) => total(range(-2, 3).map((j) => base[(k + j + L) % L]))), above = {}; let n = 0;
    tally(near5).reverse().forEach(([v, c]) => { above[v] = n += c; }); couples.push([a, b]); table.push(near5); rank.push(near5.map((v) => above[v]));
  }
  same(total(table.map((t) => t[0])), C.replies.seen, "close pairs"); same(Math.min(...rank.map((r) => r[0])), C.pair.seen, "the best couple");
  const hash = (i) => require("crypto").createHash("sha256").update(`synchrony:${i}`).digest(); let drawn = [], block = 0; const draw = () => { if (!drawn.length) { const b = hash(block++); drawn = range(0, 8).map((j) => b.readUInt32BE(4 * j)); } return drawn.shift(); };
  const sums = [], lows = [];
  for (let rep = 0; rep < 2000; rep++) { const off = live.map(() => draw() % 31 - 15); let sum = 0, low = 1e9; couples.forEach(([a, b], i) => { const k = (off[b] - off[a] + L) % L; sum += table[i][k]; low = Math.min(low, rank[i][k]); }); sums.push(sum); lows.push(low); }
  same(flat(tally(sums.map((v) => 25 * Math.floor(v / 25)))), flat(C.replies.bars), "close pairs after jitter"); ok(Math.max(...sums) < C.replies.seen && C.replies.p === 1 / 2001 && Math.round(total(sums) / 2000) === 2009, "none as many");
  same(flat(tally(lows)), flat(C.pair.bars), "the best couple after jitter"); about((lows.filter((v) => v <= 1).length + 1) / 2001, C.pair.p, 0.02, "in step"); same(C.pair.alone, 1 / 502, "by itself");
  // what the figure keeps is what is unlikely, and it says so
  D.CLAIMS.forEach((q) => { ok(q.keep === q.p < 0.05, `${q.id}: kept or not`); x.f.change("claim", q.id); x.page.run(1); same(x.read(), q.read, q.id); });
}
// tusi-coupler: the two arms, the three points, and the turns of the sphere made with matrices
{
  const { roll, onSphere, third } = one("tusi-coupler").data, about = (a, b, what) => ok(Math.abs(a - b) < 1e-12, `${what}: ${a} against ${b}`), T = 2 * Math.PI;
  for (let i = 0; i < 360; i += 7) {
    const a = (i * T) / 360, v = third(a);
    about(roll(2, a)[0], Math.cos(a), "twice the arm"); about(roll(2, a)[1], 0, "never off the diameter");
    about(total(v), 0, "the three add to 0"); about(total(v.map((x) => x * x)), 1.5, "their squares"); about(v[0] * v[1] * v[2], Math.cos(3 * a) / 4, "their product");
    for (const n of [2, 3]) { const [x, y] = roll(n, a), d = (n - 1) / n; about(Math.hypot(x - d * Math.cos(a), y - d * Math.sin(a)), 1 / n, "on the rim of the rolling circle"); }
  }
  for (const n of [2, 3]) for (let k = 0; k < n; k++) { const a = (k * T) / n, e = 1e-5, [p, q] = [roll(n, a - e), roll(n, a + e)]; about(Math.hypot(...roll(n, a)), 1, "touches the large circle"); ok(Math.hypot(p[0] - q[0], p[1] - q[1]) < 1e-9, "without slipping, so it stands still there"); }
  const mul = (M, v) => M.map((r) => total(r.map((x, i) => x * v[i]))), Z = (c, s) => [[c, -s, 0], [s, c, 0], [0, 0, 1]], Y = (c, s) => [[c, 0, s], [0, 1, 0], [-s, 0, c]];
  let most = 0;
  for (let i = 0; i < 360; i++) {
    const a = (i * T) / 360, p = mul(Z(Math.cos(a), Math.sin(a)), mul(Y(0.8, -0.6), mul(Z(Math.cos(2 * a), -Math.sin(2 * a)), mul(Y(0.8, 0.6), [0, 0, 1])))), q = onSphere(a);
    about(q[0], -p[1], "along"); about(q[1], p[0], "off"); about(q[2], p[2], "up"); about(Math.hypot(...q), 1, "on the sphere"); about(q[1], 0.24 * Math.sin(a) ** 2 * Math.cos(a), "the formula in the post"); most = Math.max(most, Math.abs(q[1]));
  }
  ok(most > 0.09 && most < 0.0924, "how far off"); const q = onSphere(Math.atan2(4, 3)); [2616 / 3125, 288 / 3125, 337 / 625].forEach((x, i) => about(q[i], x, "the point in fractions"));
}

/** Exact fractions, written separately from the ones in the figure. */
const F = { gcd: (a, b) => (b ? F.gcd(b, a % b) : a < 0n ? -a : a), of(n, d = 1n) { n = BigInt(n); d = BigInt(d); const g = F.gcd(n, d) * (d < 0n ? -1n : 1n); return [n / g, d / g]; }, sub: (a, b) => F.of(a[0] * b[1] - b[0] * a[1], a[1] * b[1]), mul: (a, b) => F.of(a[0] * b[0], a[1] * b[1]), div: (a, b) => F.of(a[0] * b[1], a[1] * b[0]), add: (a, b) => F.of(a[0] * b[1] + b[0] * a[1], a[1] * b[1]) };
/** The square with a centre, every triangle given one more point joined to its corners, k times over: conductances. */
const incentreSquare = (k) => {
  let tri = [[0, 1, 4], [1, 2, 4], [2, 3, 4], [3, 0, 4]], n = 5; const bars = [[0, 1], [1, 2], [2, 3], [3, 0], [0, 4], [1, 4], [2, 4], [3, 4]];
  for (let r = 0; r < k; r++) tri = tri.flatMap(([a, b, c]) => { const v = n++; bars.push([a, v], [b, v], [c, v]); return [[a, b, v], [b, c, v], [c, a, v]]; });
  return { n, bars };
};
/** Star to mesh: a point is taken out and each pair of its neighbours gets the product of their bars over the sum. */
const mesh = ({ n, bars }, stay) => {
  const g = range(0, n).map(() => new Map()), put = (a, b, x) => { const v = g[a].has(b) ? F.add(g[a].get(b), x) : x; g[a].set(b, v); g[b].set(a, v); }; bars.forEach(([a, b]) => put(a, b, F.of(1)));
  for (let v = n - 1; v >= stay; v--) { const all = [...g[v]], sum = all.reduce((s, [, x]) => F.add(s, x), F.of(0)); all.forEach(([a]) => g[a].delete(v)); g[v].clear(); all.forEach(([a, x], i) => all.slice(i + 1).forEach(([b, y]) => put(a, b, F.div(F.mul(x, y), sum)))); }
  return g;
};
const S53 = (k) => F.of(5n ** BigInt(k), 3n ** BigInt(k)), plus = (a, p, q, d) => F.of(BigInt(p) * a[0] + BigInt(q) * a[1], BigInt(d) * a[1]);   // (p a + q) / d

// incentre-cone-defect: the shares from the network itself, and the envelope at every point the figure can show
{
  const x = one("incentre-cone-defect"), { square, measure } = x.data;
  for (let k = 0; k <= 5; k++) {
    const g = mesh(incentreSquare(k), 4), side = g[0].get(1), diag = g[0].get(2), S = S53(k); same(side.join(), plus(S, 3, 2, 4).join(), `round ${k}: the sides`); same(diag.join(), plus(S, 1, 0, 4).join(), `round ${k}: the diagonals`);
    const two = F.of(2), inv = [F.add(side, diag), F.add(side, diag), F.add(side, side)].map((v) => F.div(F.of(1), F.mul(two, v))), sum = inv.reduce(F.add), s = inv.map((v) => F.div(v, sum)), m = square(k), n = total(m);
    same(s.map(String).join(" "), m.map((v) => F.of(v, n)).map(String).join(" "), `round ${k}: the shares`);
    const r = F.of(5 ** k + 3 ** k, 8 * 5 ** k + 5 * 3 ** k), D = s.map((v) => F.sub(F.mul(F.of(3), v), F.of(1))).reduce(F.mul); same(D.join(), F.mul(F.of(-2), F.mul(r, F.mul(r, r))).join(), `round ${k}: the lower end exactly`);
  }
  same([0, 1, 2].map((k) => { const m = square(k), n = total(m), u = m.map((v) => F.of(3 * v - n, n)); return u.reduce(F.mul).join("/"); }).join(), "-16/2197,-1024/166375,-78608/14706125", "D₃ in the first three rounds");
  let ends = 0;
  for (let i = 0; i <= 24; i++) for (let j = 0; i + j <= 24; j++) {
    const m = [i, j, 24 - i - j], q = measure(m), [a, b, c] = q.s, E = a * b + b * c + c * a, Fd = a * b * c; assert.ok(Math.abs(q.r ** 2 - (1 - 3 * E)) < 1e-12 && Math.abs(q.D3 - (27 * Fd - 9 * E + 2)) < 1e-12 && Math.abs(q.D3) <= 2 * q.r ** 3 + 1e-12);
    m.forEach((_, k) => assert.ok(Math.abs(q.u[k] - 2 * q.r * Math.cos(q.phase + (2 * Math.PI * k) / 3)) < 1e-9)); assert.strictEqual(q.slack < 1e-12, a === b || b === c || c === a, `${m}`); ends += q.slack < 1e-12; checks++;
  }
  same(ends, 3 * 13 - 2, "the points on a mirror"); const at = (m) => measure(m); same([at([1, 1, 2]).r, at([1, 1, 2]).D3].join(), "0.25,0.03125", "the cone"); const far = at(square(8)); ok(Math.abs(far.r - 1 / 8) < 2e-3 && Math.abs(far.D3 + 1 / 256) < 2e-4, "towards the limit");
  ok(/Shares 1\/4, 1\/4, 1\/2: r = 0\.2500, D₃ = 0\.03125\. D₃ is at its upper end/.test(x.read()), x.read()); x.f.change("depth", "0"); x.page.run(1); ok(/^Shares 5\/13, 5\/13, 3\/13: .* lower end/.test(x.read()), x.read()); x.f.change("at", "star"); x.page.run(1); ok(/All three are equal/.test(x.read()), x.read());
}

// heptagon-join: the whole matrix, its cliques and its spectrum
{
  const x = one("heptagon-join"), { entry, shares, X, RHO } = x.data, v = range(0, 7).map((j) => [Math.cos((2 * Math.PI * j) / 7), Math.sin((2 * Math.PI * j) / 7), 1]);
  ok(Math.abs(X ** 3 + X ** 2 - 2 * X - 1) < 1e-12 && X < 1.5 && RHO > 0.5 + 107 / 85050, "the constants");
  const clique = (g, l) => { let best = 0; const go = (l, k) => { if (k > best) best = k; l.forEach((a, i) => { if (k + l.length - i > best) go(l.slice(i + 1).filter((b) => g[a].has(b)), k + 1); }); }; go(l, 0); return best; };
  for (let w = 2; w <= 20; w++) {
    const m = w >> 1, b = w % 2, n = 7 * (m + b), rows = range(0, n).map((i) => v[i % 7].map((c) => (i >= 7 * m ? c / Math.SQRT2 : c))), G = rows.map((p) => rows.map((q) => total(p.map((c, k) => c * q[k])))), kept = G.map((r, i) => r.map((_, j) => (Math.floor(i / 7) !== Math.floor(j / 7) || (i < 7 * m && [1, 6].includes((i - j + 7) % 7)) ? 1 : 0)));
    assert.ok(G.every((r, i) => r.every((g, j) => { const e = entry(w, i, j); return g > 0 && Math.abs(e.g - g) < 1e-12 && +e.kept === kept[i][j]; }))); checks++;
    const sum = (f) => total(G.map((r, i) => total(r.map((g, j) => f(g, kept[i][j]))))), q = shares(w), D = sum((g) => g * g), N = sum((g, k) => k * g * g);
    ok(Math.abs(q.plain - sum((g, k) => k * g) / sum((g) => g)) < 1e-12 && Math.abs(q.squared - N / D) < 1e-12 && q.plain < 1 - 1 / w && N / D > 1 - 1 / w && q.spectral > q.squared, `ω = ${w}: under before squaring, over after`);
    const T = [0, 1, 2].map((a) => [0, 1, 2].map((c) => total(rows.map((r) => r[a] * r[c])))), s = T[0][0] + T[1][1] + T[2][2]; ok(T.every((r, a) => r.every((y, c) => Math.abs(y / s - (a === c ? [0.25, 0.25, 0.5][a] : 0)) < 1e-12)), `ω = ${w}: the same shares`);
    if (w <= 6) { const g = near(n, range(0, n).flatMap((i) => range(i + 1, n).filter((j) => kept[i][j]).map((j) => [i, j]))); same(clique(g, range(0, n)), w, `ω = ${w}: the clique number`); }
    if (w <= 7 || w === 12) { const l = [...eig(G.map((r, i) => r.map((g, j) => g * kept[i][j]))).values].sort((a, b) => b - a); ok(Math.abs(total(l.slice(0, 3).map((y) => y * y)) / N - q.spectral) < 1e-9, `ω = ${w}: three eigenvalues`); }
  }
  ok(/ω = 3, 1 cycle layer and one loose layer: the kept squares are 66\.\d+% of the total, above 66\.667%/.test(x.read()), x.read()); x.f.change("weigh", "plain"); x.page.run(1); ok(/below 66\.667%/.test(x.read()), x.read());
}

// clebsch-cut: all 32,768 ways to choose the sides
{
  const x = one("clebsch-cut"), { EDGES, START, MATCHINGS, bad, same: beside, split, rule } = x.data, A = range(0, 16).map((i) => range(0, 16).map((j) => ([1, 2, 4, 8, 15].includes(i ^ j) ? 1 : 0)));
  same(EDGES.length, 40, "edges"); ok(EDGES.every(([a, b]) => A[a][b]) && A.every((r, i) => A.every((q, j) => !A[i][j] || !r.some((v, k) => v && q[k]))), "no triangle");
  same([...eig(A).values].map(Math.round).sort((a, b) => a - b).join(), [...Array(5).fill(-3), ...Array(10).fill(1), 5].join(), "eigenvalues 5, 1, -3");
  let best = 0;
  for (let m = 0; m < 32768; m++) { const z = range(0, 16).map((v) => ((m >> v) & 1 ? -1 : 1)); let n = 0, q = 0; for (let i = 0; i < 16; i++) { q += 3; for (let j = 0; j < 16; j++) if (A[i][j]) { q += z[i] * z[j]; if (i < j && z[i] === z[j]) n++; } } assert.ok(n === 8 + q / 4 && n >= 8); best += n === 8; }
  checks++; same(best, 5, "five ways to reach 8");
  for (let m = 0; m < 32768; m += 97) { const s = split(m); assert.ok(Math.abs(total(Object.values(s)) - 16) < 1e-9 && Math.abs(20 + (5 * s[5] + s[1] - 3 * s["-3"]) / 4 - bad(m).length) < 1e-9); } checks++;
  same([START.stuck, START.all, START.best].map((m) => bad(m).length).join(), "12,40,8", "where it can start"); ok(range(0, 16).every((v) => beside(START.stuck, v) <= 2), "no single flip helps");
  ok(MATCHINGS.length === 480 && MATCHINGS.every((r) => A[r[0]][r[3]] && A[r[1]][r[2]] && !A[r[0]][r[1]] && !A[r[0]][r[2]] && !A[r[1]][r[3]] && !A[r[2]][r[3]] && bad(rule(r)).length === 8), "the matching rule gives 8 every time");
  x.f.press("better"); x.page.run(1); ok(/^No single flip helps\. 12 edges/.test(x.read()), x.read()); x.f.press("match"); x.page.run(1); ok(/8 edges inside a side, the fewest possible\..* 1\/32 of/.test(x.read()), x.read());
}

// woodbury-schur: orders shuffled, corners from star-mesh, products from a determinant worked out another way
{
  const x = one("woodbury-schur"), { NETS, reduce, show } = x.data, rand = x.page.H.rng(3), shuffle = (l) => { l = l.slice(); for (let i = l.length - 1; i > 0; i--) { const j = Math.floor(rand() * (i + 1)); [l[i], l[j]] = [l[j], l[i]]; } return l; };
  const det = (M) => { let A = M.map((r) => r.slice()), last = 1n; for (let k = 0; k < A.length - 1; k++) { for (let i = k + 1; i < A.length; i++) for (let j = k + 1; j < A.length; j++) A[i][j] = (A[i][j] * A[k][k] - A[i][k] * A[k][j]) / last; last = A[k][k]; } return A.at(-1).at(-1); };   // whole numbers all the way
  [[0, 1, 1, "4"], [1, 5, 60, ""], [2, 17, 25, ""]].forEach(([k, n, times]) => {
    const { M, free } = NETS[`r${k}`], net = incentreSquare(k), g = mesh(net, 4), S = S53(k); same(free.length, n, `${n} points inside`);
    const L = range(0, net.n).map(() => Array(net.n).fill(0n)); net.bars.forEach(([a, b]) => { L[a][b]--; L[b][a]--; L[a][a]++; L[b][b]++; }); ok(M.every((r, i) => r.every((v, j) => v[1] === 1n && (i !== j || v[0] === L[i][j]))), "the same degrees");
    const D = det(L.slice(4).map((r) => r.slice(4)));
    for (let i = 0; i < times; i++) { const { A, pivots } = reduce(M, i ? shuffle(free) : free); assert.ok(pivots.every((p) => p[0] > 0n) && pivots.reduce(F.mul).join() === `${D},1`); [[0, 1, 3, 2], [0, 2, 1, 0], [1, 2, 3, 2], [1, 3, 1, 0]].forEach(([a, b, p, q]) => assert.strictEqual(F.sub(F.of(0), A[a][b]).join(), plus(S, p, q, 4).join())); checks++; }
    same(F.of(...g[0].get(1)).join(), plus(S, 3, 2, 4).join(), "star-mesh agrees"); x.f.change("net", `r${k}`); x.f.press("all"); x.page.run(1); ok(x.read().endsWith(`multiply to ${D}`), `${x.read()} against ${D}`); if (!k) same(D, 4n, "4 for the centre alone");
  });
  for (let i = 0; i < 40; i++) { const { pivots } = reduce(NETS.clebsch.M, shuffle(range(0, 16))); assert.ok(pivots.filter((p) => p[0] > 0n).length === 11 && pivots.filter((p) => p[0] === 0n).length === 5); } checks++;
  x.f.change("net", "clebsch"); x.f.press("all"); x.page.run(1); ok(/^11 positive pivots and 5 zeros/.test(x.read()), x.read()); same(show([-7n, 12n]), "−7/12", "a fraction");
}

// quotient-lp-bridge: every route, every choice of layers
{
  const x = one("quotient-lp-bridge"), { ARROWS, LAYERS, shrink } = x.data, routes = [], walk = (v, l) => { if (v === 10) routes.push(l); ARROWS.filter(([u]) => u === v).forEach((e) => walk(e[1], [...l, e])); }; walk(0, []);
  const cost = (l) => total(l.map((e) => e[2])), least = Math.min(...routes.map(cost)); same([routes.length, least, routes.filter((l) => cost(l) === least).length].join(), "17,11,1", "one cheapest route"); const seen = [];
  for (let m = 0; m < 8; m++) for (const how of ["glue", "out"]) {
    const on = { a: !!(m & 1), b: !!(m & 2), c: !!(m & 4) }, G = shrink(how, on), h = (v) => G.high[G.to[v]]; ok(G.arrows.every(([u, v, w]) => G.high[v] - G.high[u] <= w) && cost(G.route) === G.high[10], "no arrow climbs too far, and the route shows the height is reached");
    if (how === "out") same(G.high[10], least, "taking states out loses nothing");
    else {
      ok(ARROWS.every(([u, v, w]) => h(v) - h(u) <= w), "the heights lift to every old arrow"); seen.push(G.high[10]);
      const free = (u) => Object.entries(LAYERS).find(([k, l]) => on[k] && l.includes(u)), jump = (u) => (free(u) ? free(u)[1] : [u]), d = Array(11).fill(Infinity); d[0] = 0; for (let i = 0; i < 12; i++) ARROWS.forEach(([u, v, w]) => { const from = Math.min(...jump(u).map((s) => d[s])); d[v] = Math.min(d[v], from + w); }); same(G.high[10], d[10], "gluing is the same as free moves inside the layer");
    }
  }
  same(seen.join(), "11,11,8,7,10,10,7,6", "what gluing gives"); ok(/^Gluing layer 2 gives 8\. Every real route costs at least 8, and the cheapest costs 11/.test(x.read()), x.read()); x.f.change("how", "out"); x.page.run(1); ok(/layer 2 taken out the cheapest route still costs 11/.test(x.read()), x.read());
}

// llg-sphere-cap: every rounded orbit again in whole numbers, then the poles, the axis and the cap
{
  const x = one("llg-sphere-cap"), { turn, orbit, away, lost, cap, DELTA, STARTS, POLES } = x.data, ONE = 32768n, big = (l) => l.map(BigInt), P = [[[2, 2, 1], 3], [[-2, 3, 6], 7], [[4, -4, 7], 9]].map(([p, d]) => [big(p), BigInt(d)]);
  const crossB = (a, b) => [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]], floor = (a, b) => a / b - (a % b < 0n ? 1n : 0n), clip = (v) => (v > ONE - 1n ? ONE - 1n : v < -ONE ? -ONE : v);
  /** One step for s = S/D and n = p/e, as whole numbers over 2^15: cut off or to the nearest. */
  const exact = (S, D, [p, e], keep) => { const O = crossB(S, p).map((c, i) => c + p[i] * D), E = 4n * D * e, den = E * E + O.reduce((q, o) => q + o * o, 0n), u = crossB(O, S), v = crossB(O, u); return S.map((c, i) => { const num = (c * den + 2n * (E * u[i] + v[i])) * ONE, all = D * den; return keep === "cut" ? num / all : clip(floor(2n * num + all, 2n * all)); }); };
  const seen = {};
  for (const field of ["steady", "switch"]) for (const keep of ["cut", "near"]) {
    let S = big([48, -8, 21]), D = 53n, off = 0; const path = orbit("side", field, keep); for (let k = 1; k <= 4096; k++) { S = exact(S, D, P[field === "steady" ? 0 : k % 3], keep); D = ONE; off += path[k].some((v, i) => BigInt(v * 32768) !== S[i]); seen[[field, keep, k]] = Number(ONE * ONE - S.reduce((q, v) => q + v * v, 0n)) / 2 ** 30; }
    same(off, 0, `${field}, ${keep}: the figure has every one of the 4096 states`); ok(Math.abs(lost(path[4096]) - seen[[field, keep, 4096]]) < 1e-12, "and the length");
  }
  same([64, 512, 4096].map((k) => seen[["switch", "cut", k]].toExponential(2)).join(), "2.71e-3,2.27e-2,1.73e-1", "cut off, the field changing"); ok(range(1, 4097).every((k) => Math.abs(seen[["switch", "near", k]]) < 1.1e-4), "to nearest, no drift to be seen"); same([64, 4096].map((k) => seen[["steady", "cut", k]].toExponential(2)).join(), "1.04e-3,1.04e-3", "in a steady field cutting off stalls");
  const n = POLES[0], z = total(STARTS.side.map((v, i) => v * n[i])), q = cap(z), r = away(STARTS.side), tube = DELTA / (1 - q); ok(q < 0.6745 && q > 0.6744 && Math.abs(tube - 3.2476e-4) < 1e-8, `the bound: q = ${q}, ${tube}`);
  const rho = (y) => 1 - (0.5 * (1 + y) * (1 - y / 4)) / (1 + 1 / 16 + (1 - y * y) / 16); let s = STARTS.side; for (let k = 0; k < 12; k++) { const y = total(s.map((v, i) => v * n[i])), to = turn(s, n); ok(Math.abs(away(to) ** 2 - rho(y) * away(s) ** 2) < 1e-14 && rho(y) <= q * q + 1e-15 && Math.abs(lost(to)) < 1e-14, "the exact factor, the cap and the length"); s = to; }
  ok(rho(-1) === 1 && Math.abs(rho(1) - 5 / 17) < 1e-15, "no pull at the far pole, 5/17 at the near one"); ok(orbit("side", "steady", "renew").every((v, k) => away(v) <= q ** k * r + tube && Math.abs(lost(v)) < 1e-15), "inside the tube at every step"); ok(away(orbit("side", "steady", "renew")[4096]) < 2.3e-5, "and well inside it");
  const far = (keep) => orbit("far", "steady", keep); ok(far("none").every((v) => away(v) === 2), "without rounding the far pole holds"); ok(away(far("cut")[20]) > 1.99 && away(far("cut")[40]) < 0.01 && Math.abs(away(far("cut")[4096]) - 1.34e-3) < 1e-5, "cutting off drives it away"); for (const keep of ["near", "renew"]) ok(far(keep).every((v) => away(v) > 1.9999), `${keep}: these errors hold it there`);
  const e = 1e-6, perp = [1 / Math.SQRT2, -1 / Math.SQRT2, 0], b = STARTS.far.map((v, i) => v * Math.sqrt(1 - e * e) + e * perp[i]), gone = turn(b, n).map((v, i) => v + n[i]); ok(Math.abs(Math.hypot(...gone) / e - Math.sqrt(37 / 17)) < 1e-5, "near the far pole gaps grow by the root of 37/17");
  for (const keep of ["none", "cut", "near"]) ok(Math.abs(lost(orbit("short", "steady", keep)[4096]) - 7 / 16) < 1e-3, `${keep}: a wrong length stays wrong`); ok(Math.abs(lost(orbit("short", "steady", "renew")[1])) < 1e-15, "resetting the length mends it at once");
  x.f.seek(0); ok(/^Step 4096, cut off: 17\.3% of the squared length is gone/.test(x.read()), x.read()); x.f.change("field", "steady"); x.f.change("keep", "renew"); x.f.seek(0); ok(/^Step 4096, length reset: 2\.\d+·10⁻⁵ from n, and the floor of the bound is 3\.25·10⁻⁴/.test(x.read()), x.read()); x.f.change("start", "far"); x.f.change("keep", "none"); x.f.seek(0); ok(/fixed point too/.test(x.read()), x.read());
}

// banach-escape-gate: errors of every kind stay between the two curves, and the gate is where the text says
{
  const x = one("banach-escape-gate"), { gate, most, least, run, STEPS } = x.data, rand = x.page.H.rng(5);
  for (let i = 50; i <= 150; i += 5) for (const D of [1, 6, 10]) for (const G of [0, 4, 18]) {
    const q = i / 100, d = D / 100, g0 = G / 20, e = gate(q, d), sum = total(range(0, STEPS).map((k) => q ** k)); ok(Math.abs(most(q, d, g0, STEPS) - (q ** STEPS * g0 + d * sum)) < 1e-6 * (1 + q ** STEPS), "the upper curve in closed form");
    for (let rep = 0; rep < 20; rep++) { let u = 0, v = g0; for (let k = 1; k <= STEPS; k++) { u = q * u + d * (rep ? 2 * rand() - 1 : -1); v = q * v; const gap = Math.abs(v - u); assert.ok(gap <= most(q, d, g0, k) * (1 + 1e-12) + 1e-9 && gap >= least(q, d, g0, k) - 1e-9 * (1 + gap)); } } checks++;
    if (q < 1) ok(most(q, d, e, STEPS) <= e + 1e-12 && most(q, d, 0, 4000) > e - 1e-9 && most(q, d, 0, 4000) <= e + 1e-12, "a trap, and the constant is reached in the limit"); if (q > 1 && g0 > e + 1e-9) ok(Math.abs(least(q, d, g0, STEPS) - (q ** STEPS * (g0 - e) + e)) < 1e-6 * q ** STEPS && least(q, d, g0, STEPS) > g0, "past the gate there is no way back"); if (q > 1 && g0 < e - 1e-9) same(least(q, d, g0, 400), 0, "before it the errors can still close the gap");
  }
  same(run(1, 0.06, 0, "apart", rand).at(-1).toFixed(9), "2.400000000", "at q = 1 equal errors add up"); ok(/^q = 0\.80: every gap is drawn towards 0\.300/.test(x.read()), x.read()); x.f.change("q", 120); x.page.run(2); ok(/past the gate at 0\.300\. After 40 steps it is at least over|past the gate at 0\.300\. After 40 steps it is at least \d/.test(x.read()), x.read()); x.f.change("g", 5); x.page.run(1); ok(/isn't past the gate/.test(x.read()), x.read());
}

// causal-expsum-kernel: the errors with 256 binary places, and the running terms against the full sum
{
  const x = one("causal-expsum-kernel"), { RAW, FITS, worst, target, lag } = x.data, W = 256n, root = (v) => { let a = 1n << BigInt((v.toString(2).length + 1) >> 1); for (;;) { const b = (a + v / a) >> 1n; if (b >= a) return a; a = b; } }, said = {};
  for (const [k, raw] of Object.entries(RAW)) {
    const beta = k.replace(/\d+/, ""), [c, l] = raw.map((r) => r.split(" ").map(BigInt)); let v = c.map((q) => q << (W - 64n)), most = 0; ok(c.length === +k.match(/\d+/)[0] && c.every((q) => q > 0n) && l.every((q) => q > 0n && q < 1n << 64n), `${k}: positive weights, factors under 1`);
    for (let j = 1n; j <= 4096n; j++) { const aim = beta === "one" ? (1n << W) / j : root((1n << (2n * W)) / j), e = v.reduce((a, b) => a + b, 0n) - aim; most = Math.max(most, Number(((e < 0n ? -e : e) << 64n) / aim) / 2 ** 64); v = v.map((q, i) => (q * l[i]) >> 64n); }
    said[k] = most.toPrecision(3); ok(Math.abs(worst(beta, FITS[k])[0] - most) < 1e-9, `${k}: ${most}`);
  }
  same(Object.values(said).join(), "0.115,0.00219,0.0000265,0.0442,0.000585,0.00000574", "the largest relative errors"); same([lag(0), lag(140), lag(240)].join(), "1,128,4096", "lags");
  const terms = FITS.one8, rand = x.page.H.rng(9), u = range(0, 300).map(() => 2 * rand() - 1), S = terms.map(() => 0); for (let t = 0; t <= 300; t++) { const now = total(terms.map((q, i) => q.c * S[i])); let full = 0; for (let j = 1; j <= t; j++) full += x.data.sum(terms, j) * u[t - j]; assert.ok(Math.abs(now - full) < 1e-12); terms.forEach((q, i) => { S[i] = q.l * S[i] + (u[t] || 0); }); } checks++;
  ok(/^Lag 128: the target is 0\.007813 and 8 terms add up .* never above 0\.219%/.test(x.read()), x.read()); x.f.hero.key("ArrowDown"); x.f.hero.key("Enter"); x.page.run(1); ok(/7 terms add up .* 1 off: the worst error/.test(x.read()), x.read()); x.f.press("all"); x.page.run(1); ok(/8 terms/.test(x.read()), x.read());
}

// d4-isotypic-blocks: the group from its own maps, the count of free numbers, and both rules from their blocks
{
  const x = one("d4-isotypic-blocks"), { LABEL, BASIS, OPS, BLOCKS, rebuild, times, LETTER } = x.data, maps = range(0, 4).reduce((l) => [...l, ((g) => (k) => { const p = g(k); return 8 * (p & 7) + 7 - (p >> 3); })(l.at(-1))], [(k) => k]).slice(0, 4), G = [...maps, ...maps.map((g) => (k) => { const p = g(k); return 8 * (p >> 3) + 7 - (p & 7); })].map((g) => range(0, 64).map(g));
  same(new Set(G.map(String)).size, 8, "eight symmetries"); same(G.map((g) => g.filter((v, k) => v === k).length).sort((a, b) => a - b).join(), "0,0,0,0,0,8,8,64", "fixed cells"); const orbits = new Set(range(0, 64).map((k) => Math.min(...G.map((g) => g[k])))); same(orbits.size, 10, "orbits");
  ok(range(0, 64).every((k) => range(0, 64).every((j) => (LABEL[k] === LABEL[j]) === G.some((g) => g[k] === j))), "the numbers on the board"); same(new Set(range(0, 4096).map((v) => Math.min(...G.map((g) => 64 * g[v >> 6] + g[v & 63])))).size, 528, "free numbers in a rule that respects the board");
  const all = Object.values(BASIS).flat(), inner = (u, v) => total(u.map((q, i) => q * v[i])); ok(all.length === 64 && all.every((u, i) => all.every((v, j) => Math.abs(inner(u, v) - (i === j)) < 1e-12)), "64 patterns at right angles"); same(Object.values(BASIS).map((b) => b.length).join(), "10,6,6,10,16,16", "blocks"); same(total(Object.values(BLOCKS.near).map((b) => b.length ** 2)), 528, "and their entries");
  const char = { A1: [1, 1, 1], A2: [1, -1, -1], B1: [-1, 1, -1], B2: [-1, -1, 1] }, move = (g, v) => range(0, 64).map((k) => v[g[k]]), pickG = [G[1], G[4], G.find((g) => g[1] === 8 && g[8] === 1)]; for (const [k, chi] of Object.entries(char)) ok(BASIS[k].every((v) => pickG.every((g, i) => move(g, v).every((q, j) => Math.abs(q - chi[i] * v[j]) < 1e-12))), `${k}: signs under turn, mirror and diagonal`);
  for (const rule of ["near", "blind"]) {
    const M = OPS[rule], B = BLOCKS[rule]; ok(G.every((g) => M.every((r, i) => r.every((q, j) => Math.abs(q - M[g[i]][g[j]]) < 1e-12))), `${rule}: respects the board`); for (let k = 0; k < 64; k++) { const f = range(0, 64).map((j) => +(j === k)), want = times(M, f); assert.ok(rebuild(B, f).every((q, i) => Math.abs(q - want[i]) < 1e-12)); } checks++;
    const across = Object.entries(BASIS).every(([a, U]) => Object.entries(BASIS).every(([b, V]) => a === b || U.every((u) => V.every((v) => Math.abs(inner(u, times(M, v))) < 1e-12)))); ok(across, `${rule}: nothing between blocks`);
  }
  ok(BLOCKS.blind.A1.flat().every((q) => Math.abs(q) < 1e-12) && OPS.blind.flat().some((q) => Math.abs(q) > 0.1), "the blind spot: a rule that isn't zero with a 10 × 10 block that is"); same(F.of(64 ** 3, 2 * 1000 + 2 * 216 + 2 * 4096).join("/") + " " + F.of(64 ** 3, 2 * 1000 + 2 * 216 + 4096).join("/"), "2048/83 2048/51", "cubes");
  const f = range(0, 64).map((k) => +LETTER.includes(k)), want = times(OPS.near, f), mean = range(0, 64).map((k) => total(G.map((g) => want[g[k]])) / 8), miss = total(want.map((q, i) => (q - mean[i]) ** 2)) / total(want.map((q) => q * q)); ok(x.read().includes(`misses ${Math.round(100 * miss)}%`), `${x.read()} against ${miss}`);
  x.f.change("keep", "all"); x.page.run(1); ok(/^528 numbers rebuild all 4,096/.test(x.read()), x.read()); x.f.change("rule", "blind"); x.f.change("keep", "ten"); x.page.run(1); ok(/isn't zero, but its 10 × 10 block is/.test(x.read()), x.read()); x.f.press("wipe"); x.f.change("rule", "near"); x.f.change("brush", "orbit"); x.f.hero.key("ArrowRight"); x.f.hero.key("Enter"); x.page.run(1); ok(/Every orbit is all painted or all empty/.test(x.read()), x.read());
}

// escapement-resonance: the rule run step by step, the ratios in exact fractions, and the crest of points on spheres
{
  const x = one("escapement-resonance"), { steady, state, lift, crest } = x.data;
  for (const h of [2, 5, 6, 16]) for (const g of [0.01, 0.03, 0.2]) for (const a of [0, Math.PI / h]) for (const P of [1, 3, h, 2 * h, 37]) {
    let z = [0, 0]; const e = Math.exp(-g), [p, q] = [e * Math.cos(a), e * Math.sin(a)]; let big = 0; for (let t = 0; t <= 5000; t++) { z = [p * z[0] - q * z[1] + (t % P ? 0 : 1), q * z[0] + p * z[1]]; if (t < 200) { const s = state(g, a, P, t), l = lift(s, g, P); assert.ok(Math.hypot(s[0] - z[0], s[1] - z[1]) < 1e-9 && Math.abs(Math.hypot(...l) - 1) < 1e-9 && crest(l) <= Math.sqrt(3) + 1e-12 && crest(l) >= 1 - 1e-12); } if (t > 5000 - P) big = Math.max(big, Math.hypot(...z)); }
    ok(Math.abs(big - steady(g, a, P)) < 1e-9, `the settled size: h ${h}, γ ${g}, every ${P}`);
  }
  for (const [p, q] of [[1n, 2n], [4n, 5n], [99n, 100n]]) for (const h of [1, 3, 8]) { const r = F.of(p ** BigInt(h), q ** BigInt(h)), I = F.of(1), up = F.add(I, r), dn = F.sub(I, r), sq = F.sub(I, F.mul(r, r)), flat = F.div(F.div(I, sq), F.div(I, dn)), turned = F.div(F.div(I, sq), F.div(I, up)); same([flat, turned, F.div(turned, flat)].join(" "), [F.div(I, up), F.div(I, dn), F.div(up, dn)].join(" "), "the three ratios"); }
  for (const g of [0.01, 0.05, 0.2]) for (const h of [2, 6, 16]) { ok(range(1, 40).every((P) => steady(g, 0, P + 1) < steady(g, 0, P)), "fading alone only ever falls"); ok(range(2 * h + 1, 400).every((P) => steady(g, Math.PI / h, P) < steady(g, Math.PI / h, 2 * h)), "the full turn beats every longer wait"); const r = Math.exp(-g * h); ok(Math.abs((1 + r) / (1 - r) - 1 / Math.tanh((g * h) / 2)) < 1e-9, "coth"); }
  ok(steady(0.03, Math.PI / 6, 12) > steady(0.03, Math.PI / 6, 1) && steady(0.05, Math.PI / 12, 24) < steady(0.05, Math.PI / 12, 1), "but not every shorter one");
  ok(3n * 10n ** 8n < 4651n * 64516n && 3n * 10n ** 7n > 465n * 64516n, "3/64516 lies between 4.65 and 4.651 of 10⁻⁵"); same([...new Set(pick(4, 1).flatMap(([a]) => pick(4, 1).flatMap(([b]) => pick(4, 1).map(([c]) => ((2 * a + 1) ** 2 + (2 * b + 1) ** 2 + (2 * c + 1) ** 2) % 8))))].join() + (254 ** 2 % 8), "34", "three odd squares are never 254²");
  const rand = x.page.H.rng(12); for (const m of [1, 2, 7, 50]) { let most = 0, err = 0; for (let rep = 0; rep < 400; rep++) { const v = range(0, m).flatMap(() => { const z = 2 * rand() - 1, a = 7 * rand(), r = Math.sqrt(1 - z * z); return [r * Math.cos(a), r * Math.sin(a), z]; }); most = Math.max(most, crest(v)); err = Math.max(err, total(v.map((q) => (q - Math.round(127 * q) / 127) ** 2)) / m); } ok(most <= Math.sqrt(3) + 1e-12 && err < 3 / 64516, `${m} spheres: crest ${most}, error ${err}`); same(crest([1, ...Array(3 * m - 1).fill(0)]).toFixed(9), Math.sqrt(3 * m).toFixed(9), "one large sphere allows more"); }
  ok(/^Going from a push every 6 steps to one every 12 multiplies the size by 6\.07 when it turns\. .* = 11\.14/.test(x.read()), x.read()); x.f.change("kind", "flat"); x.page.run(0.1); ok(/by 0\.54 when it only fades/.test(x.read()), x.read()); x.f.press("twice"); x.page.run(0.1); same(x.f.ui.v.P, 6, "a push every half turn");
}

// cauchy-binet-pushforward: every term as a squared area, the sums from S, and the same sums in up to four dimensions
{
  const x = one("cauchy-binet-pushforward"), { POINTS, WEIGHTS, subsets, term, scatter, coeffs, det } = x.data, rand = x.page.H.rng(8), int = (lo, hi) => lo + Math.floor(rand() * (hi - lo + 1)), times = (l) => l.reduce((a, b) => a * b, 1);
  for (let rep = 0; rep < 60; rep++) {
    const n = int(2, 12), P = rep ? range(0, n).map(() => [int(-4, 4), int(-4, 4)]) : POINTS, w = rep ? P.map(() => int(-3, 5)) : WEIGHTS, S = scatter(P, w), e = coeffs(S), area = (i, j) => w[i] * w[j] * (P[i][0] * P[j][1] - P[i][1] * P[j][0]) ** 2;
    ok(pick(P.length, 2).every(([i, j]) => term(P, w, [i, j]) === area(i, j)), "a pair is its weights times its squared area"); same(total(pick(P.length, 2).map(([i, j]) => area(i, j))), S[0] * S[2] - S[1] ** 2, "pairs against the determinant of S"); same(total(P.map((p, i) => w[i] * (p[0] ** 2 + p[1] ** 2))), e[1], "singles against the trace");
    same(total(P.flatMap((_, i) => P.map((_, j) => term(P, w, [i, j])))), 2 * e[2], "ordered pairs count twice"); ok(pick(P.length, 3).every((I) => Math.abs(term(P, w, I)) === 0), "triples in a plane are all zero"); for (const p of [1, 2, 3]) same(subsets(P.length, p).join("|"), pick(P.length, p).join("|"), "every group once");
  }
  for (let rep = 0; rep < 40; rep++) {   // d dimensions: the sums over groups against the principal minors of S, and the ordered lists against p! of them
    const d = int(1, 4), n = int(1, 6), P = range(0, n).map(() => range(0, d).map(() => int(-2, 2))), w = P.map(() => int(-3, 4)), S = range(0, d).map((a) => range(0, d).map((b) => total(P.map((p, i) => w[i] * p[a] * p[b])))), gram = (I) => times(I.map((i) => w[i])) * det(I.map((i) => I.map((j) => total(P[i].map((v, k) => v * P[j][k])))));
    for (let p = 1; p <= Math.min(n, d + 1); p++) { const sum = total(pick(n, p).map(gram)), minors = total(pick(d, p).map((J) => det(J.map((a) => J.map((b) => S[a][b]))))); ok(sum === minors || sum === 0 && minors === 0, `d ${d}, n ${n}, p ${p}: ${sum}, ${minors}`); if (p <= 3) { let all = 0; const go = (l) => (l.length === p ? (all += gram(l)) : range(0, n).forEach((i) => go([...l, i]))); go([]); ok(all === [0, 1, 2, 6][p] * sum || !all && !sum, "ordered lists carry p!"); } }
  }
  const choose = (n, p) => range(0, p).reduce((c, i) => (c * (n - i)) / (i + 1), 1); same(range(1, 7).map((d) => range(2, 99).find((n) => choose(n, 2) > n * d * d)).join(), "4,10,20,34,52,74", "from where pairs outnumber products"); same([choose(9, 2), 9 * 4, choose(1000, 2), choose(1000, 3), 1000 * 9].join(), "36,36,499500,166167000,9000", "the counts in the post");
  ok(/^15 pairs add up to 2155\. From S alone: 52·47 − 17² = 2155\. Forming S takes 24 products/.test(x.read()), x.read()); x.f.change("p", "1"); ok(/^6 points add up to 99\. From S alone: 52 \+ 47 = 99/.test(x.read()), x.read()); x.f.change("p", "3"); ok(/^20 triples, and every term is 0/.test(x.read()), x.read());
  x.f.change("p", "2"); x.f.change("w", -3); const S = scatter(POINTS.slice(0, 6), [-3, ...WEIGHTS.slice(1, 6)]); ok(x.read().includes(`= ${String(S[0] * S[2] - S[1] ** 2).replace("-", "−")}.`), "a negative weight"); x.f.hero.key("ArrowRight"); x.page.run(0.1); x.f.ui.repaint(); const T = scatter([[4, 1], ...POINTS.slice(1, 6)], [-3, ...WEIGHTS.slice(1, 6)]); ok(x.read().includes(`= ${String(T[0] * T[2] - T[1] ** 2).replace("-", "−")}.`), "a point moved by the keys");
}

// faddeev-leverrier-resolvent: the chain against principal minors, the polynomial against cofactors, and what u adds
{
  const x = one("faddeev-leverrier-resolvent"), { CASES, load, chain, at, direct, Q, say, END } = x.data, str = (a) => `${a[0]}/${a[1]}`, lap = (M) => (M.length ? M[0].reduce((s, v, j) => (v === 0n ? s : s + (j % 2 ? -v : v) * lap(M.slice(1).map((r) => r.filter((_, k) => k !== j)))), 0n) : 1n), roots = {};
  for (const [name, [P, w, u]] of Object.entries(CASES)) {
    const d = +name, D = load(d), S = range(0, d).map((a) => range(0, d).map((b) => BigInt(total(P.map((p, i) => w[i] * p[a] * p[b]))))), minor = (I) => lap(I.map((a) => I.map((b) => S[a][b]))), G = (I) => lap(I.map((a) => I.map((b) => BigInt(total(a.map((v, k) => v * b[k])))))); ok(P.length === d + 1 && w.length === d + 1, `d = ${d}: d + 1 points`);
    for (let m = 0; m <= d; m++) { same(str(D.e[m]), `${pick(d, m).reduce((s, I) => s + minor(I), 0n)}/1`, `d ${d}: e_${m} is the sum of the ${m} by ${m} minors`); if (m < d) same(str(D.c[m]), `${pick(d + 1, m).reduce((s, I) => s + BigInt(I.reduce((q, i) => q * w[i], 1)) * G([u, ...I.map((i) => P[i])]), 0n)}/1`, "uᵀBu as a sum over groups with u added"); }
    ok(D.B[d].flat().every((v) => v[0] === 0n) && D.B[d - 1].flat().some((v) => v[0] !== 0n), "the chain ends in zero, and not before"); roots[d] = [];
    for (const r of D.rows) {   // 12(I + λS) in whole numbers: Laplace for the determinant, and one more row and column for uᵀ adj u
      const k = r.x[0] * (12n / r.x[1]), A = S.map((row, i) => row.map((v, j) => (i === j ? 12n : 0n) + k * v)), U = u.map(BigInt), full = 12n ** BigInt(d), t = Q(lap(A), full), q = Q(-lap([...A.map((row, i) => [...row, U[i]]), [...U, 0n]]), full / 12n); same(str(at(D.e, r.x)), str(t), "the determinant"); same(str(r.det), str(t), "by elimination too"); same(str(at(D.c, r.x)), str(q), "the polynomial, also where there is no inverse");
      ok((r.inside === null) === (t[0] === 0n) && (r.inside === null || str(Q(r.det[0] * r.inside[0], r.det[1] * r.inside[1])) === str(q)), "determinant times quadratic form"); if (r.inside === null) roots[d].push(say(r.x)); const more = Q(t[0] * q[1] * r.x[1] + r.x[0] * q[0] * t[1], t[1] * q[1] * r.x[1]); same(str(r.joined), str(more), "adding u");
    }
  }
  same(JSON.stringify(roots), JSON.stringify({ 2: ["−1/3", "1"], 3: ["−1", "−1/2", "1"], 4: ["−1", "−1/2", "−1/4", "1"], 5: ["−1/2", "1/2", "1"] }), "where there is no inverse"); same([load(3).e, load(3).c].map((l) => l.map(say).join(" ")).join(" | "), "1 2 −1 −2 | 1 1 −1", "the polynomials in the post");
  const rand = x.page.H.rng(4), int = () => BigInt(Math.floor(rand() * 7) - 3), adjform = (A, u, v) => -lap([...A.map((r, i) => [...r, u[i]]), [...v, 0n]]);   // vᵀ adj(A) u, for any A
  for (let rep = 0; rep < 60; rep++) { const d = 1 + (rep % 4), A = range(0, d).map(() => range(0, d).map(int)), u = A.map(int), v = A.map(int); if (rep % 3 === 0) A[d - 1] = A[0].map((q) => (d > 1 ? 2n * q : 0n)); if (rep % 3 === 0) same(lap(A), 0n, "a matrix without an inverse"); same(lap(A.map((r, i) => r.map((q, j) => q + u[i] * v[j]))), lap(A) + adjform(A, u, v), "det(A + uvᵀ)"); }
  ok(direct([[Q(0), Q(1)], [Q(1), Q(0)]], [Q(1), Q(0)], Q(1)).inside === null && chain([[Q(5)]]).e.map(say).join() === "1,5" && END === 18, "small cases"); same(x.read(), "λ = 1/2: by inverting, 3/2 × 5/6 = 5/4. From the chain, 5/4", "the start"); x.f.change("k", 12); same(x.read(), "λ = 1: I + λS has no inverse. The chain still gives 1", "at 1"); x.f.change("join", true); ok(/^λ = 1: the determinant goes from 0 to 1, a change of λ × 1\. There is no inverse here/.test(x.read()), x.read());
}

// chirality-reflection-blindness: exact turns and mirrors, other arrows and numbers, and which clouds are handed at all
{
  const x = one("chirality-reflection-blindness"), { CLOUDS, one: signed, two: blind, move, moment, det } = x.data, dotp = (a, b) => total(a.map((v, i) => v * b[i])), rand = x.page.H.rng(21), close = (a, b) => Math.abs(a - b) <= 1e-9 * (1 + Math.abs(a) + Math.abs(b)), cross = (a, b) => [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]];
  const orth = (d) => { const M = []; while (M.length < d) { let v = range(0, d).map(() => 2 * rand() - 1); for (const r of M) { const q = dotp(v, r); v = v.map((a, i) => a - q * r[i]); } const l = Math.hypot(...v); if (l > 0.1) M.push(v.map((a) => a / l)); } return M; }, by = (X, M) => X.map((p) => M.map((r) => dotp(r, p)));
  const perms = (l) => (l.length < 2 ? [l] : l.flatMap((v, i) => perms([...l.slice(0, i), ...l.slice(i + 1)]).map((r) => [v, ...r])));
  /** The signs of the maps that keep the origin and carry X onto Y point by point, in any order: 1 for a turn. */
  const carry = (X, Y) => { const d = X[0].length, G = (Z) => Z.map((a) => Z.map((b) => dotp(a, b))), g = G(X).join(), I = pick(X.length, d).find((J) => det(J.map((i) => X[i]))); return perms(range(0, X.length)).map((p) => p.map((i) => Y[i])).filter((Z) => G(Z).join() === g).map((Z) => (I ? Math.sign(det(I.map((i) => Z[i])) * det(I.map((i) => X[i]))) : 0)); };
  for (const [d, set] of Object.entries(CLOUDS)) for (const [kind, X] of Object.entries(set)) {
    const Y = X.map(([a, ...r]) => [-a, ...r]), [s, b] = [signed(X), blind(X)]; ok(range(0, +d).every((k) => total(X.map((p) => p[k])) === 0), "the origin is the centre of the cloud"); ok(signed(Y) === -s || (s === 0 && signed(Y) === 0), `${d}, ${kind}: the sign flips exactly`); same(blind(Y), b, "and here it doesn't"); same([s !== 0, b !== 0].join(), { hand: "true,true", flat: "false,false", alike: "false,true" }[kind], `${d}, ${kind}: which are zero`);
    if (kind !== "flat") ok(carry(X, X).includes(1) && !carry(X, Y).includes(1) && carry(X, Y).includes(-1), `${d}, ${kind}: no turn gives the mirror image`); else same(det(moment(X, X)), 0, "flat through the origin");
    for (let rep = 0; rep < 12; rep++) {   // any reflection or turn, and other features: a crooked arrow, numbers from all distances, a cross product
      const M = orth(+d), sgn = Math.round(det(M)), Z = by(X, M), far = (A) => A.map((p) => A.map((q) => total(p.map((v, i) => (v - q[i]) ** 2)))), pull = (A) => { const D = far(A); return A.map((p, i) => p.map((v, k) => v + 0.1 * dotp(p, p) * total(A.map((q, j) => D[i][j] * q[k])))); }, plain = (A) => { const D = far(A); return A.map((p, i) => p.map((_, k) => total(D[i].map((q) => q ** (k + 1))) + (k ? dotp(p, p) : 0))); };
      ok(Math.abs(Math.abs(sgn) - 1) < 1e-9 && Math.abs(signed(Z) - sgn * s) < 1e-6 * (1 + Math.abs(s)) && Math.abs(blind(Z) - b) < 1e-6 * (1 + b), "the figure's own two"); const v = (A) => det(moment(A, pull(A))), n = (A) => det(moment(plain(A), A)); ok(Math.abs(v(Z) - v(X)) < 1e-6 * (1 + Math.abs(v(X))) && Math.abs(n(Z) - sgn * n(X)) < 1e-5 * (1 + Math.abs(n(X))), "and others of the same kinds");
      if (d === "3") { const C = (A) => { const q = pull(A); return moment(A, A.map((p, i) => cross(q[(i + 1) % 4], p).map((t, k) => t + cross(p, A[(i + 2) % 4])[k]))); }, c = (A) => det(C(A)), scale = Math.hypot(...C(X).flat()) ** 3; ok(Math.abs(c(Z) - sgn * c(X)) < 1e-10 * (1 + scale), "a cross product carries the sign as well"); if (kind === "hand" && !rep) ok(Math.abs(c(X)) > 1, "and isn't zero"); }
    }
    ok(close(signed(move(X, -1, 1.1)), -s) && close(blind(move(X, -1, 1.1)), b) && Math.abs(signed(move(X, 0, 0))) < 1e-9 && Math.abs(blind(move(X, 0, 0))) < 1e-9, "squashed flat on the way, both are zero");
  }
  const X = CLOUDS[3].hand, W = x.data.numbers(X), GW = X.map((p) => X.map((q) => dotp(p, q))), WG = moment(W, X.map((_, i) => W[0].map((_, k) => total(X.map((_, j) => GW[i][j] * W[j][k]))))); same(det(WG), 24 ** 2, "the dot products know the square"); same([signed(X), blind(X)].join(), "24,1368", "the numbers in the post");
  same(x.read(), "As it stands: numbers × arrows gives 24, arrows × arrows gives 1,368", "the start"); x.f.change("mirror", true); x.page.run(4); same(x.read(), "In the mirror: numbers × arrows goes from 24 to −24. Arrows × arrows stays 1,368", "mirrored"); const rest = (y) => ok(y.text().includes("−24") && y.text().includes("1,368"), "and on the picture, once it has come to rest"), calm = one("chirality-reflection-blindness", {}, { reduced: true }); rest(x); calm.f.change("mirror", true); calm.page.run(0.1); rest(calm); x.f.change("turn", -180); x.page.run(4); rest(x); x.f.change("turn", 0); x.page.run(4); x.f.change("cloud", "alike"); ok(/A zero proves nothing/.test(x.read()), x.read()); x.f.change("cloud", "flat"); ok(/both are 0/.test(x.read()), x.read());
}

// householder-wy-block: the product and both triangles again in floating point, and the exact size of the failure
{
  const x = one("householder-wy-block"), { work, phase, VECTORS, START, val } = x.data, C = (a, b) => [a, b], mul = (p, q) => C(p[0] * q[0] - p[1] * q[1], p[0] * q[1] + p[1] * q[0]), plus = (p, q) => C(p[0] + q[0], p[1] + q[1]), bar = (p) => C(p[0], -p[1]), sum = (l) => l.reduce(plus, C(0, 0)), prod = (A, B) => A.map((r) => B[0].map((_, j) => sum(r.map((v, k) => mul(v, B[k][j]))))), star = (A) => A[0].map((_, j) => A.map((r) => bar(r[j]))), I = (n) => range(0, n).map((i) => range(0, n).map((j) => C(+(i === j), 0))), far = (A, B) => Math.max(...A.flatMap((r, i) => r.map((v, j) => Math.hypot(v[0] - B[i][j][0], v[1] - B[i][j][1]))));
  const seen = new Set(); for (let s = -16; s <= 16; s++) { const [a, b, d] = phase(s); ok(a * a + b * b === d * d, "a phase lies on the circle, exactly"); seen.add(`${a}/${d},${b}/${d}`); } same(seen.size, 32, "32 different phases"); same([0, 8, 16, -8].map((s) => phase(s).join()).join(" "), "1,0,1 0,1,1 -1,0,1 0,-1,1", "the four quarters");
  for (const r of [1, 2, 3, 4, 5]) for (const right of [true, false]) for (const zero of [false, true]) for (const half of [false, true]) for (const steps of [START, [3, -7, 11, 16, 1], [0, 5, 8, -2, 9]]) {
    const w = work({ r, steps, right, zero, half }), us = w.us.map((u) => u.map(val)), taus = us.map((u, k) => { const n = total(u.map((v) => v[0] ** 2 + v[1] ** 2)), z = val(phase(steps[k])), f = (half ? 0.5 : 1) / (n || 1); return C((1 - z[0]) * f, -z[1] * f); }), H = us.map((u, k) => I(3).map((row, i) => row.map((v, j) => { const q = mul(mul(taus[k], u[i]), bar(u[j])); return C(v[0] - q[0], v[1] - q[1]); })));
    const Qm = (right ? H : H.slice().reverse()).reduce(prod), T = w.T.map((row) => row.map(val)), U = range(0, 3).map((i) => us.map((u) => u[i])), UTU = prod(prod(U, T), star(U)); ok(far(Qm, I(3).map((row, i) => row.map((v, j) => C(v[0] - UTU[i][j][0], -UTU[i][j][1])))) < 1e-12, "I − UTU* is the product, in either order"); ok(T.every((row, i) => row.every((v, j) => (right ? j < i : j > i) ? v[0] === 0 && v[1] === 0 : i !== j || Math.hypot(v[0] - taus[i][0], v[1] - taus[i][1]) < 1e-14)), "the zeros are on the right side, and τ on the diagonal");
    const GT = prod(prod(star(T), prod(star(U), U)), T), left = T.map((row, i) => row.map((v, j) => plus(v, bar(T[j][i])))), offQ = far(prod(star(Qm), Qm), I(3)), offT = far(left, GT); ok(w.errors[0] === 0 && Math.abs(w.errors[1] - offQ) < 1e-12 && Math.abs(w.errors[2] - offT) < 1e-12, "the three errors");
    if (!half) { same(w.errors[1], 0, "unitary, exactly"); const want = zero ? 2 * taus[0][0] : 0; ok(zero ? Math.abs(w.errors[2] - want) < 1e-12 : w.errors[2] === 0, "the rule for T is off by twice the real part of τ₁, or not at all"); } else if (!zero && steps === START) ok(w.errors[1] > 0.1 && w.errors[2] > 0.1, "halved, neither holds");
    if (right && !half) { const rev = work({ r, steps, right: false, zero, half }).T.map((row) => row.map(val)), t = taus.map(bar), own = range(0, r).map(() => range(0, r).map(() => C(0, 0)));   // the forward rule again, for conjugate τ, one column at a time
      for (let k = 0; k < r; k++) { own[k][k] = t[k]; const ip = range(0, k).map((i) => sum(us[i].map((v, m) => mul(bar(v), us[k][m])))); for (let i = 0; i < k; i++) { const q = mul(t[k], sum(ip.map((v, j) => mul(own[i][j], v)))); own[i][k] = C(-q[0], -q[1]); } } ok(far(rev, star(own)) < 1e-12, "the reversed block is the star of the block for conjugate τ"); }
  }
  ok(VECTORS.length === 5 && VECTORS.every((u) => u.length === 3), "five arrows in three dimensions"); ok(/^4 reflections in one block\. Q is unitary, and the rule for T holds$/.test(x.read()), x.read()); x.f.change("zero", true); ok(/off by 4\.000, twice the real part of τ₁/.test(x.read()), x.read()); x.f.change("k", 1); x.f.change("s", 0); ok(/With τ₁ = 0 as well/.test(x.read()), x.read()); x.f.change("zero", false); x.f.change("s", 16); x.f.change("half", true); ok(/Q isn't unitary/.test(x.read()), x.read()); x.f.change("r", 1); same(x.f.ui.v.k, 1, "the chosen one stays in the chain");
}

// real-multiplier-obstruction: the settled sizes step by step, every real multiplier, and where 2, 3, 4 and 6 win
{
  const x = one("real-multiplier-obstruction"), { size, best, nearest, LONG } = x.data, deg = Math.PI / 180;
  for (const [r, a] of [[0.9, 120], [0.9, 180], [0.5, 60], [0.3, 0], [0.95, 77]]) for (const P of [1, 2, 3, 6, 11]) { let z = [0, 0], big = 0; const p = r * Math.cos(a * deg), q = r * Math.sin(a * deg); for (let t = 0; t <= 1100; t++) { z = [p * z[0] - q * z[1] + (t % P ? 0 : 1), q * z[0] + p * z[1]]; if (t > 1100 - P) big = Math.max(big, Math.hypot(...z)); } ok(Math.abs(big - size(r, a * deg, P)) < 1e-9, `size ${r} at ${a}°, every ${P}`); }
  for (let k = 1; k < 40; k++) for (const s of [1n, -1n]) { const v = F.of(s * BigInt(k), 40n), sq = F.mul(v, v), one1 = F.of(1); let p = sq; for (let P = 3; P <= 30; P++) { p = F.mul(p, v); const more = F.sub(sq, p); assert.ok(more[0] * more[1] > 0n); } checks++; const first = F.sub(F.sub(one1, sq), F.sub(one1, v)); ok(first[0] * first[1] > 0n === (s > 0n), "2 beats 1 only for a negative number"); same(best((k / 40), s > 0n ? 0 : Math.PI, 40), s > 0n ? 1 : 2, "the figure agrees"); }
  for (const n of [2, 3, 4]) for (let k = 1; k <= 99; k++) assert.strictEqual(best(k / 100, (2 * Math.PI) / n, 200), k < 2 && n > 2 ? best(k / 100, (2 * Math.PI) / n, 200) : n); checks++;
  for (const n of [2, 3, 4]) for (let k = 1; k <= 99; k++) for (let P = 1; P <= 40; P++) if (P !== n) assert.ok(size(k / 100, (2 * Math.PI) / n, n) >= size(k / 100, (2 * Math.PI) / n, P) - 1e-12); checks++;
  const from = (n) => { let lo = 0, hi = 1; for (let i = 0; i < 40; i++) { const m = (lo + hi) / 2; if (best(m, (2 * Math.PI) / n, 200) === n) hi = m; else lo = m; } return hi; }; same([5, 6].map((n) => from(n).toFixed(3)).join(), "0.497,0.695", "where a wait of 5 or 6 starts to win"); ok(range(700, 1000).every((k) => best(k / 1000, Math.PI / 3, 200) === 6) && range(1, 694).every((k) => best(k / 1000, Math.PI / 3, 200) !== 6), "and it goes on winning"); same([size(0.5, Math.PI / 3, 1), size(0.5, Math.PI / 3, 6)].map((v) => v.toFixed(3)).join(), "1.155,1.016", "a push at every step can win");
  same([120, 180].map((a) => [1, 2, 3].map((P) => size(0.9, a * deg, P).toFixed(2)).join()).join(" "), "0.61,0.64,3.69 0.53,5.26,0.58", "the sizes in the post"); for (let i = 0; i < 400; i++) { const r = 0.02 + (0.96 * (i % 20)) / 19, a = 0.13 + (i / 400) * 3; assert.strictEqual(nearest(r * Math.cos(a), r * Math.sin(a)), best(r, a)); } checks++; for (const [b, u, v] of [[1, 0.42, 0.3], [2, -0.6, 0.17], [3, -0.55, 0.6], [4, 0, 0.8]]) same(nearest(u, v), b, "the digits stand in their own colour");
  let c = F.of(-1, 4); const beat = [c.join("/")]; for (let i = 0; i < 3; i++) { c = F.sub(F.mul(c, c), F.of(29, 16)); beat.push(c.join("/")); } same(beat.join(" "), "-1/4 -7/4 5/4 -1/4", "a beat of three without a multiplier"); same(LONG, 12, "waits shown");
  ok(/^\|λ\| = 0\.90 at 120°\. The best wait is 3, with size 3\.69/.test(x.read()), x.read()); x.f.change("line", "real"); ok(/^λ = −0\.90 is real\. The best wait is 2, with size 5\.26/.test(x.read()) && x.f.ui.v.a === 180, x.read()); x.f.change("a", 60); ok(/^λ = 0\.90 is real\. The best wait is 1, with size 10\.00/.test(x.read()), x.read());
}
console.log(`test_heroes: ${NAMES.length} figures, ${checks} checks passed`);
