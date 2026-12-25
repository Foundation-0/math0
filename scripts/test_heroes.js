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
console.log(`test_heroes: ${NAMES.length} figures, ${checks} checks passed`);
