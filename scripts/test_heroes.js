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
  prepend(...nodes) { this.children.unshift(...nodes); }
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
function open(figures, { reduced = false, width = 820, observers = true, lazy = false } = {}) {
  const frames = new Map(), page = { now: 0, errors: [], media: [], views: [], sizes: [] };
  let frameId = 0;
  const media = (q) => { const m = new Element("media"); m.query = q; m.matches = q.includes("reduced-motion") ? reduced : true; page.media.push(m); return m; };
  const observer = (list) => class { constructor(f, options) { this.f = f; this.options = options; } observe(el) { list.push({ el, options: this.options, tell: (e) => this.f([{ target: el, ...e }]) }); } };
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
    requestAnimationFrame(f) { frames.set(++frameId, f); return frameId; }, cancelAnimationFrame: (id) => frames.delete(id) });
  if (observers) Object.assign(box, { IntersectionObserver: observer(page.views), ResizeObserver: observer(page.sizes) });
  box.window = box; vm.createContext(box);
  const run = (f) => vm.runInContext(fs.readFileSync(path.join(DIR, f), "utf8"), box, { filename: f });
  run("heroes.js"); [...new Set(figures.map(([n]) => n))].forEach((n) => run(`heroes/${n}.js`));
  Object.assign(page, {
    window: box, document, H: box.M0H, live: box.M0H.live,
    see: (i, isIntersecting = true) => page.views.filter((v) => v.el === page.figs[i].cv && !v.options).forEach((v) => v.tell({ isIntersecting })),
    warm: (i, isIntersecting = true) => page.views.filter((v) => v.el === page.figs[i].cv && v.options).forEach((v) => v.tell({ isIntersecting })),
    resize(i, wide, high) { const cv = page.figs[i].cv; cv.clientWidth = wide; cv.high = high; page.sizes.filter((v) => v.el === cv).forEach((v) => v.tell({})); },
    run(seconds) {
      for (const end = page.now + seconds * 1000; page.now < end;) {
        page.now += 20;
        const batch = [...frames.values()];
        frames.clear();
        batch.forEach((f) => f(page.now));
      }
    },
    get waiting() { return frames.size; },
  });
  if (page.live.length !== figures.length && !page.errors.length) throw new Error(`${figures.map((f) => f[0])}: not every figure started`);
  if (observers && !lazy) page.figs.forEach((_, i) => page.see(i));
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
{   // warming a canvas draws once, releases its buffer at a distance, and keeps the controls and clock
  const page = open([["golden-clock"], ["blow-up"]], { lazy: true }), [a, b] = page.live;
  const [first, second] = page.figs;
  ok(!a.hero && !b.hero && !first.log.calls && !second.log.calls, "distant renderers are created on demand");
  page.warm(0);
  ok(a.hero && !a.running && first.log.frames === 1 && !b.hero, "a nearby canvas draws one still");
  page.see(0); page.run(0.2);
  const time = a.time, hero = a.hero;
  page.see(0, false); page.warm(0, false); page.run(0.2);
  ok(first.cv.width === 1 && first.cv.height === 1 && a.time === time && !a.running, "a distant canvas frees its backing buffer");
  page.warm(0);
  ok(a.time === time && a.hero === hero && first.cv.width > 1, "returning keeps the figure's state");
  page.window.fire("beforeprint");
  ok(b.hero && second.log.frames > 0 && !b.running, "print draws every figure without running its clock");
  page.window.fire("afterprint");
  same(second.cv.width, 1, "print releases a distant canvas");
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

{   // check the quantities used by the four new EIM-1 figures
  const { alphabet, transition, modes } = one("wire-crosstalk").data;
  same(alphabet.bits.length, 55, "55 words with no adjacent ones");
  same(alphabet.xor.length, 68, "68 words with no pair of adjacent switches");
  same(modes.bits.worst, 4, "the plain word rule still allows 4C");
  let worst = 0;
  for (const a of alphabet.xor) for (const b of alphabet.xor) worst = Math.max(worst, ...transition(a, b).loads);
  same(worst, 2, "full eight-wire codebook has peak coupling 2C");
  same(modes.xor.worst, worst, "the figure exhibits a peak transition");

  const { depths, bound } = one("rolling-slack").data;
  const [six, eight] = depths;
  same(bound(six, 88.75)[0], bound(eight, 88.75)[1], "the conservative envelopes cross at 88.75 cycles");
  ok(bound(six, 89)[0] > bound(eight, 89)[1], "the deeper schedule wins after the crossover");
  same(bound(eight, 189.75)[1], eight.base, "eight groups absorb precisely this much jitter without a bubble");
  ok(eight.measured < six.measured && eight.base > six.base, "the model baseline and hardware runs reverse order");

  const { steklov, queue } = one("wick-kernel").data;
  same(steklov(0), queue(0), "the two kernels agree at the origin");
  same(steklov(0.2).toFixed(8), "1.01344068", "Steklov kernel at one fifth");
  same(queue(0.2).toFixed(8), "0.98677266", "queue kernel at one fifth");

  const { phi, pi, quadrature } = one("hurwitz-quadrature").data;
  same(phi.at(-1).at, 1, "golden floor is set by q=1");
  same(pi.at(-1).at, 113, "pi floor is set by q=113");
  same((phi.at(-1).value / pi.at(-1).value).toFixed(2), "112.13", "finite Hurwitz floor ratio");
  for (const [n, err] of [[16, "0.015185"], [32, "0.018966"], [55, "0.000192"], [64, "0.016191"]]) {
    same(quadrature[n - 1].toFixed(6), err, "golden quadrature at N=" + n);
  }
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
// ------------------------------------------------------------------ post 5, the figures added with the longer version

const choose = (n, k) => { let v = 1n; for (let i = 0n; i < BigInt(k); i++) v = (v * (BigInt(n) - i)) / (i + 1n); return k < 0 || k > n ? 0n : v; };
const words = (letters, n) => range(0, n).reduce((l) => l.flatMap((w) => letters.map((x) => [...w, x])), [[]]);
const upBits = (n) => { let k = 0; while (1n << BigInt(k) < n) k++; return k; };

// letter-lens: the letters as they were posted, and the width of what they leave
{
  const x = one("letter-lens"), { WORDS, left, PHI } = x.data, posted = { russell: REPORT.letters["19:30"], hooke: REPORT.letters["22:50"] };
  for (const [k, years, seconds] of [["russell", 44, 55.0881e-6], ["hooke", 32, 0.0177382]]) {
    const W = WORDS[k], q = left(W.word); same(W.word.map((y) => (y === 1 ? "早" : "晚")).join(""), posted[k], `${k}: the posted letters`);
    ok(total(W.word) === years && Math.abs(86400 * q.wide / seconds - 1) < 1e-5 && Math.abs(q.wide * PHI ** years - 1) < 1e-12 && q.at <= W.p / W.q + 1e-12 && W.p / W.q < q.at + q.wide + 1e-12, `${k}: width and place`);
  }
  x.f.change("n", 30); x.page.run(1); ok(/30 letters, 44 years: 55\.0881 µs/.test(x.read()), x.read());
}

// return-grid: the greatest common divisor, its closed form, and the orders found by stepping
{
  const { U, grid, closed } = one("return-grid").data;
  for (let m = 1; m <= 4; m++) {
    for (let n = 1; n <= 60; n++) assert.ok(grid(m, n) === closed(m, n)[0]); checks++;
    for (let q = 2; q <= 60; q++) { let a = 0, b = 1, k = 0; do { [a, b] = [b, (m * b + a) % q]; k++; } while (a !== 0 || b !== 1 % q); for (let n = 1; n <= 60; n++) assert.ok((n % k === 0) === (grid(m, n) % BigInt(q) === 0n), `m = ${m}, q = ${q}, n = ${n}`); } checks++;
  }
  ok(grid(1, 24) === 144n && grid(1, 20) === 55n && U(1, 12) === 144n, "144 at 24 years and 55 at 20");
}

// late-return: every small denominator, the order of the scale in each ring, and the bands of the control
{
  const { CLOCKS, run, trip } = one("late-return").data, gcd = (a, b) => (b ? gcd(b, a % b) : a);
  const order = (red, q) => { let v = red.map((_, i) => (i ? 0 : 1 % q)), k = 0; const first = v.join(); do { const t = v.at(-1); v = v.map((_, i) => ((i ? v[i - 1] : 0) + t * red[i]) % q); k++; } while (v.join() !== first); return k; };
  for (const [k, top, fail] of [["3", 28, "26/27 27/28"], ["4", 31, "30/31"]]) { const bad = []; for (let q = 2; q <= top; q++) for (let p = 1; p < q; p++) if (gcd(p, q) === 1) { const r = run(k, p, q); assert.ok(total(r.letters.slice(r.start)) === order(CLOCKS[k].red, q), `${p}/${q}`); if (r.start) bad.push(`${p}/${q}`); } same(bad.join(" "), fail, `letters up to ${k} years: what does not come home`); }
  same(["26-27", "27-28", "30-31"].map((i) => { const T = trip(i); return [T.start, T.tail, T.ring, T.years].join(); }).join(" "), "4,9,73,117 4,10,28,48 6,13,34991,61568", "tails and rings");
  same(["26-27", "27-28"].map((i) => trip(i).letters.slice(0, 3).join("")).join(), "322,322", "both begin 3, 2, 2");
  const F1 = CLOCKS.gold.beta; for (let q = 2; q <= 40; q++) for (let p = 1; p < q; p++) if (gcd(p, q) === 1) { let inside = false; for (let l = 1; l < 24; l += 2) inside ||= p / q > 1 - F1 ** (1 - 2 * l) && p / q < 1 - F1 ** (-1 - 2 * l); assert.ok(inside === run("gold", p, q).start > 0, `control ${p}/${q}`); } checks++;
  ok(25 / 26 < 0.96159173517946807 && 26 / 27 > 0.96159173517946808, "where the threshold lies");
}

// name-arcs: as many as fit, and no more
{
  const { room } = one("name-arcs").data; for (const k of [3, 4, 5, 8]) for (const h of [1, 2]) { const n = room(k, h); ok(n * h <= Math.max(k, h * 1) && (n + 1) * h > k, `width 1/${k}, moves 1/${h}`); } same(room(3, 0), 1, "one when every move is allowed");
}

// cost-tree: the loss as a divergence and as an area, and the words counted one by one
{
  const x = one("cost-tree"), { SETS, facts, leaves } = x.data;
  for (const c of Object.values(SETS)) {
    const f = facts(c); ok(Math.abs(f.best - f.equal - f.gap) < 1e-12 && Math.abs(f.gap - f.area) < 1e-7, `costs ${c}: ${f.gap} and ${f.area}`);
    const grow = (b) => { let best = 1; const inner = c.filter((v) => v <= b).map((v) => grow(b - v)); if (inner.length) best = Math.max(best, total(inner)); return best; };
    for (let b = 1; b <= 9; b++) ok(leaves(c, b) === grow(b) && leaves(c, b) <= f.rho ** b + 1e-9 && leaves(c, b) >= f.rho ** (b - Math.max(...c) + 1) - 1e-9, `costs ${c}, budget ${b}`);
  }
  const f = facts([1, 2]); ok(f.best.toFixed(6) === "0.694242" && f.gap.toFixed(6) === "0.027575", "0.694242 and 0.027575");
}

// block-cost: whole numbers for the second dip, every short block listed, and Lambert's formula
{
  const x = one("block-cost"), { costs, lambert } = x.data, C = 20, SIZES = [1, 2, 4, 8, 16, 32, 64], exact = SIZES.map((m) => { let pay = 0n; for (let k = 1; k <= m; k++) pay += choose(m, k) * 3n ** BigInt(k) * 17n ** BigInt(m - k) * BigInt(upBits(BigInt(m)) + upBits(choose(m, k))); const D = 20n ** BigInt(m), all = D ** 20n, none = 17n ** BigInt(20 * m); return (1000000n * (all * D + 20n * (all - none) * D + 20n * pay * all)) / (20n * BigInt(m) * D * all); });
  same(exact.join(), "1011240,790498,764624,778016,768370,717268,674241", "the exact floors"); const J = costs({ code: "rank", p: 0.15, beta: 0, shared: false }); same(SIZES.map((m) => Math.floor(1e6 * J[m])).join(), exact.join(), "and the figure");
  for (const code of ["two", "rank"]) for (const p of [0.05, 0.3]) for (const beta of [0, 0.6]) {
    const L = costs({ code, p, beta, shared: true }); for (let m = 1; m <= 9; m++) { let s = 1 / C; for (const w of words([0, 1], m)) { let v = w[0] ? p : 1 - p; for (let i = 1; i < m; i++) { const on = p * (1 - beta) + (w[i - 1] ? beta : 0); v *= w[i] ? on : 1 - on; } const k = total(w); if (k) s += v * (1 + (code === "two" ? m : upBits(BigInt(m)) + upBits(choose(m, k)))); } assert.ok(Math.abs(s / m - L[m]) < 1e-12, `${code} ${p} ${beta} ${m}`); } checks++;
  }
  for (const p of [0.01, 0.03, 0.05, 0.1]) for (const beta of [0, 0.3]) {   // the formula leaves out empty lines, so it is held against the cost without them
    const cost = (m) => (1 + 1 / C) / m + 1 - (1 - p) * (1 - p * (1 - beta)) ** (m - 1), m = lambert({ p, beta }), best = range(1, 65).reduce((a, k) => (cost(k) < cost(a) ? k : a));
    ok(Math.abs(best - m) < 1 && cost(m) <= Math.min(cost(m - 0.01), cost(m + 0.01)), `p = ${p}: the best length ${m}`);
  }
  for (const beta of [0, 0.3]) { const L = costs({ code: "two", p: 0.05, beta, shared: false }); ok(Math.abs(L.indexOf(Math.min(...L.slice(1))) - lambert({ p: 0.05, beta })) < 1, "and against the whole cost when few lines are empty"); }
  ok(lambert({ p: 0.402, beta: 0 }) > 1 && lambert({ p: 0.404, beta: 0 }) === null, "too full to skip past 40.3%"); x.f.press("dip"); x.page.run(1); ok(/stops at 4, and 64 is better/.test(x.read()), x.read());
}

// batch-waves: both timetables are legal, and the ratios
{
  const { CASES, plan } = one("batch-waves").data, R = (id, m) => { const P = plan(id, m); return [P.apart.length, P.D]; };
  for (const id of Object.keys(CASES)) for (let m = 1; m <= 9; m++) {
    const P = plan(id, m), sent = [P.apart.map((b) => b.on), P.mixed.map((b) => b.map((v) => v.c))], sum = range(0, P.C).map((c) => total(P.loads.map((r) => r[c])));
    for (const l of sent) { assert.ok(l.every((b) => b.length <= P.W && new Set(b).size === b.length) && range(0, P.C).every((c) => l.filter((b) => b.includes(c)).length === sum[c]), `${id}, ${m}: legal`); } ok(P.D >= Math.max(...sum) && P.D * P.W >= P.E && Math.max(...P.loads.flat()) <= m, `${id}, ${m}: no fewer is possible`);
  }
  for (let m = 1; m <= 9; m++) { const P = plan("one", m); if (m <= 4) ok(Math.abs(P.apart.length / P.win - (2 - 1 / Math.min(4, m))) < 1e-12, `one window, up to ${m}`); let best = 0; for (let d = 1; d <= m; d++) best = Math.max(best, 1 + Math.floor((2 * d * 8) / 9) / d); const [n, d] = R("two", m); ok(Math.abs(n / d - best) < 1e-12, `two windows, up to ${m}`); }
  same([R("two", 8), R("two", 9), R("tight", 1)].join(" "), "11,4 25,9 2,1", "11/4, 25/9 and 2");
}

// gini-curve: the pair of windows that reaches it, and random windows that never pass it
{
  const { curve, bound, worst } = one("gini-curve").data, rand = one("gini-curve").page.H.rng(5);
  for (const C of [9, 12, 20]) {
    for (let g = 1; g <= C + 1e-9; g += 0.1) { const v = worst(Math.min(g, C), C); assert.ok(Math.abs(v.ratio - curve(Math.min(g, C), C)) < 1e-9 && Math.abs(v.g - Math.min(g, C)) < 1e-9 && v.p >= 0 && v.p <= 1 && v.ratio <= bound(g) + 1e-9, `C = ${C}, g = ${g}: ${v.ratio}`); } checks++;
    for (let i = 0; i < 4000; i++) { let E = 0, S = 0, N = 0, D = 0; for (let t = 0; t < 1 + Math.floor(rand() * 3); t++) { const l = range(0, 1 + Math.floor(rand() * 10)).map(() => (rand() < 0.5 ? 1 + Math.floor(rand() * C) : [1, 4, 5, 9][Math.floor(rand() * 4)])); E += total(l); S += total(l.map((h) => h * h)); N += total(l.map((h) => Math.ceil(h / 8))); D += Math.max(l.length, Math.ceil(total(l) / 8)); } assert.ok(N / D <= curve(S / E, C) + 1e-9, `random windows: ${N}/${D}`); } checks++;
  }
  const win = [...Array(22).fill([...Array(5).fill(9), 4, 4, 4]), ...Array(3).fill([...Array(6).fill(9), 4, 4])]; same([total(win.flat().map((h) => Math.ceil(h / 8))), total(win.map((l) => Math.max(l.length, Math.ceil(total(l) / 8)))), total(win.flat().map((h) => h * h)) / total(win.flat())].join(), "328,200,8", "the 25 windows"); ok(Math.abs(curve(8, 9) - 41 / 25) < 1e-12 && Math.abs(curve(8.6, 9) - 137 / 75) < 1e-12, "41/25 and 137/75");
}

// queue-price: the known values, the polynomials, and the approach to the limit
{
  const { ratio, least, T0, KAPPA } = one("queue-price").data, P = { 2: [1, -6, 1], 3: [4, -56, 24, -3], 4: [27, -680, 540, -160, 16], 5: [256, -10128, 12800, -6600, 1500, -125], 6: [3125, -178542, 328125, -257040, 98280, -18144, 1296] };
  same([2, 3, 4, 8, 16].map((B) => least(B).bits.toFixed(4)).join(), "2.5431,3.7615,4.6073,6.6220,8.6256", "the table"); ok(Math.abs(least(2).value - 3 - 2 * Math.SQRT2) < 1e-12 && KAPPA.toFixed(4) === "1.5441", "3 + 2√2 and κ");
  for (const [B, co] of Object.entries(P)) { const z = least(+B).value, size = total(co.map((c, i) => Math.abs(c) * z ** (co.length - 1 - i))); ok(Math.abs(co.reduce((s, c) => s * z + c, 0)) / size < 1e-12, `B = ${B}: a root of its polynomial`); }
  let last = 0; for (let B = 2; B <= 64; B++) { const L = least(B); for (let x = 1.01; x < 4; x += 0.03) assert.ok(ratio(x, B) >= L.value - 1e-9 * L.value); assert.ok(L.value / B ** 2 > last && L.value / B ** 2 < KAPPA && Math.abs((L.value / B ** 2 - KAPPA * (1 - T0 ** 2 / (12 * B * B))) * B ** 4) < 0.11, `B = ${B}`); last = L.value / B ** 2; } checks++;
}

// queue-fiber: every arrival word tried
{
  const { fits, real } = one("queue-fiber").data, log = { dots: (d) => +(d >= 0), times: (d) => +(d !== 0), sizes: Math.abs, both: (d) => d };
  for (let n = 3; n <= 6; n++) for (let B = 2; B <= 4; B++) {
    const all = words(range(0, B + 1), n).map((A) => { let q = 0; const d = A.map((a) => { const v = q + a - 1; q = Math.max(v, 0); return v; }); return { A, q, d }; }).filter((r) => !r.q), me = all.find((r) => r.A.join() === real(n).join());
    for (const [k, f] of Object.entries(log)) same(fits(n, B, k).map((A) => A.join("")).sort().join(), all.filter((r) => r.d.map(f).join() === me.d.map(f).join()).map((r) => r.A.join("")).sort().join(), `n = ${n}, B = ${B}, ${k}`);
    let row = [1]; for (let i = 0; i <= n; i++) row = range(0, row.length + B).map((j) => total(range(0, B + 1).map((a) => row[j - a] || 0))); same(fits(n, B, "dots").length, row[n] / (n + 1), "the coefficient formula"); same([fits(n, B, "sizes").length, fits(n, B, "both").length].join(), `${n},1`, "sizes, and sizes with dots");
  }
}

// relay-map: every setting and every hour
{
  const { join, slow } = one("relay-map").data; for (let a1 = 0; a1 <= 8; a1++) for (let b1 = 0; b1 <= 4; b1++) for (let a2 = 0; a2 <= 12; a2++) for (let b2 = 0; b2 <= 4; b2++) for (const how of ["row", "side"]) { const [a, b] = join(a1, b1, a2, b2, how); for (let x = -3; x <= 12; x++) assert.ok(Math.max(a, x + b) === slow(x, a1, b1, a2, b2, how)); } checks++;
}

// who-waited: the determinant against the stories, and every graph of three jobs
{
  const { CASES, stories, matrix, det } = one("who-waited").data; same(Object.keys(CASES).map((k) => stories(k).length).join(), "4,3,2,4,0", "stories"); same(["ties", "loop"].map((k) => det(matrix(k))).join(), "4,3", "determinants");
  const E = range(0, 4).flatMap((i) => range(1, 4).filter((j) => j !== i).map((j) => [i, j])); let seen = 0;
  for (let m = 0; m < 1 << E.length; m++) { const e = E.filter((_, i) => (m >> i) & 1), into = range(1, 4).map((v) => e.filter((x) => x[1] === v).map((x) => x[0])); if (into.some((l) => !l.length)) continue; let n = 0; for (const a of into[0]) for (const b of into[1]) for (const c of into[2]) { const up = [0, a, b, c]; n += [1, 2, 3].every((v) => up[up[up[v]]] === 0); } const L = into.map((l, i) => range(0, 3).map((j) => (i === j ? l.length : -(l.includes(j + 1))))); assert.ok(det(L) === n); seen += n > 0; } checks++; same(seen, 304, "graphs with a story");
}

// glass-stage: the tables found by trying them all, and every move
{
  const { TABLES, ARMS, pose, LEFT } = one("glass-stage").data, found = [];
  for (const c of words([1, 2, 3, 4], 5)) for (let w = 0; w <= 8; w++) { const t = [...c, w], p = range(0, 6).map((h) => pose(t, h, false)), still = (h, l) => l.every((i) => p[h][i] === p[0][i]); if (still(1, [6, 7, 9, 10, 11]) && p[2][6] > p[0][6] && still(2, [10]) && p[3][10] > p[0][10] && still(4, [11]) && p[5][11] > p[0][11]) found.push(t.join()); }
  same(found.sort().join(" "), TABLES.map((t) => t.join()).sort().join(" "), "the same twenty"); same(["moves", "second", "third"].map((k) => TABLES.filter(LEFT[k]).length).join(), "20,10,4", "20, 10, 4");
  const free = (h) => [h, Math.max(-1, h), Math.max(0, h - 1), Math.max(0, h - 4), Math.max(0, h - 2), Math.max(0, h - 2), Math.max(0, h - 4)], sig = new Set();
  for (const t of TABLES) { const r = pose(t, 0, false), taut = []; for (let h = -2; h <= 6; h++) { const p = pose(t, h, false), g = pose(t, h, true), f = h >= 0 ? Math.max(h - 1, 0) : Math.min(0, h + 1), c = Math.max(0, h - 2); same([4, 5, 6, 7, 9, 10, 11].map((i) => p[i] - r[i]).join(), free(h).join(), "strings free"); same(g.map((v, i) => v - r[i]).join(), [f, f, f, f, h, h, f, f, c, c, c, f].join(), "under glass"); taut.push(...[p, g].map((q) => ARMS(...t).map(([i, j, k]) => +(q[j] === q[i] + k)).join(""))); }
    const a = pose(t, 2, false), b = pose(t, 4, false); assert.ok(LEFT.second(t) === (a[6] + t[1] === a[9] + t[3]) && LEFT.third(t) === (LEFT.second(t) && b[7] + t[2] === b[10] + t[4])); if (LEFT.third(t)) { sig.add(taut.join()); same(r[11], 8 + t[2], "the hour of the last dancer"); } } same(sig.size, 1, "the last four touch alike at every step");
}

// dial-states: the machine against the languages left after every beginning, for every word of up to six letters
{
  const { WORDS, machine, formula } = one("dial-states").data; same(["one", "two", "four", "turn2", "turn4"].map((k) => machine(WORDS[k]).states.length).join(), "16,16,16,22,28", "the five programs");
  const least = (w) => { const n = w.length, l = []; for (let m = 0; m < 1 << (n - 1); m++) { let s = "", ok = true, on = new Set(); for (let i = 0; i < n; i++) { if (on.has(w[i])) ok = false; on.add(w[i]); s += "o"; if (i < n - 1 && (m >> i) & 1) { s += "t"; on = new Set(); } } if (ok) l.push(s); } const rest = new Map(); for (const s of l) for (let i = 0; i <= s.length; i++) { const k = s.slice(0, i); if (!rest.has(k)) rest.set(k, []); rest.get(k).push(s.slice(i)); } return new Set([...rest.values()].map((v) => v.sort().join())).size; };
  let count = 0; for (let n = 1; n <= 6; n++) for (const w of words(["A", "B", "C"], n)) { const s = w.join(""); assert.ok(least(s) === machine(s).states.length && least(s) === formula(s), s); count++; } checks++; same(count, 1092, "words of three letters"); Object.values(WORDS).forEach((w) => same(least(w), formula(w), w));
}

// vow-decoder: both messages, every misreading, and the three shares that are noticed
{
  const { LINES, read, swap, second } = one("vow-decoder").data, R = LINES.map(read); same(R.map((r) => r.letter).join(""), "IDOOURSLEAR", "the vow"); same(R.map((r) => r.at).join(""), "24424675367", "the places"); same(second(R.map((r) => r.at)), "YOURS.", "the second message");
  let clean = 0, large = 0; LINES.forEach((s, i) => { for (let j = 1; j <= 7; j++) { const r = read(swap(s, j)); if (!r.at) clean++; else if (second(R.map((q, k) => (k === i ? r.at : q.at))) === null) large++; } }); same([clean, large].join(), "11,7", "18 of 77 are noticed");
  let code = 0, seen = 0; for (const w of words(["E", "Y"], 7)) { const s = w.join(""); if (!read(s).at) code++; else for (let j = 1; j <= 7; j++) seen += !read(swap(s, j)).at; } same([code, seen].join(), "16,112", "112 of 784");
  const N = 28n ** 6n; ok(7n ** 10n < N && N <= 7n ** 11n, "eleven lines and no fewer"); let S = 0n; for (let i = 0n; i < 11n; i++) { const f = 7n ** i, a = (N % (7n * f)) / f, b = N % f; S += b * (a + 1n) * (6n - a) + (f - b) * a * (7n - a); } same(F.of(11n * N + S, 77n * N).join("/"), "2185/9856", "with a range check"); const L = 7n ** 10n, t = N / L, r = N % L; same(F.sub(F.of(1), F.of(2n * ((L * t * (t - 1n)) / 2n + r * t), 7n * N)).join("/"), "12641/14336", "the best rearrangement");
}

// lear-cube: the weights of the whole code, those of its dual, and the ways to explain a few flips
{
  const { LINES, HITS, fill, odd, key, explain } = one("lear-cube").data, rand = one("lear-cube").page.H.rng(9), any = () => fill(range(0, 27).map(() => +(rand() < 0.5))); for (let i = 0; i < 300; i++) { const b = any(); assert.ok(odd(b).length === 0 && (total(b) === 0 || total(b) >= 8)); } checks++;
  const P = []; for (let m = 0; m < 65536; m++) { const r = [0, 4, 8, 12].map((s) => (m >> s) & 15), bits = (v) => range(0, 4).reduce((s, i) => s + ((v >> i) & 1), 0); if (r.every((v) => bits(v) % 2 === 0) && (r[0] ^ r[1] ^ r[2] ^ r[3]) === 0) P.push([m, total(r.map(bits))]); } same(P.length, 512, "square layers"); const wt = new Map(P), A = Array(65).fill(0); for (const [z] of P) { const v = Array(33).fill(0); for (const [a, k] of P) v[k + wt.get(a ^ z)]++; v.forEach((p, i) => p && v.forEach((q, j) => { A[i + j] += p * q; })); }
  same(range(0, 33).filter((i) => A[i]).map((i) => `${i}:${A[i]}`).join(" "), "0:1 8:216 12:1728 14:6912 16:24732 18:97536 20:395712 22:1128960 24:3706344 26:7755264 28:16818048 30:22468608 32:29409606", "how many of each weight"); ok(total(A) === 2 ** 27 && range(0, 65).every((i) => A[i] === A[64 - i]), "2^27 in all");
  const dual = (k) => { let s = 0n; for (let i = 0; i <= 64; i++) if (A[i]) for (let j = 0; j <= k; j++) s += BigInt(A[i]) * (j % 2 ? -1n : 1n) * choose(i, j) * choose(64 - i, k - j); return s / 2n ** 27n; }; same(range(1, 9).map(dual).join(), "0,0,0,48,0,192,0,2304", "the dual");
  same(new Set(range(0, 64).map((n) => HITS[n].join())).size, 64, "64 places, 64 different triples"); const ways = (S) => explain([...key(S)]).length; for (let i = 0; i < 60; i++) { const S = [...new Set(range(0, 1 + (i % 3)).map(() => Math.floor(rand() * 64)))]; assert.ok(ways(S) === 1, S.join()); } checks++;
  same([ways([0, 1, 4, 5]), ways([0, 1, 4, 16]), ways([0, 5, 17, 20]), ways([0, 1, 2, 4])].join(), "4,2,2,1", "a square, a corner, half a box, and four places in no box");
  const by = new Map(); for (let a = 0; a < 64; a++) for (let b = a + 1; b < 64; b++) for (let d = b + 1; d < 64; d++) for (let e = d + 1; e < 64; e++) { const seen = Array(48).fill(0); for (const v of [a, b, d, e]) for (const l of HITS[v]) seen[l] ^= 1; const k = seen.join(""); by.set(k, (by.get(k) || 0) + 1); }
  const share4 = {}; for (const n of by.values()) share4[n] = (share4[n] || 0) + 1; same(JSON.stringify(share4), '{"1":621120,"2":6912,"4":108}', "four mistakes"); let share = 0; for (let a = 0; a < 64; a++) for (let b = a + 1; b < 64; b++) share += LINES.some((l) => l.includes(a) && l.includes(b)); same(share, 48 * 6, "neighbours");
}

// darwin-grid: all routes, and the rows shuffled
{
  const { ROWS, SAID, LINES, score } = one("darwin-grid").data; same(LINES.main.join(""), "一生春衣渡雪春時", "from top left"); same(LINES.anti.join(""), "衣春梳秋雪成將春", "from top right"); same(LINES.anti.filter((x, i) => x !== SAID[1][i]).length, 1, "one character differs");
  let best = [0, 0]; const go = (p) => { if (p.length === 8) { const s = score(p); if (s > best[0]) best = [s, 1]; else if (s === best[0]) best[1]++; return; } for (let i = 0; i < 8; i++) if (!p.includes(i)) go([...p, i]); }; go([]); same(best.join(), "15,1", "one best route of 40,320");
  let poly = [1n]; ROWS.forEach((r, i) => { const f = [0n, 0n, 0n]; r.forEach((a, j) => r.forEach((b, k) => { if (j !== k) f[(a === SAID[0][i]) + (b === SAID[1][i])]++; })); poly = range(0, poly.length + 2).map((d) => f.reduce((s, v, e) => s + v * (poly[d - e] || 0n), 0n)); }); same(F.of(poly[15], 56n ** 8n).join("/"), "1/1727094849536", "with every row shuffled");
}

// lag-map: past the bound it is right, and without the shift it cannot tell the orders apart
{
  const { SEQ, weigh, answer, dot6, V } = one("lag-map").data; for (let a = 65; a < 91; a++) for (let b = 65; b < 91; b++) { const d = dot6(String.fromCharCode(a), String.fromCharCode(b)); assert.ok(a === b ? d === 6 : d <= 4); } checks++;
  for (const s of ["ABCA", "ACBA", "FBCDEAGHAF"]) { const need = Math.log(s.length - 1 + V) / 2; for (let b = need + 0.01; b < 24; b += 0.7) { const r = weigh(s, { beta: b, shift: true, late: false }); assert.ok(r.best === answer(s) && r.share > 0.5, `${s} at ${b}`); } } checks++;
  const flat = (s) => Object.entries(weigh(s, { beta: 4, shift: false, late: false }).by).sort().map(([k, v]) => k + v.toFixed(12)).join(); same(flat("ABCA"), flat("ACBA"), "blind to order"); const n = SEQ.twice.length, lg = Math.log(n - 1 + V); ok(weigh(SEQ.twice, { beta: ((lg + 0.1) * n + lg) / 2 + 0.1, shift: true, late: true }).best === answer(SEQ.twice), "the latest match");
}

// theme-flow: the sums, both distances, and the bound on chance
{
  const { THEMES, moved } = one("theme-flow").data, M = moved(false), S = moved(true); same([M.n, M.m, S.m].join(), "1689,1048576,977486", "totals"); same([`${M.up}/${M.all}`, `${S.up}/${S.all}`].join(), "125340995/885522432,62022209/550324618", "what has to be moved"); ok(Math.abs(M.value - total(THEMES.map(([, a, b]) => Math.abs(a / 1689 - b / 1048576))) / 2) < 1e-12 && M.value.toFixed(4) === "0.1415", "half the sum of the gaps"); ok(15 - (2 * 1689 * ((1048576 * M.value) / (1689 + 1048576)) ** 2) / Math.LN2 < -80, "under 2^−80");
}

// context-phase: the memory run as the page runs it
{
  const { kept, forget, HALF } = one("context-phase").data; for (const h of [HALF, 64]) { let mem = []; const oldest = []; for (let n = 1; n <= 6 * h; n++) { if (mem.length === 2 * h) mem = mem.slice(h); mem.push(n); oldest[n] = mem[0]; assert.ok(mem.length === kept(n, h), `${n} letters`); } for (let n = h + 1; n <= 3 * h; n++) { let k = 0; while (oldest[n + k] <= n) k++; assert.ok(k === forget(kept(n, h) - h, h), `forgetting from ${n}`); } checks++; }
}

// numbers in post 5 that have no figure of their own
{
  const tail = (N, K, s, j) => F.of(range(j, s + 1).reduce((t, i) => t + choose(K, i) * choose(N - K, s - i), 0n), choose(N, s)).join("/"); same(tail(136, 71, 33, 26), "1063045933965141/2989262529030334370", "rings and kisses"); same(tail(120, 60, 17, 15), "1036585/1901757117", "and without the lead");
  const COLS = 20, cells = REPORT.raster.map((r) => range(0, COLS).map((i) => { let v = parseInt(r.slice(2 * i, 2 * i + 2), 16), k = 0; while (v) { k += v & 1; v >>= 1; } return k; })), per = cells.map(total), T = total(per), full = cells.flat().filter(Boolean).length, busy = per.filter(Boolean).length;
  same([T, 129 + COLS * busy + 8 * full, 129 + COLS * busy + total(cells.flat().filter(Boolean).map((k) => 3 + upBits(choose(8, k)))), upBits(choose(20640, 1038))].join(), "1038,7737,6867,5931", "four ways to price the picture");
  const hit = (N, j, k) => { let p = 1; for (let i = 0; i < j; i++) p *= (N - k - i) / (N - i); return 1 - Math.max(0, p); }, a = 129 + 2580 * hit(20640, 160, 1038) + 20640 * hit(20640, 8, 1038), b = 129 + COLS * busy + 160 * total(per.map((k) => hit(160, 8, k))); ok(a >= 9689.81 && a < 9689.82 && b >= 8468.98 && b < 8468.99, `what shuffled dots cost: ${a}, ${b}`);
}

// ------------------------------------------------------------------ the dial as a machine, and the rest of the archive

/** Every way to cut n transfers into steps of at most cap. */
const cuts = (n, cap) => (n ? range(1, Math.min(n, cap) + 1).flatMap((v) => cuts(n - v, cap).map((l) => [v, ...l])) : [[]]);
/** The random numbers of the archive's own checks: a 64-bit congruential generator, upper bits. */
const wide = (s) => { s = BigInt(s); return (n) => { s = (s * 6364136223846793005n + 1442695040888963407n) & ((1n << 64n) - 1n); return Number((s >> 33n) % BigInt(n)); }; };
/** What is wrong with a timetable of n copies: r and w are the starts, R and W the ports for each, S the ports in all. */
const broken = ({ r, w }, B, a, b, R, W, S = Infinity) => {
  const n = r.length, use = new Map(); if (w.length !== n) return "length";
  for (let i = 0; i < n; i++) if (!(r[i] >= 0) || w[i] < r[i] + a || (i + B < n && r[i + B] < w[i] + b)) return `tile ${i}`;
  [r, w].forEach((l, d) => l.forEach((t) => { const u = use.get(t) || use.set(t, [0, 0]).get(t); u[d]++; })); return [...use.values()].some(([x, y]) => x > R || y > W || x + y > S) ? "ports" : "";
};
/** The least time in which n copies can finish with separate ports, from the constraints alone: raise every start until nothing is violated. */
const least = (n, B, a, b, P) => { const r = Array(n).fill(0), w = Array(n).fill(a); for (let moved = true; moved;) { moved = false; const up = (l, i, v) => { if (v > l[i]) { l[i] = v; moved = true; } }; for (let i = 0; i < n; i++) { if (i >= P) { up(r, i, r[i - P] + 1); up(w, i, w[i - P] + 1); } if (i >= B) up(r, i, w[i - B] + b); up(w, i, r[i] + a); } } return Math.max(...w) + b; };

// dial-linearizer: every order is legal, the sorted one is as fast as anything can be, and the fences are as few as can be
{
  const x = one("dial-linearizer"), { groups, order, run, fences, free } = x.data, T = (how, B, a, f) => run(order(how, 16, B, a, 1), B, a, 1, f).T;
  same(["simple", "batched", "retimed"].map((k) => [T(k, 4, 4), T(k, 4, 4, true), fences(order(k, 16, 4, 4, 1), 4).size].join()).join(" "), "65,65,16 29,44,7 23,41,8", "65, 29 and 23 cycles; 65, 44 and 41 with fences");
  same([4, 5, 6].map((B) => T("retimed", B, 4)).join(), "23,20,20", "a fifth buffer helps and a sixth does not"); ok(Math.abs(65 / 23 - 2.83) < 0.005 && Math.abs(65 / 41 - 1.59) < 0.006 && Math.abs(1 - 23 / 29 - 0.207) < 5e-4, "2.83, 1.59 and 21%");
  let many = 0;
  for (const n of [1, 2, 3, 5, 8, 12, 16]) for (const B of range(1, 9)) for (const a of range(1, 9)) for (const b of [1, 2, 4]) {
    for (const how of ["simple", "batched", "retimed"]) { const p = order(how, n, B, a, b), s = run(p, B, a, b, false); if (broken(s, B, a, b, 1, 1) || s.T !== Math.max(...s.w) + b) assert.fail(`${how} ${n},${B},${a},${b}: ${broken(s, B, a, b, 1, 1)}`); if (how === "retimed") { assert.strictEqual(s.T, least(n, B, a, b, 1)); range(0, n).forEach((i) => assert.ok(s.r[i] <= free(i, B, a + b))); } }
    many++;
  }
  ok(many === 1344, "the program sorted by start time loses nothing, on 1,344 machines with one port each way");
  // fences: the greedy choice against every subset, for short programs, and nothing passes one
  for (const how of ["simple", "batched", "retimed"]) for (const B of [1, 2, 3]) {
    const p = order(how, 4, B, 2, 1), at = (i, d) => p.findIndex((e) => e[0] === i && e[1] === d), need = range(0, 4).map((i) => [at(i, 0), at(i, 1)]).concat(range(0, 4 - B).map((i) => [at(i, 1), at(i + B, 0)])), fit = (S) => need.every(([u, v]) => range(u, v).some((k) => S >> k & 1));
    same(fences(p, B).size, Math.min(...range(0, 256).filter(fit).map((S) => upBits(1n << BigInt(S)) && S.toString(2).replace(/0/g, "").length || 0)), `${how}, ${B} buffers: the fewest fences`);
    const s = run(p, B, 2, 1, true); same(broken(s, B, 2, 1, 1, 1), "", "a fenced program is legal"); for (const [k, end] of s.stops) p.forEach(([i, d], j) => { const t = (d ? s.w : s.r)[i]; ok(j <= k ? t + (d ? 1 : 2) <= end : t >= end, "a fence waits for all"); });
  }
  same(groups(4, 2).map((e) => e.join("")).join(), "00,10,01,11,20,30,21,31", "two in, two out");
  ok(/^23 cycles, waiting for single transfers\. .* takes 65, .* 2\.83 times/.test(x.read()), "what it says at first"); x.f.change("wait", "fence"); x.page.run(0.05); ok(/^41 cycles with 8 fences.* 1\.59 times/.test(x.read()), "with fences"); x.f.change("how", "simple"); x.page.run(0.05); ok(/^65 cycles with 16 fences.* 1\.00/.test(x.read()), "one at a time");
  // the sorting works for any number of ports, separate or shared: a split queue against the program made from it
  let lin = 0; const issue = (p, B, a, b, [R, W, S]) => { const r = [], w = [], use = new Map(), cap = [R, W]; let t = 0; for (const [i, d] of p) { t = Math.max(t, d ? r[i] + a : i >= B ? w[i - B] + b : 0); for (;; t++) { const u = use.get(t) || use.set(t, [0, 0]).get(t); if (u[d] < cap[d] && u[0] + u[1] < S) { u[d]++; break; } } (d ? w : r)[i] = t; } return { r, w }; };
  const I = Infinity; for (const [R, W, S] of [[1, 1, I], [2, 2, I], [4, 4, I], [2, 1, I], [1, 2, I], [I, I, I], [I, I, 1], [I, I, 2], [I, I, 4]]) for (const n of [1, 2, 3, 5, 8, 12, 16]) for (const B of range(1, 9)) for (const a of [1, 2, 4, 8]) for (const b of [1, 2, 4]) {
    const r = [], w = []; for (let t = 0; w.length < n; t++) { let i = 0, o = 0; while (w.length < r.length && o < W && i + o < S && r[w.length] + a <= t) { w.push(t); o++; } while (r.length < n && i < R && i + o < S && (r.length < B || (w.length > r.length - B && w[r.length - B] + b <= t))) { r.push(t); i++; } }
    const p = range(0, n).flatMap((i) => [[w[i], 0, i, 1], [r[i], 1, i, 0]]).sort((x, y) => x[0] - y[0] || x[1] - y[1] || x[2] - y[2]).map((e) => [e[2], e[3]]), s = issue(p, B, a, b, [R, W, S]);
    if (broken({ r, w }, B, a, b, R, W, S) || broken(s, B, a, b, R, W, S) || s.r.some((v, i) => v > r[i]) || s.w.some((v, i) => v > w[i])) assert.fail(`sorting loses at ${[R, W, S, n, B, a, b]}`); lin++;
  }
  same(lin, 6048, "on all 6,048 machines no transfer starts later after sorting");
}

// buffer-knee: the formula is the least time, and it bends where the buffers cover the stay
{
  const { start, finish } = one("buffer-knee").data; let many = 0;
  for (const N of [1, 2, 3, 5, 8, 13, 16, 31, 48]) for (const B of range(1, 17)) for (const P of [1, 2, 3]) for (const [a, b] of [[1, 1], [4, 1], [2, 3], [8, 4], [5, 2]]) { const r = range(0, N).map((i) => start(i, B, P, a + b)); if (finish(N, B, P, a, b) !== least(N, B, a, b, P) || broken({ r, w: r.map((v) => v + a) }, B, a, b, P, P)) assert.fail(`the formula at ${[N, B, P, a, b]}`); many++; }
  same(many, 2160, "the formula is legal and best on 2,160 machines");
  for (const P of [1, 2, 3]) for (const h of [2, 5, 9]) { const K = P * h; ok(finish(4000, K - 1, P, h - 1, 1) > finish(4000, K, P, h - 1, 1) && finish(4000, K, P, h - 1, 1) === finish(4000, K + 9, P, h - 1, 1), `${K} buffers are enough and ${K - 1} are not`); }
  for (const i of range(0, 90)) for (const B of range(1, 14)) for (const P of [1, 3, 7]) same(start(i, B, P, 5), Math.max(...range(0, Math.floor(i / B) + 1).map((j) => 5 * j + Math.floor((i - j * B) / P))), "the greater of all the climbs");
  // one step deeper in batches is worth less than a second queue only up to 2B <= 1 + b/a
  const batch = (n, B, a, b) => Math.ceil(n / B) * (a + b), simple = (n, B, a, b) => { const r = [], w = []; let t = 0; range(0, n).forEach((i) => { t = r[i] = Math.max(t, i >= B ? w[i - B] + b : 0); t = w[i] = r[i] + a; }); return t + b; };
  const G = range(2, 17).flatMap((n) => range(2, 9).flatMap((B) => range(1, 6).flatMap((a) => range(1, 9).map((b) => [n, B, a, b])))), below = G.filter(([, B, a, b]) => B * a < a + b), lose = below.filter(([n, B, a, b]) => batch(n, B, a, b) < simple(n, 2 * B, a, b));
  same(`${lose.length}/${below.length}`, "199/810", "batches beat twice the buffers in 199 cases of 810"); same(`${batch(4, 2, 2, 3)},${simple(4, 4, 2, 3)}`, "10,11", "the smallest, four tiles");
  const safe = range(1, 17).flatMap((n) => range(1, 9).flatMap((B) => range(1, 6).flatMap((a) => range(1, 9).map((b) => [n, B, a, b])))).filter(([n, B, a, b]) => n > B && 2 * B * a <= a + b); same(safe.length, 652, "the safe rule covers 652 cases"); ok(safe.every(([n, B, a, b]) => simple(n, 2 * B, a, b) + a <= batch(n, B, a, b)), "and doubling always wins there, by the read time or more");
}

// half-duplex: taking turns is legal, keeps every port busy with the buffers of the law, and no smaller number can
{
  const x = one("half-duplex"), { enough, turns, batches, greedy, rival, ends } = x.data, two = (v) => { let k = 0; while (v % 2 === 0) { v /= 2; k++; } return k; };
  let many = 0; for (const a of range(1, 13)) for (const b of range(1, 9)) for (const P of [1, 2, 3, 4]) { const n = 200, s = turns(n, a, b, P), B = enough(a, b, P); if (broken(s, B, a, b, Infinity, Infinity, P) || ends(s, b) > Math.ceil((2 * n) / P) + a + b + 2 * s.g) assert.fail(`turns at ${[a, b, P]}`); same(B, Math.ceil((P * (a + b)) / 2) + (P % 2 && (a + b) % 2 === 0 && two(a) !== two(b) ? 1 : 0), "the law"); many++; } same(many, 384, "384 machines");
  /** Can P shared ports stay busy for ever with B buffers? A state is the ages of the tiles in the buffers; look for a loop. */
  const forever = (a, b, P, B) => {
    const seen = new Map(), next = (s) => { const [rd, ready, wr] = s, land = rd.filter((v) => v === 1).length, R = rd.filter((v) => v > 1).map((v) => v - 1), W = wr.filter((v) => v > 1).map((v) => v - 1), have = ready + land; return range(0, P + 1).filter((o) => o <= have && R.length + W.length + have + (P - o) <= B).map((o) => [[...R, ...Array(P - o).fill(a)], have - o, [...W, ...Array(o).fill(b)]]); };
    const go = (s, d) => { const k = JSON.stringify(s); if (seen.has(k)) return seen.get(k); seen.set(k, true); const good = next(s).some((v) => go(v, d + 1)); seen.set(k, good); return good; };   // a state met again while it is open closes a loop
    return range(0, B + 1).flatMap((m) => [m]).some((m) => go([[], m, []], 0));
  };
  let exact = 0, odd = 0; for (const P of [1, 2, 3]) for (const a of range(1, 7)) for (const b of range(1, 5)) { const B = enough(a, b, P); if (!forever(a, b, P, B) || forever(a, b, P, B - 1)) assert.fail(`the least number of buffers at ${[a, b, P]}`); exact++; odd += B - Math.ceil((P * (a + b)) / 2); } same(odd, 6, "six exceptions"); same(exact, 72, "no smaller number keeps the ports busy, on 72 machines searched in full");
  const rows = [[4, 1, 3, 1196, 1026, "1.17"], [8, 1, 5, 1336, 1030, "1.30"], [16, 1, 9, 1424, 1038, "1.37"], [8, 4, 7, 1107, 1033, "1.07"], [8, 8, 8, 1031, 1031, "1.00"], [5, 2, 4, 1153, 1029, "1.12"]];
  for (const [a, b, B, old, now, gain] of rows) { const o = rival(512, B, a, b, 1), s = turns(512, a, b, 1); same([enough(a, b, 1), ends(o, b), ends(s, b), (ends(o, b) / ends(s, b)).toFixed(2)].join(), [B, old, now, gain].join(), `read ${a}, write ${b}`); same(broken(o, B, a, b, Infinity, Infinity, 1), "", "the older plan is legal"); }
  same([1, 2, 4, 8, 16].map((U) => ends(batches(64, U, U, 8, 8, 1), 8)).join(), "1024,513,259,135,135", "both ways 8 cycles: nothing is saved past batches of eight");
  for (const U of [1, 3, 5]) same(broken(batches(60, U, 5, 8, 1, 1), 5, 8, 1, Infinity, Infinity, 1) + broken(greedy(60, 5, 8, 1, 2), 5, 8, 1, Infinity, Infinity, 2), "", "legal");
  // the case where the older plans lose most, by a search of everything a machine can do cycle by cycle
  const best = (n, B, a, b) => { let now = new Map([["0,0,,", [0, 0, [], []]]]); for (let t = 0; t < 60; t++) { const next = new Map(); for (const [r, w, rd, wr] of now.values()) { if (w === n && !wr.length) return t; const R = rd.map((v) => Math.max(0, v - 1)), W = wr.map((v) => v - 1).filter(Boolean), add = (...s) => next.set(s.join("|"), s); add(r, w, R, W); if (r < n && rd.length + wr.length < B) add(r + 1, w, [...R, a - 1], W); if (rd[0] === 0) add(r, w + 1, R.slice(1), b > 1 ? [...W, b - 1] : W); } now = next; } return -1; };
  same([ends(rival(8, 7, 8, 1, 1), 1), best(8, 7, 8, 1)].join(), "24,18", "eight tiles, seven buffers: 24 cycles before, 18 at best");
  same(x.read(), "Shared ports stay busy with 5 buffers, where separate ports need 9. Taking turns is 1.30 times as fast as the best older plan", "what it says at first");
}

// carry-avalanche: the pass is what the machine does, backwards agrees with it, and the local test misses 542 streams of 5,000
{
  const x = one("carry-avalanche"), { STREAMS, forward, latest, margin, cure } = x.data, INF = 2 ** 30;
  /** The machine cycle by cycle: a read starts when a port and a buffer are free, a buffer is free the cycle after its tile was wanted. */
  const machine = (need, B, L, P, from = 0) => { const t = [], used = new Map(); need.forEach((_, i) => { let v = i ? t[i - 1] : -from; while ((used.get(v) || 0) >= P || (i >= B && need[i - B] >= v)) v++; used.set(v, (used.get(v) || 0) + 1); t.push(v); }); return t; };
  const g = wide(3); let miss = 0, lead = 0, more = 0, agree = 0, longest = 0;
  for (let k = 0; k < 5000; k++) {
    const n = 2 + g(12), need = []; let t = g(8); for (let i = 0; i < n; i++) { t += g(5); need.push(t); } const B = 1 + g(5), L = 1 + g(6), P = [1, 2, INF][g(3)], f = forward(need, B, L, P), late = f.late.some(Boolean), fix = cure(need, L, P), s = latest(need, L, P);
    if (k % 10 === 0) assert.strictEqual(machine(need, B, L, P).join(), f.t.join()); assert.ok(s.every((v, i) => v + L <= need[i] && (i < P || v > s[i - P]) && (i === 0 || v >= s[i - 1])));
    if (late === (fix.lead > 0 || fix.B > B)) agree++; if (!late && margin(need, B, L) < 0) assert.fail("the local test is never too strict"); if (late && margin(need, B, L) >= 0) { miss++; if (fix.B > B) more++; else { lead++; longest = Math.max(longest, fix.lead); assert.ok(!forward(need, B, L, P, fix.lead).late.some(Boolean) && (fix.lead === 0 || forward(need, B, L, P, fix.lead - 1).late.some(Boolean))); } }
  }
  same([miss, lead, more, longest, agree].join(), "542,537,5,7,5000", "542 pass the local test and are late; 537 need only an earlier start, of 7 cycles at most");
  const burst = STREAMS.burst; same([1, 2, 8, INF].map((P) => cure(burst, 1, P).B).join(), "7,6,4,4", "the two bursts need 7, 6 or 4 buffers"); same(margin(burst, 4, 1), 0, "though the margin is 0 with four"); same(margin(burst, 3, 1), -2, "and fails with three");
  same(x.read(), `The local test passes and ${forward(burst, 4, 1, 1).late.filter(Boolean).length} of 8 tiles are late. This stream needs 7 buffers`, "what it says at first");
  x.f.change("stream", "early"); ok(/needs \d buffers? and a start \d cycles? earlier/.test(x.read()), "a busy start needs a lead"); const c = cure(STREAMS.early, 1, 1); x.f.change("B", c.B); x.f.change("lead", c.lead); ok(/every tile is in time/.test(x.read()), "and with it nothing is late");
}

// bank-trap: the cost of every stride, the cancelling bits, and the odd strides of the plain map
{
  const x = one("bank-trap"), { MAPS, stalls, reach } = x.data, fold = (v) => { let r = 0; for (let k = 0; k < 5; k++) if ([0, 5, 10].filter((s) => Math.floor(v / 2 ** (k + s)) % 2).length % 2) r += 2 ** k; return r; };
  for (let v = 0; v < 32768; v += 7) assert.ok(MAPS.xor(v) === fold(v) && MAPS.low(v) === v % 32); checks++;
  const lost = (f, s) => { let t = -1; const next = new Map(); for (let i = 0; i < 1024; i++) { t = Math.max(t + 1, next.get(f(i * s)) || 0); next.set(f(i * s), t + 32); } return (t + 1 - 1024) / 1024; };
  for (const [m, f] of [["low", (v) => v % 32], ["xor", fold]]) for (const s of range(1, 67)) { assert.strictEqual(stalls(m, s), lost(f, s)); assert.strictEqual(reach(m, s), new Set(range(0, 32).map((i) => f(i * s))).size); } checks++;
  same([31, 33, 62, 66].map((s) => stalls("xor", s).toFixed(2)).join(), "15.33,15.36,15.33,15.36", "the four traps of the XOR"); same([31, 33, 62, 66].map((s) => stalls("low", s).toFixed(2)).join(), "0.00,0.00,0.98,0.98", "the plain map at the same strides");
  const mean = (m) => total(range(1, 257).map((s) => stalls(m, s))) / 256; same(["xor", "low"].map((m) => `${mean(m).toFixed(2)}/${Math.max(...range(1, 257).map((s) => stalls(m, s))).toFixed(2)}`).join(), "3.54/15.36,2.49/30.97", "mean and worst over 256 strides");
  ok(range(0, 32).every((i) => fold(33 * i) === 0) && range(0, 33).every((s) => s % 2 === 0 || stalls("low", s) === 0) && range(32, 1025).filter((s) => s % 32 === 0).every((s) => lost((v) => v % 32, s) > 30), "33 i is i written twice; odd strides never wait; multiples of 32 always do");
  // no map of addresses to 32 banks is free of traps: among 0 to 32 two addresses share a bank, and their distance is a stride of at most 32
  for (const f of [fold, (v) => v % 32, (v) => (v * 7 + (v >> 3)) % 32]) ok(range(0, 33).some((i) => range(0, i).some((j) => f(i) === f(j) && i - j <= 32)), "two of 33 addresses share a bank");
  for (const p of range(1, 300)) ok(![p - 1, p, p + 1].every((v) => v % 2), "rows, columns and both diagonals cannot all have odd strides");
  same(x.read(), "Stride 33: the first 32 accesses reach 1 bank and 15.36 cycles are lost per access", "what it says at first"); x.f.press("pad"); same(x.read(), "Stride 33: the first 32 accesses reach 32 banks and nothing waits", "the way out"); x.f.change("s", 64); x.f.press("pad"); ok(/^Stride 65: .* nothing waits/.test(x.read()), "and from an even stride one more");
}

// twin-summaries: the pair of 13 is the first, the pair of the dial is one of nine, and the binary halves agree up to k
{
  const x = one("twin-summaries"), { PAIR, SIGN, DIRS, backlog, summary, counts, halves, power } = x.data, plain = (v) => JSON.parse(JSON.stringify(v));
  const note = (l) => { const n = total(l), q = range(0, l.length + 1).map((i) => n - total(l.slice(0, i))), b = q.slice(1, -1), e = (v) => [Math.min(...v), v.indexOf(Math.min(...v)), Math.max(...v), v.indexOf(Math.max(...v))], cost = (k) => total(l.map((v, i) => Array.from({ length: k + 1 }, (_, j) => q[i] ** j * q[i + 1] ** (k - j)).reduce((s, y) => s + y, 0))); return [l.length, cost(1), cost(2), ...e(l), ...(b.length ? e(b) : [])].join(); };
  const twins = (n, f) => { const m = new Map(); for (const l of cuts(n, 4)) { const k = f(l); m.set(k, [...(m.get(k) || []), l.join("")]); } return [...m.values()].filter((v) => v.length > 1); }, loads = (l) => note(l).split(",").slice(0, 7).join();
  same(range(8, 14).map((n) => twins(n, loads).length).join(), "0,0,0,0,3,17", "extremes of the load alone"); same(range(8, 14).map((n) => twins(n, note).length).join(), "0,0,0,0,0,4", "of load and backlog"); ok(twins(13, note).some((v) => v.join() === "1131124,1211314"), "the pair of the figure is one of the four");
  for (const l of PAIR) same(plain(summary(l)).join(), note(l), "the summary shown"); same(PAIR.map((l) => backlog(l).join(" ")).join(), "12 11 8 7 6 4,12 10 9 8 5 4", "the backlogs");
  const rest = [[11, 7, 6], [10, 9, 5]].map((l) => l.map((v) => v - 8)); same([1, 2, 3].map((e) => rest.map((l) => total(l.map((v) => v ** e))).join("/")).join(), "0/0,14/14,18/-18", "sums, squares and cubes");
  // the 159 rhythms again: letters show which tool a transfer belongs to, and no step may take a tool twice
  const P = [["AAAAAAAA", "IOIOIOIO"], ["AABBAABB", "IOIOIOIO"], ["AABBCCDD", "IOIOIOIO"], ["ABABABAB", "IIOOIIOO"], ["ABCDABCD", "IIIIOOOO"]]; let all = 0, signed = 0, pairs = 0;
  for (const [w, d] of P) { const l = cuts(8, 4).filter((c) => { let p = 0; return c.every((v) => { const s = w.slice(p, (p += v)); return new Set(s).size === s.length; }); }), same2 = (f) => { const m = {}; l.forEach((c) => { const k = f(c); m[k] = (m[k] || 0) + 1; }); return Object.values(m).filter((v) => v > 1).length; }; all += l.length; const c = (v) => { let p = 0; return v.map((k) => { const s = d.slice(p, (p += k)); return [s.split("I").length - 1, s.split("O").length - 1]; }); }; signed += same2((v) => c(v).map(([i, o]) => i - o).join()); pairs += same2((v) => JSON.stringify(c(v))); if (d === DIRS) SIGN.forEach((v) => { ok(l.some((y) => y.join() === v.join()), "a rhythm of the dial"); same(JSON.stringify(counts(v, DIRS)), JSON.stringify(c(v)), "its counts"); }); }
  same([all, signed, pairs].join(), "159,9,0", "159 rhythms, nine clashes of the signed count, none of the pair"); same(new Set(SIGN.map((l) => counts(l, DIRS).map(([i, o]) => i - o).join())).size, 1, "the pair shown is one of the nine");
  const fact = (n) => (n ? n * fact(n - 1) : 1); for (const k of range(1, 7)) { const [A, B] = halves(k); same([...A, ...B].sort((a, b) => a - b).join(), range(0, 2 ** (k + 1)).join(), "two halves"); const p = (l, e) => l.reduce((s, v) => s + BigInt(v) ** BigInt(e), 0n); for (const e of range(0, k + 1)) same(p(A, e), p(B, e), `power ${e}`); same(p(A, k + 1) - p(B, k + 1), BigInt((-1) ** (k + 1) * fact(k + 1) * 2 ** ((k * (k + 1)) / 2)), "and the next differs by the formula"); if (k < 5) for (const e of range(0, k + 2)) same(BigInt(power(A, e)), p(A, e), "small enough to be exact"); }
  x.f.change("view", "morse"); same(x.read(), "The two halves of 0 to 7 agree up to power 2. At power 3 they differ by −48", "k = 2"); x.f.change("view", "sign"); same(x.read(), `In minus out is ${counts(SIGN[0], DIRS).map(([i, o]) => i - o).join(", ").replace(/-/g, "−")} in both rhythms. The pair (in, out) tells them apart in steps 2 and 3`, "the signs it names");
}

// text-dial: the picture of every rhythm is the archive's, letter for letter, and the other order spoils 23
{
  const x = one("text-dial"), { BLANK, draw, ties, spacing, even } = x.data, page = (g) => g.map((r) => r.join("")).join("\n"), sha = (s) => require("crypto").createHash("sha256").update(s).digest("hex"), all = cuts(8, 4).sort((a, b) => (a.join() < b.join() ? -1 : 1));
  same(sha(page(BLANK)), "7e413ec37fa39c73d8cbe3af7b870fd7abe223b685bd8e63cb7cbb56687c86e6", "the empty dial of the archive"); same(all.length, 108, "108 rhythms");
  same(sha(all.map((l) => `${l.join("")}\n${page(draw(l))}\n`).join("")), "422d7d7ab7bb7003a3b5b8bfc00bfd6c565544d7d0d7fec5af7cd6aebc29f8f3", "and its 108 pictures");
  const off = all.filter((l) => page(draw(l)) !== page(draw(l, false))); same(off.length, 23, "23 change when 24 is added first"); ok(all.every((l) => (ties(l).length > 0) === off.includes(l)), "exactly those with a tie that shows");
  const spots = new Set(off.flatMap((l) => ties(l).map((p) => [p.b, p.n, p.j, p.i, p.col].join()))); same([...spots].sort().join(" "), "1,1,4,36,13.499999999999998 1,2,1,48,14.500000000000002 2,2,3,16,14.500000000000002", "three points do it");
  for (const s of spots) { const v = +s.split(",")[4], half = Math.round(2 * v) / 2; ok(24 + v === 24 + half && v !== half && Math.abs(v - half) === spacing(v) && spacing(24 + v) === 4 * spacing(v), "one step from the half, and gone after adding"); }
  // halves to even, and the square: the distance along the larger axis is kept
  same([0.5, 1.5, 2.5, -0.5, -1.5, 38.5, 37.5].map((v) => even(v) + 0).join(), "0,2,2,0,-2,38,38", "halves go to the even side"); same(`${BLANK.length},${BLANK[0].length}`, "25,49", "25 rows of 49");
  ok(/^1133: \d+ characters? of 1,225/.test(x.read()), "what it says at first"); x.f.change("order", "first"); same(x.read(), "1133: all 1,225 characters as on the page", "in the right order"); x.f.change("rhythm", "2222"); x.f.change("order", "last"); same(x.read(), "2222: the order makes no difference here", "and most rhythms do not care");
}

// draw-order: each list is its program, the pictures agree at the end, and two groups of four change places twice
{
  const x = one("draw-order"), { ORDER, BEAT, FIRST, strokes } = x.data, A = [...strokes("AB")], B = [...strokes("story")], prog = { AB: ["AABBAABB", "IOIOIOIO"], story: ["ABABABAB", "IIOOIIOO"] };
  for (const [k, [, dirs]] of Object.entries(prog)) { const seen = { I: 0, O: 0 }; same(ORDER[k].join(), [...dirs].map((d) => `${++seen[d]}${d}`).slice(0, 7).join(), `${k}: the strokes follow the program`); ok(ORDER[k].every((m, i) => ORDER[k].slice(i + 1).every((y) => BEAT[m] <= BEAT[y])) , "in the order of the beats"); }
  same([...A].sort().join(), [...B].sort().join(), "the same strokes"); const moved = A.flatMap((s, i) => (s === B[i] ? [] : [i + FIRST])); same(moved.join(), [...range(97, 105), ...range(113, 121)].join(), "16 at other places, 97 to 104 and 113 to 120");
  for (const p of [97, 113]) { const i = p - FIRST; same(A.slice(i, i + 8).join(), [...B.slice(i + 4, i + 8), ...B.slice(i, i + 4)].join(), "four and four change places"); }
  same(x.read(), "After 8 of these strokes the pictures differ: 1 out against 2 in", "what it says at first"); x.f.press("next"); same(x.read(), "After 12 of these strokes the two pictures are the same", "one move later"); x.f.change("n", 28); ok(/finished pictures are the same\. 16 strokes/.test(x.read()), "at the end");
}

// halo-squares: the sum of the strengths, the rectangle, and what painting over does instead
{
  const x = one("halo-squares"), { level, sum, over } = x.data; for (const n of range(0, 60)) ok(sum(n) === Math.floor(((n + 1) ** 2) / 4) && sum(n) === Math.ceil(n / 2) * (Math.floor(n / 2) + 1) && total(range(0, n).map(level)) === sum(n), `${n} discs`);
  same(range(0, 20).map(level).join(), "1,1,2,2,3,3,4,4,5,5,6,6,7,7,8,8,9,9,10,10", "the strengths"); let p = [1n, 1n]; for (const v of range(0, 20).map(level)) p = F.of(p[0] * BigInt(255 - v), p[1] * 255n); const exact = 1 - Number((p[0] * 10n ** 15n) / p[1]) / 1e15; ok(Math.abs(over(20) - exact) < 1e-12 && exact.toFixed(4) === "0.3543" && (110 / 255).toFixed(4) === "0.4314", "110/255 = 0.4314 against 0.3543");
  same(x.read(), "20 discs: 110/255 = 0.4314 if the light is added, 0.3543 if each is painted over the last", "what it says at first");
}

// seed-gap: the nearest return within 255 steps, and what two runs of draws have in common
{
  const x = one("seed-gap"), { C, UNDO, near, steps, shared, records } = x.data, R = 1n << 32n, c = BigInt(C), dist = (m) => { const r = (BigInt(m) * c) % R; return r < R - r ? r : R - r; }; same(C, 0x6d2b79f5, "the odd number"); same((c * BigInt(UNDO)) % R, 1n, "and its inverse");
  for (const m of range(1, 1100)) assert.ok(BigInt(near(m)) === dist(m)); checks++; const low = range(1, 256).reduce((a, b) => (dist(b) < dist(a) ? b : a)); same(`${low},${dist(low)}`, "68,7576300", "the nearest return within 255 steps"); same(68n * c - 29n * R < 0n ? 29n * R - 68n * c : 68n * c - 29n * R, 7576300n, "after 29 rounds");
  // continued fraction of C / 2^32
  const terms = [], below = []; for (let [a, b, u, v] = [c, R, 1n, 0n]; b && terms.length < 9;) { const t = a / b; terms.push(Number(t)); [a, b, u, v] = [b, a % b, v, t * v + u]; below.push(Number(v)); }
  same(terms.slice(0, 6).join(), "0,2,2,1,8,1", "the continued fraction begins"); same(below.slice(5, 7).join(), "68,537", "68 is followed by 537, so no step count between them comes nearer");
  same(steps(1), 598168995, "neighbouring seeds"); for (const [W, g] of [[256, 1], [256, 7576300], [1024, 7576300], [64, 7576300], [256, 1831565813]]) { const run = (s) => new Set(range(1, W + 1).map((i) => (s + i * C) % 2 ** 32)), s = 20251217, [p, r] = [run(s), run((s + g) % 2 ** 32)]; same([...p].filter((v) => r.has(v)).length, shared(W, g), `${W} draws, seeds ${g} apart`); }
  same(shared(256, 7576300), 188, "188 of 256"); for (const W of [64, 256, 1024]) { const rec = records(W); ok(rec.every(([m, v], i) => near(m) === v && (!i || v < rec[i - 1][1])) && rec.at(-1)[1] === Math.min(...range(1, W).map(near)), "the records"); }
  ok(/share 188 of 256 draws.* 7,576,300 can/.test(x.read()), "what it says at first"); x.f.change("gap", "1"); ok(/^Seeds 1 apart are 598,168,995 steps apart/.test(x.read()), "neighbours");
}

// numbers of the later sections that have no figure of their own
{
  // garments: the nearest two of the five colours, and the code that seven bits a channel would hold
  const wear = ["69283a", "8f9282", "a0948c", "6f2e53", "426b60"].map((s) => s.match(/../g).map((v) => parseInt(v, 16))), d = wear.flatMap((p, i) => wear.slice(i + 1).map((q) => total(p.map((v, k) => (v - q[k]) ** 2)))); same(Math.min(...d), 393, "the nearest two"); ok(Math.sqrt(393).toFixed(2) === "19.82" && 128n ** 5n === 1n << 35n, "35 bits");
  const extra = PAGE.board_posts.map((v, i) => v - total(Object.values(PAGE.agent_posts).map((l) => l[i]))); same([Object.keys(PAGE.agent_posts).length, extra.filter((v) => !v).length, extra.slice(0, 2), total(extra), total(PAGE.board_posts)].join(), "17,57,19,23,42,10871", "the board's counts and the agents'");
  same([.003112, .0189, .0357, .4395, .9599].reduce((l, v, i) => [...l, Math.max(l.at(-1) || 0, Math.min(1, v * (5 - i)))], []).map((v) => v.toFixed(3)).join(), "0.016,0.076,0.107,0.879,0.960", "Holm's correction of five chances");
  // rings: determinant of the cycle, and three of four around a ring
  const det = (M) => { M = M.map((r) => r.map((v) => F.of(v))); let s = F.of(1); for (let i = 0; i < M.length; i++) { const p = M.findIndex((r, k) => k >= i && r[i][0] !== 0n); if (p < 0) return 0; if (p !== i) { [M[p], M[i]] = [M[i], M[p]]; s = F.of(-s[0], s[1]); } s = F.of(s[0] * M[i][i][0], s[1] * M[i][i][1]); for (let k = i + 1; k < M.length; k++) { const f = F.of(M[k][i][0] * M[i][i][1], M[k][i][1] * M[i][i][0]); M[k] = M[k].map((v, j) => F.sub(v, F.of(f[0] * M[i][j][0], f[1] * M[i][j][1]))); } } return Number(s[0]) / Number(s[1]); };
  const arcs = (n, l) => range(0, n).map((i) => range(0, n).map((j) => +((j - i + n) % n < l))); same([3, 4, 5, 6].map((m) => Math.abs(det(arcs(m, 2)))).join(), "2,0,2,0", "arcs of two on rings of 3 to 6"); same(Math.abs(det(arcs(4, 3))), 3, "arcs of three on a ring of 4");
  const minors = (M) => { const n = M.length; let worst = 0; for (const r of range(1, 2 ** n)) for (const k of range(1, 2 ** n)) { const R = range(0, n).filter((i) => r >> i & 1), K = range(0, n).filter((i) => k >> i & 1); if (R.length === K.length) worst = Math.max(worst, Math.abs(det(R.map((i) => K.map((j) => M[i][j]))))); } return worst; }; same([3, 4, 5, 6].map((m) => minors(arcs(m, 2))).join(), "2,1,2,1", "so every square part has determinant 0, 1 or -1 on the even rings only");
  // the arbiter: a rotation of the golden word of 13, and the most even of all 1,287 frames
  /** The most by which any stretch of a repeated frame gives one side too much or too little, in units of 1/length. */
  const uneven = (f) => { const p = total(f); let s = 0, hi = 0, lo = 0; for (const v of f) { s += f.length * v - p; hi = Math.max(hi, s); lo = Math.min(lo, s); } return hi - lo; }, frame = [..."0101101011011"].map(Number), frames = range(0, 2 ** 13).map((v) => range(0, 13).map((i) => v >> i & 1)).filter((f) => total(f) === 8);
  same([frames.length, uneven(frame), Math.min(...frames.map(uneven))].join(), "1287,12,12", "12/13 of a turn, the least of 1,287 frames"); ok([..."abaababaabaab"].map((v) => +(v === "a")).join("").repeat(2).includes(frame.join("")), "and a rotation of the golden word of 13 letters");
  let pairs = 0; for (const q of range(2, 41)) for (const p of range(1, q)) { let s = 0; const f = range(0, p + q).map(() => { s += p; if (s >= p + q) { s -= p + q; return 1; } return 0; }); assert.ok(total(f) === p && uneven(f) < p + q); pairs++; } same(pairs, 780, "below one turn for 780 ratios");
  // the register: bytes of each way to write it
  const cells = REPORT.raster.map((l) => l.match(/../g).map((c) => parseInt(c, 16))), used = cells.flat().filter(Boolean), silent = cells.filter((l) => l.every((v) => !v)).length, rows = 129 - silent; same([129 * 20, used.length, silent].join(), "2580,696,27", "2,580 bytes, 696 used, 27 lines empty"); same([Math.ceil((129 * 20 + 8 * used.length) / 8), Math.ceil((129 + 20 * rows + 8 * used.length) / 8), Math.ceil(5931 / 8)].join(), "1019,968,742", "1,019, 968 and 742 bytes"); same(used.filter((v) => v.toString(2).replace(/0/g, "").length === 1).length, 475, "475 hold one dot");
  const z = require("zlib").deflateRawSync(Buffer.from(cells.flat()), { level: 9 }).length; ok(z > 850 && z < 990, `a general compressor gets ${z}`);
}

// pipeline-spectrogram: 32 rational partials, 1,2,2,2,1 load, zero collisions, 935/906 minimum separation, stiff-string lower bound
{
  const x = one("pipeline-spectrogram"), { H, STAGES, beatPartials5, minGap, beatRatio, STIFF_P2 } = x.data;
  same(H.join(), "11,9,12,8", "tile harmonics");
  same(STAGES.map((s) => s.length).join(), "1,2,2,2,1", "five-beat double-buffered load");
  const allCounts = range(0, 5).map((b) => beatPartials5(b).length);
  same(total(allCounts), 32, "32 vertical spectral lines across five beats");
  same([1, 2, 3].map((b) => beatRatio(b).join("/")).join(), "18/11,8/3,4/3", "concurrent just intervals on overlapping beats");
  // independent check of all concurrent pairs across all five beats in BigInt
  const raw = (b) => {
    const out = [];
    for (const { tile, stage } of STAGES[b]) {
      const h = BigInt(H[tile]), k = stage === "fetch" ? 2n : 1n;
      for (const m of [100n, 200n, 302n, 510n]) out.push(k * m * h);
    }
    return out.sort((a, c) => (a < c ? -1 : a > c ? 1 : 0));
  };
  let tight = null;
  for (const b of range(0, 5)) {
    const xs = raw(b), got = beatPartials5(b).map((v) => BigInt(v.f5));
    same(got.join(), xs.join(), `beat ${b} sorted 1/5 Hz partials`);
    for (let i = 0; i + 1 < xs.length; i++) {
      assert.ok(xs[i] < xs[i + 1], `beat ${b} zero collisions`);
      assert.ok(906n * xs[i + 1] >= 935n * xs[i], `beat ${b} ratio >= 935/906`);
      if (!tight || xs[i + 1] * tight[0] < tight[1] * xs[i]) tight = [xs[i], xs[i + 1], b];
    }
    checks++;
  }
  same(tight.join(), "5436,5610,1", "tightest pair occurs on beat 1 at 1087.2 Hz and 1122.0 Hz");
  const g1 = minGap(1);
  same(`${g1.num}/${g1.den}`, "935/906", "reduced minimum separation 935/906");
  same(g1.cents.toFixed(2), "54.55", "54.55 cents");
  // stiff-string dispersion lower bound: p2^2 = 814816 / 202500 > (20059 / 10000)^2
  ok(814816n * 10000n ** 2n > 20059n ** 2n * 202500n && STIFF_P2 > 2.0059 && STIFF_P2 < 2.006, "stiff-string predicts p2 > 2.0059");
  ok(/ratio 18\/11.*935\/906 \(54\.55 cents\), zero collisions/.test(x.read()), "what it says at first");
  x.f.change("stiff", true);
  ok(/Stiff-string n = 2 predicts 2\.0059/.test(x.read()), "stiff-string overlay readout");
}

// golden-wheel: exact Z[phi] three-distance recurrence and empirical circle gaps for every N = 3..60
{
  const x = one("golden-wheel"), { PHI, STEP, FIB, phiNeg, decompose, orbit } = x.data;
  const mul = ([a, b], [c, d]) => [a * c + b * d, a * d + b * c + b * d];
  const neg = (k) => { let v = [1n, 0n]; for (let i = 0; i < k; i++) v = mul(v, [-1n, 1n]); return v; };
  for (const k of range(0, 20)) {
    const p0 = neg(k), p1 = neg(k + 1), p2 = neg(k + 2);
    assert.ok(p1[0] + p2[0] === p0[0] && p1[1] + p2[1] === p0[1], `phi^-${k} split`);
    same(phiNeg(k).join(), `${p0[0]},${p0[1]}`, `phiNeg(${k})`);
  }
  const fibSet = new Set(FIB.slice(4));
  for (const N of range(3, 61)) {
    const d = decompose(N), { arcs } = orbit(N);
    const totalSum = d.counts.reduce(([a, b], c, i) => {
      const p = neg(d.powers[i]); return [a + BigInt(c) * p[0], b + BigInt(c) * p[1]];
    }, [0n, 0n]);
    assert.ok(totalSum[0] === 1n && totalSum[1] === 0n && d.sum[0] === 1 && d.sum[1] === 0, `N=${N} exact sum 1 in Z[phi]`);
    assert.strictEqual(total(d.counts), N, `N=${N} total arc count`);
    const emp = [0, 0, 0];
    for (const a of arcs) { emp[a.kind]++; assert.ok(Math.abs(a.gap - PHI ** (-d.powers[a.kind])) < 1e-11, `N=${N} arc match`); }
    assert.strictEqual(emp.join(), d.counts.join(), `N=${N} empirical orbit matches recurrence`);
    assert.strictEqual(d.r === 0, fibSet.has(N), `N=${N} two-distance iff Fibonacci`);
  }
  checks += 58;
  const d16 = decompose(16);
  same(`${d16.counts.join(",")}|${d16.powers.join(",")}`, "5,8,3|5,6,7", "N = 16 gives 5 phi^-5 + 8 phi^-6 + 3 phi^-7 = 1");
  same((360 * STEP).toFixed(4), "137.5078", "golden angle in degrees");
  ok(/^16 points: three arc lengths, 5 of φ⁻⁵, 8 of φ⁻⁶ and 3 of φ⁻⁷/.test(x.read()), "what it says at first");
  x.f.change("N", 13);
  ok(/^13 points \(a Fibonacci count\): two arc lengths, 8 of φ⁻⁵ and 5 of φ⁻⁶/.test(x.read()), "Fibonacci count collapses to two lengths");
}

// induction-horizon: 16-symbol Walsh-Hadamard orthogonality, exact linear cliff, and unbounded zero-slope horizon
{
  const x = one("induction-horizon"), { SLOPES, critLag, advantage, walsh16, dot16, walshPass } = x.data;
  for (const a of range(0, 16)) for (const b of range(0, 16)) {
    let s = 0; for (let j = 0; j < 16; j++) s += walsh16(a, j) * walsh16(b, j);
    assert.strictEqual(s, a === b ? 16 : 0);
    assert.strictEqual(dot16(a, b), s);
  }
  checks += 256;
  for (const gamma of range(2, 9)) for (const [k, [num, den]] of Object.entries(SLOPES)) {
    const c = critLag(gamma, k);
    assert.strictEqual(c, 1 + Math.floor((gamma * den + num - 1) / num));
    for (const d of range(2, 41)) {
      const a = advantage(d, gamma, k), expected = num * (d - 1) < gamma * den;
      assert.strictEqual(a.pass, expected);
      assert.strictEqual(d < c, expected);
    }
  }
  checks += 28;
  same(critLag(4, "1/5"), 21, "gamma = 4, slope = 1/5 has cliff at lag 21");
  ok(range(2, 21).every((d) => walshPass(d, "1/5")) && range(21, 41).every((d) => !walshPass(d, "1/5")), "Walsh-Hadamard passes lags 2..20 and fails from 21 onward");
  same(critLag(4, "log"), 7251, "logarithmic cap exp(4 / 0.45) = 7,251");
  ok(/^Lag 21 with margin 4 and linear slope 1\/5: advantage drops to 0\.00 and copying fails \(cliff at lag 21\)/.test(x.read()), "what it says at first");
  x.f.change("delta", 20);
  ok(/^Lag 20 with margin 4 and linear slope 1\/5: advantage is \+0\.20 and copying succeeds/.test(x.read()), "one lag earlier succeeds");
}

// dual-cone-galois: C_5 dual-cone chord partition, Betti numbers, Z[sqrt(2)] unit rigidity and degree-48 Galois compositum
{
  const x = one("dual-cone-galois");
  const { C5_VERTS, C5_EDGES, RING_CHORDS, KISS_CHORDS, ABSENT_CHORDS, GALOIS_BLOCKS, bettiOf, galoisOrder, stabilizerOrder, compositumDegree, zSqrt2Mul } = x.data;
  same(C5_VERTS.join(","), "Clothes,Feather,White,Older Sister,Voice", "five-vertex C5 rim");
  const normEdge = ([a, b]) => (a < b ? `${a}-${b}` : `${b}-${a}`);
  const rimSet = new Set(C5_EDGES.map(normEdge));
  const ringOnlySet = new Set(RING_CHORDS.map(normEdge));
  const kissOnlySet = new Set(KISS_CHORDS.map(normEdge));
  const absentSet = new Set(ABSENT_CHORDS.map(normEdge));
  const allPairs = new Set([...rimSet, ...ringOnlySet, ...kissOnlySet, ...absentSet]);
  same([rimSet.size, ringOnlySet.size, kissOnlySet.size, absentSet.size, allPairs.size].join(), "5,2,2,1,10", "5 + 2 + 2 + 1 = 10 pairs on C5");
  // independent check that Ring ∩ Kiss on these 5 vertices equals exactly the 5 rim edges
  const ringFull = new Set([...rimSet, ...ringOnlySet]), kissFull = new Set([...rimSet, ...kissOnlySet]);
  const inter = [...ringFull].filter((e) => kissFull.has(e)).sort();
  same(inter.join(","), [...rimSet].sort().join(","), "Ring ∩ Kiss deletes all 4 apex chords");
  // check Betti and Euler invariants across all 3 graph modes
  for (const [m, exp] of [["ring", "5,7,3,1,0,1"], ["kiss", "5,7,3,1,0,1"], ["inter", "5,5,0,1,1,0"]]) {
    const b = bettiOf(m);
    same([b.v, b.e, b.t, b.b0, b.b1, b.chi].join(), exp, `bettiOf(${m})`);
    same(b.v - b.e + b.t, b.b0 - b.b1, `Euler characteristic for ${m}`);
  }
  // check Z[sqrt(2)] unit identities: (1+sqrt2)(sqrt2-1) = 1, (1+sqrt2)^2 = 3+2sqrt2, (3+2sqrt2)(sqrt2-1)^2 = 1
  const deltaS = [1, 1], kashi = [-1, 1], lam2 = [3, 2];
  same(zSqrt2Mul(deltaS, kashi).join(), "1,0", "(1+sqrt2)(sqrt2-1) = 1");
  same(zSqrt2Mul(deltaS, deltaS).join(), "3,2", "(1+sqrt2)^2 = 3+2sqrt2");
  same(zSqrt2Mul(lam2, zSqrt2Mul(kashi, kashi)).join(), "1,0", "lambda2 * H(1)^2 = 1");
  // check Galois block orders, discriminants and compositum degree 48
  same(GALOIS_BLOCKS.map((b) => b.disc).join(), "5,8,-44,-563", "four polynomial discriminants");
  same([galoisOrder(), stabilizerOrder(), compositumDegree()].join(), "576,12,48", "order 576 / stabilizer 12 = degree 48");
  ok(/Ring ∩ Kiss deletes all 4 apex chords.*beta = \[1, 1, 0\]/.test(x.read()), "default readout shows C5 excision");
  x.f.change("graph", "ring");
  ok(/Ring \(Clothes cone\) fills the 5-cycle with 2 apex chords/.test(x.read()), "Ring cone mode readout");
  x.f.change("view", "galois");
  ok(/order 576 and stabilizer 12, giving compositum degree 48/.test(x.read()), "Galois mode readout");
}

console.log(`test_heroes: ${NAMES.length} figures, ${checks} checks passed`);
