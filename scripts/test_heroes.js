#!/usr/bin/env node
/* Checks what the blog figures (site/js/heroes/) claim, by running them without a browser.
   Run from the repository root:  node scripts/test_heroes.js   (no packages, no network) */
"use strict";
const fs = require("fs"), path = require("path"), vm = require("vm"), assert = require("assert");
const DIR = path.join(__dirname, "..", "site", "js");

/** Load the frame and one figure with a stand-in page; returns the figure, its buttons and what it wrote. */
function load(name) {
  const out = { text: [], read: "", picks: null };
  const quiet = new Proxy({}, { get: (_, k) => (k === "fillText" ? (s) => out.text.push(s) : k === "createLinearGradient" ? () => ({ addColorStop() {} }) : () => {}), set: () => true });
  const window = { matchMedia: () => ({ matches: false }) };
  const box = vm.createContext({ window, Math, Array, Map, Object, Number, String });
  const run = (f) => vm.runInContext(fs.readFileSync(path.join(DIR, f), "utf8"), box, { filename: f });
  run("heroes.js");
  box.M0H = window.M0H;
  const ui = { yaw: 0, pitch: 0, read: (s) => { out.read = s; }, restart() {}, choice: (label, names, pick) => { out.picks = pick; return () => {}; } };
  box.M0H.add = (make) => { out.hero = make(ui); };
  run(`heroes/${name}.js`);
  out.at = (t, dt = 0) => { out.text = []; out.hero.frame(quiet, 1200, 500, t, dt); return out; };
  out.M0H = box.M0H;
  return out;
}
let checks = 0;
const ok = (v, what) => { assert.ok(v, what); checks++; };

// blow-up: at every one of the moves of two full turns the picture has exactly 49 edges inside a side
for (const [i, n] of [[0, 7], [1, 9], [2, 11]]) {
  const f = load("blow-up");
  f.picks(i);
  for (let k = 0; k < 2 * n * 7; k++) ok(f.at((k + 0.5) / 3).read === `${7 * n} vertices, ${49 * n} edges. Deleted: 49 = ${7 * n}²/${n * n}`, `C${n}, move ${k}: ${f.read}`);
  ok((7 * n) ** 2 === 49 * n * n, "the bound is met with equality");
}

// tesseract: each fibre is union-closed, takes in both 3-sets and is tight; a period is level at the constant
{
  const f = load("tesseract"), weigh = [[[31, 31, 24, 24], 54], [[41, 25, 25, 25, 25], 69]], sizes = ["10 7 7 10 7 7 7", "6 6 23 6 6"];
  f.M0H.cases.forEach(({ d, top, all, period, sets }, q) => {
    ok(period.map((g) => g.length).join(" ") === sizes[q], "fibre sizes");
    const has = (g, x) => g.filter((m) => m & (1 << x)).length, points = [...Array(d).keys()];
    for (const g of period) {
      const s = new Set(g);
      ok(s.size === g.length && g.every((a) => a < 1 << d && g.every((b) => s.has(a | b)) && sets.every((b) => s.has(a | b))), "closed");
      ok(points.reduce((sum, x) => sum + weigh[q][0][x] * has(g, x), 0) === weigh[q][1] * g.length, "tight");
    }
    const every = period.flat();
    ok(every.length === all && points.every((x) => has(every, x) === top), "a period is level");
    f.picks(q);
    let end = null;
    for (let t = 0; t < 40 && !end; t += 0.1) if (f.at(t).read.startsWith("Full period")) end = f.text.slice();
    ok(end && f.read === `Full period: ${all} members, and every point is in exactly ${top} of them`, "the last frame says so");
    ok(end.includes(`${top}/${all}`), "the line is labelled");
  });
}

// audit: each graph has the stated size and odd girth, its cut costs what is shown, and no cut costs less
{
  const f = load("audit"), want = [[22, 44, 11, 4], [20, 30, 11, 2], [22, 33, 11, 2], [44, 66, 11, 4], [33, 66, 11, 4], [24, 24, 11, 2]];
  f.M0H.graphs.forEach((g, q) => {
    const n = g.at.length, near = Array.from({ length: n }, () => new Set());
    g.edges.forEach(([a, b]) => { near[a].add(b); near[b].add(a); });
    ok(n === want[q][0] && g.cut.length === n && g.edges.length === want[q][1], `${g.name}: size`);
    ok(near.reduce((s, x) => s + x.size, 0) === 2 * g.edges.length && g.edges.every(([a, b]) => a !== b), `${g.name}: simple`);
    const w = g.walk;
    ok(w.length - 1 === want[q][2] && w[0] === w[w.length - 1] && new Set(w).size === w.length - 1 && w.slice(1).every((x, i) => near[x].has(w[i])), `${g.name}: odd cycle`);
    // no shorter odd closed walk: spread from each vertex by parity
    let walks = near.map((_, v) => new Set([v]));
    for (let k = 1; k < want[q][2]; k++) { walks = walks.map((s) => new Set([...s].flatMap((x) => [...near[x]]))); ok(k % 2 === 0 || walks.every((s, v) => !s.has(v)), `${g.name}: closed walk of length ${k}`); }
    const cost = g.edges.filter(([a, b]) => g.cut[a] === g.cut[b]).length;
    ok(cost === want[q][3] && cost === g.gone && 121 * cost <= n * n, `${g.name}: cost`);
    const order = [], side = Array(n).fill(-1);
    while (order.length < n) order.push([...Array(n).keys()].filter((v) => !order.includes(v)).sort((a, b) => order.filter((x) => near[b].has(x)).length - order.filter((x) => near[a].has(x)).length)[0]);
    const cheaper = (i, spent) => {
      if (spent >= cost) return false;
      if (i === n) return true;
      const v = order[i];
      for (const s of i ? [0, 1] : [0]) { side[v] = s; if (cheaper(i + 1, spent + [...near[v]].filter((x) => side[x] === s).length)) return true; side[v] = -1; }
      return false;
    };
    ok(!cheaper(0, 0), `${g.name}: a smaller deletion exists`);
  });
}

// traps: keeping solved blocks finishes; the text the figure shows is consistent with that
{
  const f = load("traps");
  f.at(0);
  let t = 0;
  while (t < 120 && !f.read.startsWith("All 16")) f.at((t += 0.05), 0.05);
  ok(/^All 16 blocks solved after [\d,]+ evaluations/.test(f.read), "the search that keeps blocks finishes");
  ok(f.text.includes("16 of 16 solved now, 16 at best"), "and shows it");
}
console.log(`test_heroes: ${checks} checks passed`);
