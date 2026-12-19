/* math0 · geometry.js — polytopes, polyhedra, L-systems, seeded sigils. No dependencies. */
(function (G) {
  "use strict";
  const PHI = (1 + Math.sqrt(5)) / 2;

  // ------------------------------------------------------------------ seeded randomness
  G.hash = function (str) {
    let h = 2166136261 >>> 0;
    for (let i = 0; i < str.length; i++) { h ^= str.charCodeAt(i); h = Math.imul(h, 16777619); }
    return h >>> 0;
  };
  G.rng = function (seed) {
    let a = seed >>> 0;
    return function () {
      a = (a + 0x6d2b79f5) >>> 0;
      let t = a;
      t = Math.imul(t ^ (t >>> 15), t | 1);
      t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
      return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
    };
  };
  const gcd = (a, b) => (b ? gcd(b, a % b) : Math.abs(a));
  G.gcd = gcd;

  // ------------------------------------------------------------------ permutations & signs
  function permutations(arr) {
    if (arr.length <= 1) return [arr.slice()];
    const out = [];
    arr.forEach((x, i) => {
      const rest = arr.slice(0, i).concat(arr.slice(i + 1));
      permutations(rest).forEach((p) => out.push([x].concat(p)));
    });
    return out;
  }
  function parity(idx) { // parity of a permutation of 0..n-1
    let p = 0;
    for (let i = 0; i < idx.length; i++) for (let j = i + 1; j < idx.length; j++) if (idx[i] > idx[j]) p ^= 1;
    return p;
  }
  function permsOf(v, mode) {
    const idx = v.map((_, i) => i);
    let ps = permutations(idx);
    if (mode === "even") ps = ps.filter((p) => parity(p) === 0);
    if (mode === "none") ps = [idx];
    return ps.map((p) => p.map((i) => v[i]));
  }
  function signsOf(v, mode) {
    const nz = v.map((x, i) => (Math.abs(x) > 1e-12 ? i : -1)).filter((i) => i >= 0);
    const out = [];
    for (let m = 0; m < 1 << nz.length; m++) {
      let minus = 0;
      const w = v.slice();
      nz.forEach((i, b) => { if (m & (1 << b)) { w[i] = -w[i]; minus++; } });
      if (mode === "even" && minus % 2) continue;
      out.push(w);
    }
    return out;
  }
  function build(specs) {
    const seen = new Map();
    specs.forEach(([v, pm, sm]) => {
      permsOf(v, pm).forEach((p) => signsOf(p, sm || "all").forEach((w) => {
        const key = w.map((x) => x.toFixed(5)).join(",");
        if (!seen.has(key)) seen.set(key, w);
      }));
    });
    const V = Array.from(seen.values());
    return { V, E: edgesByMinDistance(V) };
  }
  function edgesByMinDistance(V) {
    let min = Infinity;
    const d2 = (a, b) => a.reduce((s, x, i) => s + (x - b[i]) * (x - b[i]), 0);
    for (let i = 0; i < V.length; i++) for (let j = i + 1; j < V.length; j++) min = Math.min(min, d2(V[i], V[j]));
    const E = [];
    for (let i = 0; i < V.length; i++) for (let j = i + 1; j < V.length; j++) if (d2(V[i], V[j]) < min * 1.001) E.push([i, j]);
    return E;
  }
  function normalize(P) {
    const r = Math.max(...P.V.map((v) => Math.hypot(...v)));
    P.V = P.V.map((v) => v.map((x) => x / r));
    return P;
  }

  // ------------------------------------------------------------------ 4D regular polytopes
  G.polytopes4 = [
    { name: "600-cell", schlafli: "{3,3,5}", group: "H₄ · |W| = 14400",
      make: () => build([[[1, 0, 0, 0], "all"], [[0.5, 0.5, 0.5, 0.5], "none"], [[PHI / 2, 0.5, 1 / (2 * PHI), 0], "even"]]) },
    { name: "tesseract", schlafli: "{4,3,3}", group: "B₄ · |W| = 384", make: () => build([[[1, 1, 1, 1], "none"]]) },
    { name: "24-cell", schlafli: "{3,4,3}", group: "F₄ · |W| = 1152", make: () => build([[[1, 1, 0, 0], "all"]]) },
    { name: "16-cell", schlafli: "{3,3,4}", group: "B₄ · |W| = 384", make: () => build([[[1, 0, 0, 0], "all"]]) },
  ].map((p) => { const P = normalize(p.make()); return Object.assign(p, P); });

  // ------------------------------------------------------------------ 3D uniform polyhedra
  const S2 = Math.SQRT2;
  G.polyhedra = [
    { name: "truncated icosahedron", conf: "5.6.6", spec: [[[0, 1, 3 * PHI], "even"], [[1, 2 + PHI, 2 * PHI], "even"], [[PHI, 2, PHI ** 3], "even"]] },
    { name: "dodecahedron", conf: "{5,3}", spec: [[[1, 1, 1], "none"], [[0, 1 / PHI, PHI], "even"]] },
    { name: "icosidodecahedron", conf: "3.5.3.5", spec: [[[0, 0, PHI], "even"], [[0.5, PHI / 2, PHI * PHI / 2], "even"]] },
    { name: "rhombicuboctahedron", conf: "3.4.4.4", spec: [[[1, 1, 1 + S2], "all"]] },
    { name: "truncated octahedron", conf: "4.6.6", spec: [[[0, 1, 2], "all"]] },
    { name: "icosahedron", conf: "{3,5}", spec: [[[0, 1, PHI], "even"]] },
    { name: "cuboctahedron", conf: "3.4.3.4", spec: [[[1, 1, 0], "all"]] },
    { name: "truncated cube", conf: "3.8.8", spec: [[[S2 - 1, 1, 1], "all"]] },
    { name: "truncated tetrahedron", conf: "3.6.6", spec: [[[3, 1, 1], "all", "even"]] },
    { name: "octahedron", conf: "{3,4}", spec: [[[1, 0, 0], "all"]] },
    { name: "cube", conf: "{4,3}", spec: [[[1, 1, 1], "none"]] },
    { name: "tetrahedron", conf: "{3,3}", spec: [[[1, 1, 1], "none", "even"]] },
  ].map((p) => Object.assign(p, normalize(build(p.spec))));

  // ------------------------------------------------------------------ rotations & projection
  G.rot4 = function (v, a, b, c) { // XW, YZ, XY planes
    let [x, y, z, w] = v;
    let ca = Math.cos(a), sa = Math.sin(a);
    [x, w] = [ca * x - sa * w, sa * x + ca * w];
    let cb = Math.cos(b), sb = Math.sin(b);
    [y, z] = [cb * y - sb * z, sb * y + cb * z];
    let cc = Math.cos(c), sc = Math.sin(c);
    [x, y] = [cc * x - sc * y, sc * x + cc * y];
    return [x, y, z, w];
  };
  G.rot3 = function (v, a, b) {
    let [x, y, z] = v;
    let ca = Math.cos(a), sa = Math.sin(a);
    [x, z] = [ca * x - sa * z, sa * x + ca * z];
    let cb = Math.cos(b), sb = Math.sin(b);
    [y, z] = [cb * y - sb * z, sb * y + cb * z];
    return [x, y, z];
  };

  // ------------------------------------------------------------------ L-systems
  const LSYS = {
    koch: { axiom: "F", rules: { F: "F+F--F+F" }, angle: 60, n: 4, copies: 3, gap: 0,
      label: "Koch curve", tex: "\\dim_H = \\log 4/\\log 3 \\approx 1.2619" },
    hilbert: { axiom: "A", rules: { A: "+BF-AFA-FB+", B: "-AF+BFB+FA-" }, angle: 90, n: 4, copies: 8, gap: 1,
      label: "Hilbert curve H₄", tex: "H:[0,1]\\twoheadrightarrow[0,1]^2" },
    arrowhead: { axiom: "A", rules: { A: "B-A-B", B: "A+B+A" }, angle: 60, n: 6, copies: 4, gap: 0, draw: "AB",
      label: "Sierpiński arrowhead", tex: "\\dim_H = \\log 3/\\log 2 \\approx 1.585" },
    levy: { axiom: "F", rules: { F: "+F--F+" }, angle: 45, n: 10, copies: 5, gap: 0,
      label: "Lévy C curve", tex: "\\dim_H = 2" },
    dragon: { axiom: "FX", rules: { X: "X+YF+", Y: "-FX-Y" }, angle: 90, n: 11, copies: 3, gap: 0,
      label: "Heighway dragon", tex: "\\dim_H \\partial D \\approx 1.5236" },
    gosper: { axiom: "A", rules: { A: "A-B--B+A++AA+B-", B: "+A-BB--B-A++A+B" }, angle: 60, n: 3, copies: 6, gap: 0, draw: "AB",
      label: "Gosper flowsnake", tex: "\\dim_H \\partial G = 2\\log 3/\\log 7 \\approx 1.1292" },
  };
  G.lsystems = LSYS;
  G.lcurve = function (name) {
    const L = LSYS[name];
    let s = L.axiom;
    for (let i = 0; i < L.n; i++) s = s.replace(/./g, (c) => L.rules[c] || c);
    let x = 0, y = 0, h = 0;
    const da = (L.angle * Math.PI) / 180;
    const pts = [[0, 0]], draw = L.draw || "F";
    for (const c of s) {
      if (draw.includes(c)) {
        x += Math.cos(h); y += Math.sin(h); pts.push([x, y]);
      } else if (c === "+") h += da;
      else if (c === "-") h -= da;
    }
    // rotate so that start -> end points along +x, then chain copies
    const [ex, ey] = pts[pts.length - 1];
    const ang = -Math.atan2(ey, ex), len = Math.hypot(ex, ey);
    const ca = Math.cos(ang), sa = Math.sin(ang);
    const tile = pts.map(([px, py]) => [ca * px - sa * py, -(sa * px + ca * py)]);
    const out = [];
    for (let k = 0; k < L.copies; k++) {
      const off = k * (len + L.gap);
      tile.forEach(([px, py]) => out.push([px + off, py]));
    }
    return out;
  };
  G.pathFrom = function (pts, close) {
    let d = "";
    for (let i = 0; i < pts.length; i++) d += (i ? "L" : "M") + pts[i][0].toFixed(2) + " " + pts[i][1].toFixed(2);
    return d + (close ? "Z" : "");
  };
  G.bounds = function (pts) {
    let a = Infinity, b = Infinity, c = -Infinity, d = -Infinity;
    pts.forEach(([x, y]) => { a = Math.min(a, x); b = Math.min(b, y); c = Math.max(c, x); d = Math.max(d, y); });
    return [a, b, c - a, d - b];
  };

  // ------------------------------------------------------------------ sigils for result cards
  function fit(pts) {
    const r = Math.max(...pts.map(([x, y]) => Math.hypot(x, y))) || 1;
    return pts.map(([x, y]) => [(x / r) * 46 + 50, (y / r) * 46 + 50]);
  }
  G.sigil = function (seed, cls) {
    const R = G.rng(seed);
    const pick = (a, b) => a + Math.floor(R() * (b - a + 1));
    let pts = [], label = "";
    if (cls === "new") { // hypotrochoid
      let Rr = pick(5, 13), r = pick(2, Rr - 1);
      while (gcd(Rr, r) === Rr || r === Rr || 2 * r === Rr) r = pick(2, Rr - 1);
      const d = r * (0.5 + R() * 1.1), g = gcd(Rr, r), turns = r / g, N = Math.min(900, 160 * turns);
      for (let i = 0; i <= N; i++) {
        const t = (i / N) * 2 * Math.PI * turns, k = (Rr - r) / r;
        pts.push([(Rr - r) * Math.cos(t) + d * Math.cos(k * t), (Rr - r) * Math.sin(t) - d * Math.sin(k * t)]);
      }
      label = `hypotrochoid R=${Rr}, r=${r}, d=${d.toFixed(2)}`;
    } else if (cls === "first") { // rose r = cos(kθ), k = n/d
      let n = pick(2, 9), d = pick(1, 7);
      while (gcd(n, d) !== 1) d = pick(1, 7);
      const per = (n * d) % 2 ? Math.PI * d : 2 * Math.PI * d, N = 480;
      for (let i = 0; i <= N; i++) { const t = (i / N) * per, r = Math.cos((n / d) * t); pts.push([r * Math.cos(t), r * Math.sin(t)]); }
      label = `rose r = cos(${n}θ/${d})`;
    } else if (cls === "independent") { // Lissajous
      let a = pick(1, 9), b = pick(1, 9);
      while (a === b || gcd(a, b) !== 1) b = pick(1, 9);
      const del = R() * Math.PI, N = 520;
      for (let i = 0; i <= N; i++) { const t = (i / N) * 2 * Math.PI; pts.push([Math.sin(a * t + del), Math.sin(b * t)]); }
      label = `Lissajous (${a}:${b})`;
    } else { // misformalization: a Möbius strip, the surface whose two sides are one
      const tilt = 0.5 + R() * 0.6, spin = R() * Math.PI * 2, segs = [];
      const P = (u, v) => {
        const x = (1 + (v / 2) * Math.cos(u / 2)) * Math.cos(u + spin);
        const y = (1 + (v / 2) * Math.cos(u / 2)) * Math.sin(u + spin);
        const z = (v / 2) * Math.sin(u / 2);
        return [x, y * Math.cos(tilt) - z * Math.sin(tilt)];
      };
      for (let k = 0; k < 36; k++) { const u = (k / 36) * 2 * Math.PI; segs.push([P(u, -1), P(u, 1)]); }
      const edge = [];
      for (let i = 0; i <= 240; i++) edge.push(P((i / 240) * 4 * Math.PI, 1));
      const all = fit(segs.flat().concat(edge));
      const rs = all.slice(0, segs.length * 2), es = all.slice(segs.length * 2);
      let d = "";
      for (let i = 0; i < rs.length; i += 2) d += `M${rs[i][0].toFixed(1)} ${rs[i][1].toFixed(1)}L${rs[i + 1][0].toFixed(1)} ${rs[i + 1][1].toFixed(1)}`;
      return { d: d + G.pathFrom(es), label: "Möbius strip: one side, two readings" };
    }
    return { d: G.pathFrom(fit(pts)), label };
  };
})((window.M0G = {}));
