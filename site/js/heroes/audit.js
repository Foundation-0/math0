/* Post 4. Six of the graphs the blind audit ran against the k = 5 proof. First a shortest odd cycle is
   traced, found here by breadth-first search. Then the vertices split into the two sides of a best cut and
   the edges inside a side, which have to go, turn red. The cuts are stored below; scripts/test_heroes.js
   checks that each is valid and that no smaller deletion exists. The last graph is not one of the test cases:
   it is C₁₁ with every edge doubled, the multigraph for which the bound fails. */
{
  const { TAU } = M0H, cos = Math.cos, sin = Math.sin;
  const cycle = (n, o = 0) => Array.from({ length: n }, (_, i) => [o + i, o + ((i + 1) % n)]);
  const petersen = (n, k) => [...cycle(n), ...Array.from({ length: n }, (_, i) => [i, i + n]), ...Array.from({ length: n }, (_, i) => [i + n, n + ((i + k) % n)])];
  const ring = (n, r, y, z = 0) => Array.from({ length: n }, (_, i) => [r * cos((i / n) * TAU), y, r * sin((i / n) * TAU) + z]);
  const GRAPHS = [
    { id: "blow-up", tab: "C₁₁ blown up", name: "Blow-up of C₁₁, two copies of each vertex", cut: "0000110011001100110011",
      edges: Array.from({ length: 44 }, (_, i) => [2 * (i >> 2) + (i & 1), (2 * ((i >> 2) + 1) + ((i >> 1) & 1)) % 22]),
      at: Array.from({ length: 22 }, (_, i) => [cos(((i >> 1) / 11) * TAU), i & 1 ? 0.24 : -0.24, sin(((i >> 1) / 11) * TAU)]) },
    { id: "mobius", tab: "Möbius ladder", name: "Möbius ladder on 20 vertices", cut: "00101010101101010101", edges: [...cycle(20), ...Array.from({ length: 10 }, (_, i) => [i, i + 10])],
      at: Array.from({ length: 20 }, (_, i) => { const u = (i / 10) * TAU, v = 0.42; return [(0.92 + v * cos(u / 2)) * cos(u), v * sin(u / 2), (0.92 + v * cos(u / 2)) * sin(u)]; }) },
    { id: "gp11", tab: "GP(11,1)", name: "Generalised Petersen graph GP(11,1), a prism", cut: "0010101010111010101010", edges: petersen(11, 1), at: [...ring(11, 1.05, 0.34), ...ring(11, 0.8, -0.34)] },
    { id: "gp22", tab: "GP(22,10)", name: "Generalised Petersen graph GP(22,10)", cut: "00101010101001010101011101010101011010101010", edges: petersen(22, 10), at: [...ring(22, 1.12, -0.16), ...ring(22, 0.74, 0.3)] },
    { id: "cayley", tab: "Cayley graph", name: "Cayley graph on ℤ₃₃ with steps ±1 and ±3", cut: "001010101010101010101010101010101", edges: [...cycle(33), ...Array.from({ length: 33 }, (_, i) => [i, (i + 3) % 33])],
      at: Array.from({ length: 33 }, (_, i) => { const u = (i / 33) * TAU, v = (i / 3) * TAU; return [(0.9 + 0.36 * cos(v)) * cos(u), 0.36 * sin(v), (0.9 + 0.36 * cos(v)) * sin(u)]; }) },
    { id: "pair", tab: "C₁₁ + C₁₃", name: "Two separate cycles, C₁₁ and C₁₃", cut: "001010101010010101010101", edges: [...cycle(11), ...cycle(13, 11)],
      at: [...ring(11, 0.72, 0).map(([x, y, z]) => [x - 0.38, y, z]), ...ring(13, 0.72, 0).map(([x, , z]) => [x + 0.38, z, 0])] },
    { id: "doubled", tab: "Edges doubled", name: "C₁₁ with every edge doubled, not a simple graph", cut: "00101010101", multi: true, edges: [...cycle(11), ...cycle(11)], at: ring(11, 1, 0) },
  ];
  // a shortest odd cycle: the shortest walk from (v, even) back to (v, odd)
  function shortestOdd(n, edges) {
    const near = Array.from({ length: n }, () => []);
    edges.forEach(([a, b]) => { near[a].push(b); near[b].push(a); });
    let best = null;
    for (let v = 0; v < n; v++) {
      const from = Array(2 * n).fill(-1), queue = [v];
      from[v] = v;
      for (let q = 0; q < queue.length && from[v + n] < 0; q++) {
        const x = queue[q], odd = x >= n ? 0 : n;
        for (const y of near[x % n]) if (from[y + odd] < 0) { from[y + odd] = x; queue.push(y + odd); }
      }
      if (from[v + n] < 0) continue;
      const walk = [v];
      for (let x = v + n; x !== v; x = from[x]) walk.push(from[x] % n);
      if (!best || walk.length < best.length) best = walk;
    }
    return best;
  }
  GRAPHS.forEach((g) => { g.walk = shortestOdd(g.at.length, g.edges); g.bad = g.edges.map(([a, b]) => g.cut[a] === g.cut[b]); g.gone = g.bad.filter(Boolean).length; });
  const TURN = 9, CASES = 6;   // the tour goes through the six test cases

  M0H.figure("audit", {
    shape: [1.8, 1.02],
    controls: { graph: { type: "choice", label: "Test graph", options: [["tour", "All six in turn"], ...GRAPHS.map((g) => [g.id, g.tab])], value: "tour" } },
    data: { GRAPHS },
    make(ui) {
      "use strict";
      const { GOLD, CYAN, VIOLET, RED, rgba, mix, ease, line, dot } = M0H;

      return {
        still: 7.5, turns: true, moves: true,
        /** Three stops for each graph: bare, the odd cycle traced, the best cut. */
        step(t) {
          const lap = Math.floor(t / TURN) * TURN, s = t - lap;
          return s < 3.9 ? lap + 4 : s < 7.4 ? lap + 7.5 : lap + TURN + 4;
        },
        frame(c, w, h, t) {
          const tour = ui.v.graph === "tour", at = tour ? Math.floor(t / TURN) % CASES : GRAPHS.findIndex((g) => g.id === ui.v.graph), s = t % TURN;
          const g = GRAPHS[at], n = g.at.length, fade = Math.min(ease(s / 0.5), tour ? ease((TURN - s) / 0.4) : 1);
          const size = Math.min(w * 0.35, h * 0.49), see = M0H.view(w, h * 0.92, size, t * 0.22 + ui.yaw, 0.55 + ui.pitch, 3.8), P = g.at.map(see);
          const drawn = ease((s - 0.6) / 3) * (g.walk.length - 1), split = ease((s - 4.4) / 0.9), loop = 1 - split * 0.72;
          const pair = (a, b, i) => {   // the two copies of a doubled edge lie side by side
            if (!g.multi) return [P[a], P[b]];
            const dx = P[b][0] - P[a][0], dy = P[b][1] - P[a][1], q = (i < g.edges.length / 2 ? 5 : -5) / (Math.hypot(dx, dy) || 1);
            return [[P[a][0] - dy * q, P[a][1] + dx * q], [P[b][0] - dy * q, P[b][1] + dx * q]];
          };
          c.globalAlpha = fade; c.globalCompositeOperation = "lighter";
          g.edges.forEach(([a, b], i) => {
            const near = (P[a][2] + P[b][2]) / 2, red = g.bad[i] ? split : 0, [p, q] = pair(a, b, i);
            c.lineWidth = 1.5; c.strokeStyle = `rgba(170,165,255,${Math.max(0.16, 0.75 * near - 0.3) * (1 - red)})`; line(c, p, q);
            if (red) { c.setLineDash([7, 6]); c.lineWidth = 2.6; c.strokeStyle = rgba(RED, red); line(c, p, q); c.setLineDash([]); c.lineWidth = 11; c.strokeStyle = rgba(RED, 0.14 * red); line(c, p, q); }
          });
          for (let i = 0; i < drawn; i++) {
            const p = P[g.walk[i]], q = P[g.walk[i + 1]], f = Math.min(1, drawn - i), e = [p[0] + (q[0] - p[0]) * f, p[1] + (q[1] - p[1]) * f];
            c.lineWidth = 12; c.strokeStyle = rgba(GOLD, 0.12 * loop); line(c, p, e);
            c.lineWidth = 3; c.strokeStyle = rgba(GOLD, 0.95 * loop); line(c, p, e);
          }
          c.globalCompositeOperation = "source-over";
          [...P.keys()].sort((a, b) => P[a][2] - P[b][2]).forEach((i) => {
            const [x, y, k] = P[i], r = (size / 44) * k * k * (n > 30 ? 0.8 : 1);
            c.fillStyle = "rgba(7,6,15,.95)"; dot(c, x, y, r + 2);
            c.fillStyle = mix("#d9d4f0", g.cut[i] === "1" ? VIOLET : CYAN, split); dot(c, x, y, r);
          });
          c.globalAlpha = 1;
          const limit = (n * n) / 121, bound = Number.isInteger(limit) ? String(limit) : limit.toFixed(2);
          ui.read(split > 0.5 ? `${g.name}. Deleted: ${g.gone} of ${g.edges.length} edges. The bound ${n}²/121 is ${bound}${g.gone > limit ? ", and it fails" : ""}`
            : `${g.name}. Shortest odd cycle: ${g.walk.length - 1}`);
        },
      };
    },
  });
}
