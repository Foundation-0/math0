/* Post 2. The price of deleting vertices. Write A = P - N; the squares are the entries of N², pair by pair,
   and cost(S) is what lies in the rows and columns of S. Deleting u leaves z joined to everything that is left.
   Deleting the block D, u with all of its leaves, does not. */
{
  // the join of 2K₁ (vertices 0 and 1) with a graph given by the edges of its complement
  const join = (n, missing) => Array.from({ length: n }, (_, i) => Array.from({ length: n }, (_, j) => (i === j || (i < 2 && j < 2) || missing.some(([a, b]) => (a === i && b === j) || (a === j && b === i)) ? 0 : 1)));
  const GRAPHS = {
    path: { n: 6, missing: [[2, 3], [3, 4], [4, 5]], names: ["w₁", "w₂", "z", "u", "u′", "z′"], sets: { u: [3], D: [2, 3], W: [0, 1] } },
    stars: { n: 8, missing: [[2, 3], [3, 4], [3, 6], [6, 5], [6, 7]], names: ["w₁", "w₂", "z", "u", "z", "z′", "u′", "z′"], sets: { u: [3], D: [2, 3, 4], W: [0, 1] } },
  };
  const minus = (A) => M0H.eigen(A).values.reduce((s, x) => s + (x < 0 ? x * x : 0), 0);
  /** The matrix N of A = P - N. */
  const negative = (A) => { const { values, vectors: V } = M0H.eigen(A); return A.map((_, i) => A.map((_, j) => values.reduce((s, x, k) => s + (x < 0 ? -x * V[i][k] * V[j][k] : 0), 0))); };
  const without = (A, S) => { const keep = A.map((_, i) => i).filter((i) => !S.has(i)); return keep.map((i) => keep.map((j) => A[i][j])); };
  const cost = (N, S) => N.reduce((s, r, i) => s + r.reduce((q, x, j) => q + (S.has(i) || S.has(j) ? x * x : 0), 0), 0);
  const hub = (A) => A.some((r) => r.reduce((x, y) => x + y, 0) === A.length - 1);

  M0H.figure("deletion-cost", {
    shape: [1.8, 0.78],
    controls: {
      graph: { type: "choice", label: "Graph", options: [["path", "6 vertices"], ["stars", "8 vertices"]], value: "path" },
      set: { type: "choice", label: "Delete", options: [["u", "Delete u"], ["D", "Delete the block D"], ["W", "Delete w₁ and w₂"]], value: "u" },
    },
    data: { GRAPHS, join, minus, negative, without, cost, hub },
    make(ui) {
      "use strict";
      const { TAU, INK, GOLD, CYAN, VIOLET, RED, GREEN, rgba, line, dot, ring, box, text } = M0H;
      let g, A, N, S, P = [], cells = null, over = -1;
      const load = () => { g = GRAPHS[ui.v.graph]; A = join(g.n, g.missing); N = negative(A); S = new Set(g.sets[ui.v.set || "u"]); };
      const find = (x, y) => {
        const i = P.findIndex((p) => Math.hypot(p[0] - x, p[1] - y) < 20);
        if (i >= 0 || !cells) return i;
        const [x0, y0, s] = cells, j = Math.floor((x - x0) / s), k = Math.floor((y - y0) / s);
        return j >= 0 && j < g.n && k >= -1 && k < g.n ? j : -1;   // a column of the matrix
      };
      load();

      return {
        change(k) { if (k === "graph" && !ui.v.set) ui.set("set", "u"); load(); over = -1; },
        hover(x, y) { over = x === null ? -1 : find(x, y); return over >= 0; },
        tap(x, y) {
          const i = find(x, y);
          if (i < 0) return;
          if (!S.delete(i)) S.add(i);
          const key = [...S].sort().join(); ui.set("set", Object.keys(g.sets).find((k) => g.sets[k].join() === key) || null);
        },
        key(k) {
          if (k === "ArrowRight" || k === "ArrowDown") over = (over + 1) % g.n; else if (k === "ArrowLeft" || k === "ArrowUp") over = (Math.max(over, 0) + g.n - 1) % g.n;
          else if ((k === "Enter" || k === " ") && over >= 0) { if (!S.delete(over)) S.add(over); ui.set("set", null); } else return false;
          return true;
        },
        frame(c, w, h) {
          const n = g.n, wide = w > 620, gw = wide ? w * 0.52 : w, gh = wide ? h : h * 0.5, fs = M0H.clamp(w / 50, 13, 16), rest = without(A, S), left = rest.length;
          const deg = A.map((r, i) => (S.has(i) ? -1 : r.reduce((s, x, j) => s + (S.has(j) ? 0 : x), 0))), R = Math.min(gw * 0.36, gh * 0.4);
          P = [[gw * 0.14, gh * 0.34], [gw * 0.14, gh * 0.66], ...Array.from({ length: n - 2 }, (_, i) => { const a = (i / (n - 2)) * TAU - TAU * 0.375; return [gw * 0.62 + Math.cos(a) * R * 0.95, gh * 0.5 + Math.sin(a) * R]; })];
          for (let i = 0; i < n; i++) for (let j = i + 1; j < n; j++) if (A[i][j]) {
            const gone = S.has(i) || S.has(j);
            if (gone) c.setLineDash([3, 6]);
            c.lineWidth = i < 2 ? 1 : 1.8; c.strokeStyle = gone ? rgba(GOLD, 0.35) : i < 2 ? "rgba(170,165,255,.32)" : "rgba(220,214,255,.75)"; line(c, P[i], P[j]); c.setLineDash([]);
          }
          P.forEach(([x, y], i) => {
            const gone = S.has(i), full = !gone && left > 1 && deg[i] === left - 1;
            c.fillStyle = "#07060f"; dot(c, x, y, 16); c.fillStyle = gone ? "rgba(255,209,102,.18)" : full ? RED : i < 2 ? CYAN : VIOLET; dot(c, x, y, 13);
            if (gone || i === over) { c.lineWidth = 1.6; c.strokeStyle = gone ? GOLD : INK; ring(c, x, y, 13); }
            if (full) { c.lineWidth = 1.8; c.strokeStyle = RED; ring(c, x, y, 18.5); }
            text(c, g.names[i], x, y + 1, fs * 0.95, gone ? GOLD : "#07060f");
          });

          // the squares of the entries of N, with the rows and columns of S lit
          const side = wide ? Math.min(w * 0.38, h * 0.72) : Math.min(w * 0.6, h * 0.36), s = side / n, x0 = wide ? w * 0.57 : (w - side) / 2 , y0 = wide ? h * 0.14 : h * 0.56, most = Math.max(...N.flat().map((x) => x * x));
          cells = [x0, y0, s];
          for (let i = 0; i < n; i++) {
            text(c, g.names[i], x0 + (i + 0.5) * s, y0 - fs * 0.75, fs * 0.8, S.has(i) ? GOLD : rgba(INK, 0.7)); text(c, g.names[i], x0 - fs * 0.85, y0 + (i + 0.5) * s, fs * 0.8, S.has(i) ? GOLD : rgba(INK, 0.7));
            for (let j = 0; j < n; j++) {
              const v = N[i][j] ** 2, lit = S.has(i) || S.has(j);
              c.fillStyle = rgba(lit ? GOLD : INK, 0.05 + (lit ? 0.85 : 0.45) * (v / most)); c.fillRect(x0 + j * s + 1, y0 + i * s + 1, s - 2, s - 2);
              if (s > 33) text(c, v.toFixed(2), x0 + (j + 0.5) * s, y0 + (i + 0.5) * s + 0.5, Math.min(13, s * 0.31), v / most > 0.5 && lit ? "#07060f" : rgba(INK, 0.75));
            }
          }
          const price = cost(N, S), out = left > 1 && hub(rest);
          const [tx, ty] = wide ? [x0 + side / 2, y0 + side + fs * 1.4] : [w / 2, y0 + side + fs * 1.2];
          text(c, `cost(S) = ${price.toFixed(2)} for ${S.size} vert${S.size === 1 ? "ex" : "ices"}`, tx, ty, fs * 1.05, INK);
          const who = [...S].sort().map((i) => g.names[i]).join(", ");
          ui.read(!S.size ? "Nothing deleted" : left < 2 ? `Deleting ${who} leaves nothing to join`
            : out ? `Deleting ${who} costs ${price.toFixed(2)}, enough for ${S.size}, but a ringed vertex now dominates: outside Theorem C`.replace(price >= S.size ? "" : ", enough for " + S.size, "")
            : `Deleting ${who} costs ${price.toFixed(2)} ${price >= S.size ? "≥" : "<"} ${S.size}. What is left has no dominating vertex and s⁻ = ${minus(rest).toFixed(2)}`);
        },
      };
    },
  });
}
