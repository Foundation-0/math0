/* Post 5. How much worse than the best can the waves be, when only the skew of the load is known? g = Σh²/Σh, where h runs
   over the layer sizes. The exact answer for batches of eight has at most five pieces, and on each piece two kinds of
   window mixed in the right proportion reach it. */
{
  const W = 8, H = W + 1;
  const parts = (g, C) => { const L = 1 + W * Math.floor((C - 1) / W), a = (v) => 1 + ((W - 1) * v) / W, s = Math.max(1, Math.floor((g + 1) / 2 + 1e-9)), e = 1e-9; return { L, s, row: g <= H - s / W + e ? 1 : g <= a(H) + e ? 2 : g <= a(L) + e ? 3 : g <= a(C) + e ? 4 : 5 }; };
  const curve = (g, C) => {
    const { L, s, row } = parts(g, C);
    if (row === 1) { const U = s * (g - s); return 1 + U / (H * (H - g) + U); }
    if (row === 2) { const j = Math.floor(W * (H - g) + 1e-9); return 1 + (j * (j + 1) + W * (g - 2 * j - 1)) / ((H - j) * (H - j - 1)); }
    if (row === 3) return 2 - 1 / W;
    if (row === 4) return 2 - 1 / W - (W * (g - 1) - (W - 1) * L) / (W * (C - 1));
    return W * (1 - ((g - 1) * (C - Math.ceil(C / W))) / (C * (C - 1)));
  };
  /** The bound proved first, from the Gini index alone. */
  const bound = (g) => Math.min(2 - 1 / W, 1 + (g / (2 * W + 2 - g)) ** 2);
  const pair = (i, v) => [[v, W - i], [i, v - W]];   // sizes i < W < v, mean W
  const facts = (T) => { const E = T.reduce((s, [h, n]) => s + h * n, 0), R = T.reduce((s, [, n]) => s + n, 0); return { E, S: T.reduce((s, [h, n]) => s + h * h * n, 0), N: T.reduce((s, [h, n]) => s + Math.ceil(h / W) * n, 0), D: Math.max(R, Math.ceil(E / W)) }; };
  /** Two kinds of window and how many of each (up to scale) that have exactly this g and reach the curve. */
  const worst = (g, C) => {
    const { L, s, row } = parts(g, C), j = Math.floor(W * (H - g) + 1e-9), [A, B] = row === 1 ? [[[s, 1]], pair(s, H)] : row === 2 ? [pair(j + 1, H), pair(j, H)] : row === 3 ? [pair(1, H), pair(1, L)] : row === 4 ? [pair(1, L), pair(1, C)] : [pair(1, C), [[C, W]]];
    const a = facts(A), b = facts(B), x = Math.max(0, b.S - g * b.E), y = Math.max(0, g * a.E - a.S), z = x + y || 1, p = x + y ? x / z : 1;
    return { A, B, p, ratio: (p * a.N + (1 - p) * b.N) / (p * a.D + (1 - p) * b.D), g: (p * a.S + (1 - p) * b.S) / (p * a.E + (1 - p) * b.E) };
  };

  M0H.figure("gini-curve", {
    shape: [1.75, 0.8],
    controls: {
      C: { type: "choice", label: "Voices", options: [["9", "9"], ["12", "12"], ["20", "20"]], value: "9" },
      g: { type: "range", label: "Skew g", min: 1, max: 20, step: 0.2, value: 8, show: (v) => v.toFixed(1) },
    },
    data: { curve, bound, worst, W },
    make(ui) {
      "use strict";
      const { INK, GOLD, CYAN, VIOLET, RED, rgba, line, dot, text, clamp, plot, path } = M0H;
      return {
        frame(c, w, h) {
          const C = +ui.v.C, g = Math.min(ui.v.g, C), v = curve(g, C), big = w > 620, fs = clamp(w / 48, 12.5, 16), px = big ? w * 0.08 : w * 0.12, pw = big ? w * 0.5 : w * 0.82;
          const [X, Y] = plot(c, { x: px, y: h * (big ? 0.13 : 0.07), w: pw, h: h * (big ? 0.68 : 0.4), xs: [1, C], ys: [1, 2], xt: [1, 4, 8, 12, 16, 20].filter((x) => x <= C).map((x) => [x, String(x)]), yt: [1, 1.25, 1.5, 1.75, 2].map((x) => [x, String(x)]), xl: "g: 1 when voices speak alone, C when all speak at once", yl: "batches used / fewest possible", fs });
          const N = 380, xs = Array.from({ length: N + 1 }, (_, i) => 1 + (i / N) * (C - 1)); c.lineWidth = 1.7; c.setLineDash([5, 5]); c.strokeStyle = rgba(VIOLET, 0.9); path(c, xs.map((x) => [X(x), Y(bound(x))])); c.stroke(); c.setLineDash([]); c.lineWidth = 2.6; c.strokeStyle = CYAN; path(c, xs.map((x) => [X(x), Y(curve(x, C))])); c.stroke();
          text(c, "bound from g alone", X(1) + 8, Y(1.93), fs * 0.88, VIOLET, { align: "left" }); text(c, "the exact answer", X(1) + 8, Y(1.86), fs * 0.88, CYAN, { align: "left" });
          c.fillStyle = "#07060f"; dot(c, X(g), Y(v), 9); c.fillStyle = GOLD; dot(c, X(g), Y(v), 6.5);
          // the two kinds of window that reach it
          const M = worst(g, C), qx = big ? w * 0.65 : w * 0.1, qw = big ? w * 0.31 : w * 0.82, qy = big ? h * 0.13 : h * 0.63, qh = h * (big ? 0.74 : 0.35), u = qw / Math.max(C, H), rows = [M.A, M.B].map((T) => T.filter(([, n]) => n > 0)), n = rows.flat().reduce((s, [, k]) => s + k, 0), rh = Math.min(14, (qh - fs * 5) / (n + 2)); let y = qy;
          [[rows[0], M.p], [rows[1], 1 - M.p]].forEach(([T, share]) => {
            text(c, `${(100 * share).toFixed(share && share < 0.1 ? 1 : 0)}% of windows`, qx, y, fs * 0.9, rgba(INK, share ? 0.85 : 0.4), { align: "left", italic: true }); y += fs * 0.9;
            for (const [size, k] of T) for (let i = 0; i < k; i++) { for (let q = 0; q < size; q += W) { c.fillStyle = rgba(q ? RED : CYAN, share ? 0.75 : 0.2); c.fillRect(qx + q * u + 1, y, Math.min(W, size - q) * u - 2, Math.max(1.5, rh - 2)); } y += rh; } y += fs * 1.3;
          });
          text(c, "one bar for each layer; red needs a second batch", qx, y - fs * 0.3, fs * 0.82, rgba(INK, 0.65), { align: "left" });
          const near = Math.abs(bound(g) - v) < 1e-9 ? "and the simple bound is exact here" : `and the simple bound says ${bound(g).toFixed(4)}`;
          ui.read(`${C} voices, batches of 8, g = ${g.toFixed(1)}: at worst ${v.toFixed(4)} times the fewest batches, ${near}`);
        },
      };
    },
  });
}
