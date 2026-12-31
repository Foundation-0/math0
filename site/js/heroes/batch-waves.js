/* Post 5. Batches of at most W messages, each voice at most once in a batch. On the left every window is finished before
   the next begins, layer by layer. On the right the same messages are laid out one voice after another and dealt round
   D batches, where D is the larger of the longest voice and total/W, so no batch holds a voice twice. */
{
  /** The loads: loads[t][c] messages of voice c in window t. */
  const CASES = {
    one: { W: 4, loads: (m) => [[m, ...Array(4).fill(Math.max(1, m - 1))]] },   // W voices one lower than the tallest
    two: { W: 9, loads: (m) => { let d = 1, best = 0; for (let k = 1; k <= m; k++) { const v = Math.floor((2 * k * 8) / 9) / k; if (v > best + 1e-12) { best = v; d = k; } } const e = d - Math.ceil((2 * d) / 9); return [[d, 0, ...Array(9).fill(e)], [0, d, ...Array(9).fill(0)]]; } },
    tight: { W: 3, loads: (m) => [[m, 0, 0, 0], [0, m, 0, 0]] },
  };
  const plan = (id, m) => {
    const { W, loads } = CASES[id], L = loads(m), C = L[0].length, apart = [];
    L.forEach((row, t) => { for (let j = 1; j <= Math.max(...row); j++) { const on = row.flatMap((v, c) => (v >= j ? [c] : [])); for (let i = 0; i < on.length; i += W) apart.push({ t, on: on.slice(i, i + W) }); } });
    const sum = Array.from({ length: C }, (_, c) => L.reduce((s, r) => s + r[c], 0)), E = sum.reduce((a, b) => a + b, 0), D = Math.max(...sum, Math.ceil(E / W)), mixed = Array.from({ length: D }, () => []);
    let i = 0; sum.forEach((n, c) => { let t = 0, left = L[0][c]; for (let k = 0; k < n; k++) { while (!left) left = L[++t][c]; left--; mixed[i++ % D].push({ c, t }); } });
    const win = L.reduce((s, r) => s + Math.max(Math.max(...r), Math.ceil(r.reduce((a, b) => a + b, 0) / W)), 0);
    return { W, C, E, D, win, loads: L, apart, mixed };
  };

  M0H.figure("batch-waves", {
    shape: [1.7, 0.72],
    controls: {
      show: { type: "choice", label: "Messages", options: [["one", "One window"], ["two", "Two windows"], ["tight", "Two voices"]], value: "two" },
      m: { type: "range", label: "Most from one voice in a window", min: 1, max: 9, step: 1, value: 8 },
    },
    data: { CASES, plan },
    make(ui) {
      "use strict";
      const { INK, GOLD, CYAN, rgba, line, box, text, clamp, frac } = M0H, hue = (c, n) => `hsl(${(c * 360) / n + 20} 70% 70%)`;
      return {
        frame(c, w, h) {
          const P = plan(ui.v.show, ui.v.m), big = w > 620, fs = clamp(w / 48, 12.5, 16), N = P.apart.length, side = (x, y, bw, bh, cols, title) => {
            const cell = Math.min((bw * 0.98) / cols.length, (bh - fs * 3.4) / P.W, 34), x0 = x + (bw - cell * cols.length) / 2, y0 = y + bh - fs * 1.6;
            text(c, title, x + bw / 2, y, fs, rgba(INK, 0.85), { italic: true });
            cols.forEach((col, i) => {
              for (let k = 0; k < P.W; k++) { const cx = x0 + i * cell, cy = y0 - (k + 1) * cell, it = col[k]; box(c, cx + 1, cy + 1, cell - 2, cell - 2, 3); if (it) { c.fillStyle = hue(it.c, P.C); c.fill(); if (it.t) { c.lineWidth = Math.min(2.5, cell * 0.12); c.strokeStyle = "#07060f"; line(c, [cx + cell * 0.25, cy + cell * 0.75], [cx + cell * 0.75, cy + cell * 0.25]); } } else { c.lineWidth = 1; c.strokeStyle = rgba(INK, 0.16); c.stroke(); } }
              if (cell > 13 || i % 5 === 4 || !i) text(c, String(i + 1), x0 + (i + 0.5) * cell, y0 + fs * 0.8, fs * 0.78, rgba(INK, 0.6));
            });
            return { x0, y0, cell };
          };
          const cut = P.apart.map((b) => b.on.map((v) => ({ c: v, t: b.t }))), a = big ? side(w * 0.03, h * 0.12, w * 0.56, h * 0.78, cut, "each window finished before the next") : side(w * 0.03, h * 0.05, w * 0.94, h * 0.45, cut, "each window finished before the next"), wide = P.D <= N;
          if (big) side(w * 0.64, h * 0.12, w * 0.33, h * 0.78, P.mixed, "windows mixed"); else side(w * 0.03, h * 0.54, w * 0.94, h * 0.43, P.mixed, "windows mixed");
          const turn = P.apart.findIndex((b) => b.t); if (turn > 0 && wide) { c.lineWidth = 2; c.strokeStyle = GOLD; const x = a.x0 + turn * a.cell; line(c, [x, a.y0 + 4], [x, a.y0 - P.W * a.cell - 6]); }
          ui.read(`${P.E} messages, at most ${P.W} to a batch: ${N} batch${N > 1 ? "es" : ""} against ${P.D}, a ratio of ${frac(N, P.D)}`);
        },
      };
    },
  });
}
