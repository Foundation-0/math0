/* Post 5. The generator behind the daughter's choices adds the same odd number C to a 32-bit counter before each draw, so
   all its seeds lie on one ring of 2^32 states. Two seeds share draws when one can be reached from the other in few
   steps. How near the ring comes back to its start within W steps is a question about the fraction C / 2^32. */
{
  const C = 0x6d2b79f5, RING = 2 ** 32, UNDO = 3696798301;
  const near = (m) => { const r = (m * C) % RING; return Math.min(r, RING - r); };
  /** Steps along the ring between seeds that differ by gap, the short way round. */
  const steps = (gap) => { const m = Math.imul(gap | 0, UNDO | 0) >>> 0; return Math.min(m, RING - m); };
  const shared = (W, gap) => Math.max(0, W - steps(gap));
  /** The steps that come nearer to the start than every one before. */
  const records = (W) => { const out = []; let best = RING; for (let m = 1; m < W; m++) if (near(m) < best) { best = near(m); out.push([m, best]); } return out; };

  M0H.figure("seed-gap", {
    shape: [1.75, 0.82],
    controls: {
      W: { type: "choice", label: "Draws", options: [["64", "64"], ["256", "256"], ["1024", "1,024"]], value: "256" },
      gap: { type: "choice", label: "Seeds apart", options: [["1", "1"], ["1000000", "1,000,000"], ["7576300", "7,576,300"], ["1831565813", "1,831,565,813"]], value: "7576300" },
    },
    data: { C, UNDO, near, steps, shared, records },
    make(ui) {
      "use strict";
      const { INK, GOLD, CYAN, VIOLET, RED, GREEN, rgba, line, dot, ring, box, text, clamp, num, plot } = M0H;
      return {
        frame(c, w, h) {
          const W = +ui.v.W, gap = +ui.v.gap, big = w > 620, fs = clamp(w / 48, 12.5, 16), x = w * (big ? 0.09 : 0.14), pw = w * 0.95 - x, y = h * 0.09, ph = h * (big ? 0.5 : 0.44), log = Math.log10, rec = records(W), [bm, bv] = rec.at(-1);
          const [X, Y] = plot(c, { x, y, w: pw, h: ph, xs: [0, W], ys: [5.4, 9.5], xt: [0, 0.25, 0.5, 0.75, 1].map((k) => [k * W, num(k * W)]), yt: [6, 7, 8, 9].map((v) => [v, `10${"⁶⁷⁸⁹"[v - 6]}`]), xl: "steps along the ring", yl: "distance from the start", fs });
          for (let m = 1; m < W; m++) { const v = near(m); c.fillStyle = rgba(INK, W > 500 ? 0.22 : 0.34); dot(c, X(m), Y(log(v)), W > 500 ? 1.3 : 2); }
          let was = [1, near(1)]; c.lineWidth = 1.4; c.strokeStyle = rgba(CYAN, 0.7); for (const r of [...rec.slice(1), [W, bv]]) { line(c, [X(was[0]), Y(log(was[1]))], [X(r[0]), Y(log(was[1]))]); line(c, [X(r[0]), Y(log(was[1]))], [X(r[0]), Y(log(r[1]))]); was = r; } c.fillStyle = CYAN; rec.forEach(([m, v]) => dot(c, X(m), Y(log(v)), 3.4));
          c.lineWidth = 1.8; c.strokeStyle = GOLD; ring(c, X(bm), Y(log(bv)), 8); const left = bm > W * 0.55; text(c, `step ${bm}: ${num(bv)}`, X(bm) + (left ? -14 : 14), Y(log(bv)) - fs * 0.9, fs * 0.95, GOLD, { align: left ? "right" : "left" });
          if (gap >= 10 ** 5.4) { c.setLineDash([5, 5]); c.strokeStyle = rgba(VIOLET, 0.85); line(c, [x, Y(log(gap))], [x + pw, Y(log(gap))]); c.setLineDash([]); }
          // the two runs of draws, laid on the ring
          const d = steps(gap), k = shared(W, gap), y2 = y + ph + fs * 4.4, bh = Math.min(fs * 1.7, (h - y2) / 5), far = d >= W, u = pw / (far ? W * 2.6 : W + d), off = far ? W * 1.6 : d;
          text(c, "the draws of the two seeds, in ring order", x, y2 - fs * 0.8, fs * 0.9, rgba(INK, 0.75), { align: "left", italic: true });
          [[0, GOLD], [off, VIOLET]].forEach(([a, col], j) => { box(c, x + a * u, y2 + j * bh * 1.25, W * u, bh, 4); c.fillStyle = rgba(col, 0.45); c.fill(); }); if (k) { c.fillStyle = rgba(RED, 0.4); c.fillRect(x + off * u, y2 - 3, k * u, bh * 2.25 + 6); }
          text(c, far ? `${num(d)} steps apart` : `${num(k)} draws in both`, far ? x + pw / 2 : x + (off + k / 2) * u, y2 + bh * 2.25 + fs * 1.2, fs * 0.95, far ? GREEN : RED);
          ui.read(k ? `Seeds ${num(gap)} apart share ${num(k)} of ${num(W)} draws. Within ${num(W)} draws no smaller gap than ${num(bv)} can do that` : `Seeds ${num(gap)} apart are ${num(d)} steps apart, so their ${num(W)} draws have none in common. The smallest gap that shares any is ${num(bv)}`);
        },
      };
    },
  });
}
