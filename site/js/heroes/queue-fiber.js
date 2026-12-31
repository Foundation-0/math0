/* Post 5. One afternoon at the queue, and every other afternoon that leaves the same log. Two messages come first, then
   one in every place, then none. A small chart is one way the arrivals could have gone: bars above the line are the
   messages that came, the violet steps are the backlog. All of them start and end with an empty queue. */
{
  const KINDS = { dots: (d) => +(d >= 0), times: (d) => +(d !== 0), sizes: (d) => Math.abs(d), both: (d) => d };
  const run = (A) => { let q = 0; const d = A.map((a) => { const v = q + a - 1; q = Math.max(v, 0); return v; }); return { d, q }; };
  const real = (n) => Array.from({ length: n }, (_, i) => (i === 0 ? 2 : i === n - 1 ? 0 : 1));
  /** All arrival words of n places, at most B at once, that empty the queue and give the same log as the real one. */
  const fits = (n, B, log) => {
    const f = KINDS[log], want = run(real(n)).d.map(f), out = [];
    const go = (A, q) => { const i = A.length; if (i === n) { if (!q) out.push(A); return; } for (let a = 0; a <= B; a++) { const d = q + a - 1; if (f(d) === want[i]) go([...A, a], Math.max(d, 0)); } };
    go([], 0); return out;
  };

  M0H.figure("queue-fiber", {
    shape: [1.75, 0.86],
    controls: {
      log: { type: "choice", label: "The log keeps", options: [["dots", "Dots"], ["times", "Where the beat is not 0"], ["sizes", "Size of the beat"], ["both", "Dots and sizes"]], value: "dots" },
      n: { type: "range", label: "Places", min: 3, max: 6, step: 1, value: 5 },
      B: { type: "range", label: "Most at once", min: 2, max: 4, step: 1, value: 3 },
    },
    data: { fits, run, real },
    make(ui) {
      "use strict";
      const { INK, GOLD, CYAN, VIOLET, rgba, line, box, text, clamp } = M0H;
      return {
        frame(c, w, h) {
          const { log, n, B } = ui.v, all = fits(n, B, log), mine = real(n).join(), { d } = run(real(n)), fs = clamp(w / 48, 12.5, 16), L = w * 0.05, S = w * 0.9, u = Math.min(S * 0.5, 330) / n, kept = d.map(KINDS[log]);
          text(c, "what the log says", L, h * 0.05, fs, rgba(INK, 0.8), { align: "left", italic: true });
          kept.forEach((v, i) => { const x = L + i * u, y = h * 0.09; box(c, x + 2, y, u - 4, fs * 2.1, 5); c.fillStyle = rgba(CYAN, 0.12); c.fill(); c.lineWidth = 1; c.strokeStyle = rgba(CYAN, 0.5); c.stroke(); const s = log === "dots" ? (v ? "●" : "·") : log === "times" ? (v ? "≠ 0" : "0") : log === "sizes" ? String(v) : `${v >= 0 ? "●" : "·"} ${Math.abs(v)}`; text(c, s, x + u / 2, y + fs * 1.08, fs, INK); });
          const top = h * 0.09 + fs * 4, H = h * 0.97 - top, big = w > 620; let cols = 1; while (Math.ceil(all.length / cols) * Math.min(S / cols, 190) * 0.62 > H) cols++; const cw = Math.min(S / cols, 190), ch = Math.min(cw * 0.62, H / Math.ceil(all.length / cols));
          text(c, all.length > 1 ? "every history that fits" : "the only history that fits", L, top - fs * 0.9, fs, rgba(INK, 0.8), { align: "left", italic: true });
          all.forEach((A, k) => {
            const x = L + (k % cols) * cw, y = top + Math.floor(k / cols) * ch, me = A.join() === mine, iw = cw * 0.86, ih = ch * 0.82, s = iw / n, z = ih / 5.2; let q = 0;
            box(c, x, y, iw + cw * 0.05, ih + ch * 0.04, 4); c.fillStyle = me ? rgba(GOLD, 0.13) : rgba(INK, 0.045); c.fill(); if (me) { c.lineWidth = 1.5; c.strokeStyle = GOLD; c.stroke(); }
            const y0 = y + ih * 0.96; A.forEach((a, i) => { q = Math.max(0, q + a - 1); const X = x + cw * 0.025 + i * s; c.fillStyle = rgba(VIOLET, 0.4); if (q) c.fillRect(X, y0 - q * z, s, q * z); c.fillStyle = GOLD; if (a) c.fillRect(X + s * 0.3, y0 - a * z, s * 0.4, a * z); }); c.lineWidth = 1; c.strokeStyle = rgba(INK, 0.4); line(c, [x + cw * 0.025, y0], [x + cw * 0.025 + n * s, y0]);
          });
          const m = all.length;
          ui.read(m === 1 ? "One history fits, so nothing is missing" : `${m} histories fit, so a fixed-length note that settles it needs ${Math.ceil(Math.log2(m) - 1e-9)} bit${m > 2 ? "s" : ""}. The gold one is what happened`);
        },
      };
    },
  });
}
