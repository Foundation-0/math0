/* Post 5. What the daughter still remembers. Its memory holds 2h letters. When it is full, the oldest half is dropped
   and the rest is read again. Here h = 8, in place of 64. Row by row, one letter is written, and the bar is what is
   kept. The gold line is what was there at the start. */
{
  const HALF = 8;
  /** How many of the latest letters matter after n have been written. */
  const kept = (n, h = HALF) => (n <= h ? n : h + 1 + ((n - h - 1) % h));
  /** Writes until nothing older than the present is left, when h + r letters are held (1 ≤ r ≤ h). */
  const forget = (r, h = HALF) => 2 * h + 1 - r;

  M0H.figure("context-phase", {
    shape: [1.7, 0.95],
    controls: {
      start: { type: "range", label: "Written before", min: 1, max: 24, step: 1, value: 11 },
      n: { type: "range", label: "Written since", min: 0, max: 20, step: 1, value: 9 },
    },
    data: { kept, forget, HALF },
    make(ui) {
      "use strict";
      const { INK, GOLD, CYAN, rgba, line, text, clamp } = M0H;
      return {
        key(name) { const by = { ArrowLeft: -1, ArrowRight: 1 }[name]; if (!by) return false; ui.set("n", clamp(ui.v.n + by, 0, 20)); return true; },
        frame(c, w, h) {
          const s = ui.v.start, n = ui.v.n, fs = clamp(w / 48, 12.5, 16), x0 = w * 0.1, S = w * 0.84, y0 = h * 0.1, u = (h * 0.76) / 21, dx = S / 44, X = (v) => x0 + v * dx;
          for (let i = 0; i <= 20; i++) {
            const end = s + i, k = kept(end), a = end - k, y = y0 + i * u, on = i === n, old = Math.max(0, s - a); c.globalAlpha = on ? 1 : i < n ? 0.5 : 0.16;
            c.fillStyle = GOLD; if (old) c.fillRect(X(a), y + 1.5, old * dx, u - 3); c.fillStyle = CYAN; const from = Math.max(a, s); if (end > from) c.fillRect(X(from), y + 1.5, (end - from) * dx, u - 3); c.globalAlpha = 1;
            if (i % 5 === 0 || on) text(c, String(i), x0 - 8, y + u / 2, fs * 0.82, on ? INK : rgba(INK, 0.5), { align: "right" });
          }
          c.lineWidth = 1.6; c.strokeStyle = rgba(INK, 0.7); c.setLineDash([4, 4]); line(c, [X(s), y0 - 6], [X(s), y0 + 21 * u + 4]); c.setLineDash([]); text(c, "now", X(s), y0 - fs, fs * 0.9, INK, { italic: true });
          [["from before", GOLD], ["new", CYAN]].forEach(([t, col], i) => { const x = x0 + i * fs * 7.5; c.fillStyle = col; c.fillRect(x, h * 0.955 - 5, 10, 10); text(c, t, x + 15, h * 0.955, fs * 0.9, INK, { align: "left" }); });
          const k = kept(s + n), old = Math.max(0, k - n);
          ui.read(`${n} letter${n === 1 ? "" : "s"} on, ${k} are kept and ${old ? `${old} of them ${old === 1 ? "is" : "are"} from before` : "none is from before"}`);
        },
      };
    },
  });
}
