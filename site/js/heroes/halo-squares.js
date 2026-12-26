/* Post 5. The glow behind the dial is twenty discs, each a little smaller than the last. Seen from outside in, the
   strengths go 1, 1, 2, 2, 3, 3 and so on, in units of 1/255. The strengths of n discs fill a rectangle
   that is floor(n/2) + 1 high and ceil(n/2) wide. Discs painted over each other give less, since each one also covers what is below it. */
{
  const DISCS = 20, level = (j) => Math.floor(j / 2) + 1;
  const sum = (n) => { let s = 0; for (let j = 0; j < n; j++) s += level(j); return s; };
  /** Twenty layers, each painted over the last. */
  const over = (n) => { let left = 1; for (let j = 0; j < n; j++) left *= 1 - level(j) / 255; return 1 - left; };

  M0H.figure("halo-squares", {
    shape: [1.8, 0.72],
    controls: {
      n: { type: "range", label: "Discs", min: 0, max: 20, step: 1, value: 20 },
      how: { type: "choice", label: "Glow", options: [["add", "Light added"], ["over", "Painted over"]], value: "over" },
    },
    data: { DISCS, level, sum, over },
    make(ui) {
      "use strict";
      const { INK, GOLD, CYAN, VIOLET, rgba, line, dot, ring, text, clamp, plot, path } = M0H;
      return {
        change() {},
        frame(c, w, h) {
          const { n, how } = ui.v, big = w > 620, fs = clamp(w / 48, 12.5, 16), at = (k) => (how === "add" ? sum(k) / 255 : over(k));
          // the glow: thickness 3 - j/8
          const R = big ? Math.min(w * 0.15, h * 0.36) : Math.min(w * 0.2, h * 0.17), cx = big ? w * 0.18 : w * 0.26, cy = big ? h * 0.44 : h * 0.2; for (let j = 0; j < n; j++) { const r = (R * (3 - j / 8)) / 3, r2 = j + 1 < n ? (R * (3 - (j + 1) / 8)) / 3 : 0; c.fillStyle = rgba(GOLD, at(j + 1)); c.beginPath(); c.arc(cx, cy, r, 0, Math.PI * 2); c.arc(cx, cy, r2, 0, Math.PI * 2, true); c.fill(); }
          c.lineWidth = 1; c.strokeStyle = rgba(INK, 0.25); ring(c, cx, cy, R); text(c, at(n).toFixed(4), cx, cy, fs * 1.1, INK); text(c, "strength at the centre", cx, cy + R + fs * 1.2, fs * 0.88, rgba(INK, 0.7), { italic: true });
          // the rectangle: every other disc stands on the floor and the ones between hang from the ceiling
          const a = Math.floor(n / 2), b = Math.ceil(n / 2), side = big ? Math.min(w * 0.2, h * 0.56) : Math.min(w * 0.36, h * 0.3), u = side / 11, x0 = big ? w * 0.38 : w * 0.56, y0 = big ? h * 0.72 : h * 0.36;
          for (let j = 0; j < n; j++) { const m = j >> 1, up = j % 2 === 0; c.fillStyle = rgba(up ? CYAN : VIOLET, 0.62); for (let k = 0; k < level(j); k++) c.fillRect(x0 + (up ? m : a - 1 - m) * u + 0.7, y0 - ((up ? k : a - k) + 1) * u + 0.7, u - 1.4, u - 1.4); }
          text(c, n ? `${b} × ${a + 1} = ${sum(n)}` : "0", x0 + (Math.max(b, 1) * u) / 2, y0 + fs * 1.1, fs * 0.98, INK);
          // strength against the number of discs
          const px = big ? w * 0.69 : w * 0.14, py = big ? h * 0.14 : h * 0.57, pw = w * 0.96 - px, ph = h * (big ? 0.6 : 0.27), [X, Y] = plot(c, { x: px, y: py, w: pw, h: ph, xs: [0, 20], ys: [0, 0.46], xt: [0, 5, 10, 15, 20].map((v) => [v, String(v)]), yt: [0, 0.1, 0.2, 0.3, 0.4].map((v) => [v, String(v)]), xl: "discs", yl: "strength", fs });
          for (const [f, col, k] of [[(m) => sum(m) / 255, GOLD, "add"], [over, CYAN, "over"]]) { c.lineWidth = how === k ? 2.6 : 1.3; c.strokeStyle = rgba(col, how === k ? 1 : 0.5); path(c, Array.from({ length: 21 }, (_, m) => [X(m), Y(f(m))])); c.stroke(); c.fillStyle = col; dot(c, X(n), Y(f(n)), how === k ? 5 : 3); }
          c.lineWidth = 1; c.strokeStyle = rgba(INK, 0.3); c.setLineDash([3, 4]); line(c, [X(n), Y(0)], [X(n), Y(0.46)]); c.setLineDash([]);
          ui.read(`${n} disc${n === 1 ? "" : "s"}: ${sum(n)}/255 = ${(sum(n) / 255).toFixed(4)} if the light is added, ${over(n).toFixed(4)} if each is painted over the last`);
        },
      };
    },
  });
}
