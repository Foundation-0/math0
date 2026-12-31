/* Post 5. What the dots do not say, priced for each burst of arrivals. If at most B messages come at once, the bits still
   missing are log₂ of the least value of (x + … + x^B)/(x − 1) for x > 1. The second chart divides that least value by
   B² and sets it against its limit κ and the first correction to it. */
{
  const top = (x, B) => { let s = 0; for (let i = B; i >= 1; i--) s = (s + 1) * x; return s; };
  const ratio = (x, B) => top(x, B) / (x - 1);
  /** The least value and where it is: the root of (B−1)x^B − 2(x + … + x^(B−1)) − 1. */
  const least = (B) => { let a = 1, b = 3; for (let i = 0; i < 90; i++) { const x = (a + b) / 2; if ((B - 1) * x ** B - 2 * top(x, B - 1) - 1 > 0) b = x; else a = x; } const x = (a + b) / 2; return { x, value: ratio(x, B), bits: Math.log2(ratio(x, B)) }; };
  let T0 = 1.6; for (let i = 0; i < 200; i++) T0 = 2 * (1 - Math.exp(-T0));
  const KAPPA = (Math.exp(T0) - 1) / T0 ** 2;

  M0H.figure("queue-price", {
    shape: [1.8, 0.86],
    controls: { B: { type: "range", label: "Most at once, B", min: 2, max: 16, step: 1, value: 2 } },
    data: { ratio, least, T0, KAPPA },
    make(ui) {
      "use strict";
      const { INK, GOLD, CYAN, VIOLET, rgba, line, dot, text, clamp, plot, path } = M0H;
      return {
        key(name) { const by = { ArrowLeft: -1, ArrowRight: 1 }[name]; if (!by) return false; ui.set("B", clamp(ui.v.B + by, 2, 16)); return true; },
        frame(c, w, h) {
          const B = ui.v.B, { x, value, bits } = least(B), big = w > 620, fs = clamp(w / 48, 12.5, 16);
          const [X, Y] = plot(c, { x: w * (big ? 0.07 : 0.11), y: h * (big ? 0.14 : 0.07), w: w * (big ? 0.42 : 0.84), h: h * (big ? 0.66 : 0.36), xs: [1, 3.2], ys: [2, 12], xt: [1, 1.5, 2, 2.5, 3].map((v) => [v, String(v)]), yt: [2, 4, 6, 8, 10, 12].map((v) => [v, String(v)]), xl: "x", yl: "log₂ of (x + … + xᴮ) / (x − 1)", fs });
          for (const b of [2, 3, 4, 8, 16, B]) { const pts = []; for (let i = 1; i <= 260; i++) { const u = 1 + (i / 260) * 2.2, v = Math.log2(ratio(u, b)); if (v <= 12) pts.push([X(u), Y(v)]); } c.lineWidth = b === B ? 2.6 : 1.1; c.strokeStyle = b === B ? GOLD : rgba(INK, 0.24); path(c, pts); c.stroke(); }
          c.setLineDash([4, 4]); c.lineWidth = 1.3; c.strokeStyle = rgba(GOLD, 0.7); line(c, [X(1), Y(bits)], [X(x), Y(bits)]); line(c, [X(x), Y(bits)], [X(x), Y(2)]); c.setLineDash([]); c.fillStyle = GOLD; dot(c, X(x), Y(bits), 6.5);
          const lo = 1.44, hi = 1.56, [U, V] = plot(c, { x: w * (big ? 0.6 : 0.14), y: h * (big ? 0.14 : 0.6), w: w * (big ? 0.36 : 0.81), h: h * (big ? 0.66 : 0.29), xs: [1.5, 16.5], ys: [lo, hi], xt: [2, 4, 8, 12, 16].map((v) => [v, String(v)]), yt: [1.45, 1.5, 1.55].map((v) => [v, v.toFixed(2)]), xl: "B", yl: "least value / B²", fs });
          c.lineWidth = 1.5; c.strokeStyle = VIOLET; line(c, [U(1.5), V(KAPPA)], [U(16.5), V(KAPPA)]); text(c, `limit κ = ${KAPPA.toFixed(4)}`, U(16.5), V(KAPPA) - fs * 0.8, fs * 0.9, VIOLET, { align: "right" });
          c.setLineDash([5, 4]); c.strokeStyle = rgba(CYAN, 0.8); path(c, Array.from({ length: 80 }, (_, i) => 1.8 + (i / 79) * 14.7).map((b) => [U(b), V(Math.max(lo, KAPPA * (1 - T0 ** 2 / (12 * b * b))))])); c.stroke(); c.setLineDash([]); text(c, "κ with its first correction", U(16.5), V(1.505), fs * 0.9, CYAN, { align: "right" });
          let off = false; for (let b = 2; b <= 16; b++) { const v = least(b).value / b ** 2; if (v < lo) off = true; c.fillStyle = b === B ? GOLD : INK; dot(c, U(b), V(clamp(v, lo, hi)), b === B ? 6.5 : 3.6); }
          ui.read(`At most ${B} at once: ${bits.toFixed(4)} bits for each burst${B === 2 ? ", which is log₂(3 + 2√2)" : `, against 2 log₂ B + log₂ κ = ${(2 * Math.log2(B) + Math.log2(KAPPA)).toFixed(4)}`}`);
        },
      };
    },
  });
}
