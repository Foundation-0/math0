/* Post 6. Layers of seven rows on a cone, joined completely. A cycle layer keeps the seven edges of its heptagon and
   raises the clique number by two. A loose layer keeps none, has its rows divided by √2 and raises it by one. The
   weights are the inner products. The figure weighs what the graph keeps against the 1 - 1/ω that a sum of
   nonnegative rank-one matrices could not pass, first entry by entry and then with the entries squared. */
{
  const X = 2 * Math.cos((2 * Math.PI) / 7), RHO = (2 + X) ** 2 / 21, TOP = 20;
  const gram = (j) => 1 + Math.cos((2 * Math.PI * j) / 7), layers = (w) => ({ m: Math.floor(w / 2), b: w % 2 });
  /** Layer and row numbers to an entry of the Gram matrix, and whether the graph keeps it. */
  const entry = (w, i, j) => { const { m } = layers(w), P = Math.floor(i / 7), Q = Math.floor(j / 7), d = (i - j + 70 * 7) % 7; return { g: (gram(d) * (P === m ? Math.SQRT1_2 : 1)) * (Q === m ? Math.SQRT1_2 : 1), kept: P !== Q || (P < m && (d === 1 || d === 6)) }; };
  /** The kept share of the plain entries, of their squares, and of the squares inside three eigenvalues. */
  const shares = (w) => {
    const { m, b } = layers(w), all = 49 * (m + b * Math.SQRT1_2) ** 2, t = w / 2, D0 = 147 / 2;
    const top = [[7, 2 + X, 1], [3.5, (2 + X) * (X / 2), 2]].reduce((s, [h, d, n]) => { const u = (m - 1) * h + d; return s + n * ((u + Math.sqrt(u * u + 2 * b * m * h * h)) / 2) ** 2; }, 0);
    return { plain: 1 - (m * (49 - 14 * (1 + X / 2)) + b * 24.5) / all, squared: 1 - 1 / w + (4 * m * (RHO - 0.5)) / (w * w), spectral: top / (D0 * (t * t - (1 - RHO) * t - (b * (RHO - 0.5)) / 2)), bar: 1 - 1 / w };
  };

  M0H.figure("heptagon-join", {
    shape: [1.8, 0.72],
    controls: {
      w: { type: "range", label: "ω", min: 2, max: TOP, value: 3 },
      weigh: { type: "choice", label: "Weigh", options: [["plain", "The entries"], ["squared", "Their squares"]], value: "squared" },
    },
    data: { entry, shares, X, RHO },
    make(ui) {
      "use strict";
      const { INK, GOLD, CYAN, RED, GREEN, rgba, near, line, dot, ring, text } = M0H, ALL = Array.from({ length: TOP + 1 }, (_, w) => (w > 1 ? shares(w) : null));
      let box = null, over = null, shown = [];
      return {
        change() { ui.settle(); },
        hover(x, y) { over = x === null || !box || x < box[0] - 12 || x > box[0] + box[1] + 12 || y < box[2] || y > box[3] ? null : M0H.clamp(Math.round(2 + ((x - box[0]) / box[1]) * (TOP - 2)), 2, TOP); return over !== null; },
        tap() { if (over) { ui.set("w", over); ui.settle(); } },
        key(k) { const by = { ArrowRight: 1, ArrowUp: 1, ArrowLeft: -1, ArrowDown: -1 }[k]; if (!by) return false; ui.set("w", M0H.clamp(ui.v.w + by, 2, TOP)); ui.settle(); return true; },
        frame(c, w, h, t, dt) {
          const W = ui.v.w, sq = ui.v.weigh === "squared", { m, b } = layers(W), n = 7 * (m + b), wide = w > 620, fs = M0H.clamp(w / 50, 13, 16);
          const side = wide ? Math.min(w * 0.38, h * 0.76) : Math.min(w * 0.72, h * 0.45), x0 = wide ? w * 0.07 : (w - side) / 2, y0 = wide ? h * 0.13 : h * 0.06, s = side / n, gap = s > 7 ? 1 : s > 4 ? 0.5 : 0, most = sq ? 4 : 2;
          text(c, `${n} × ${n} Gram matrix`, x0 + side / 2, y0 - fs * 0.8, fs * 0.92, rgba(INK, 0.8));
          for (let i = 0; i < n; i++) for (let j = 0; j < n; j++) {
            const { g, kept } = entry(W, i, j), v = (sq ? g * g : g) / most;
            c.fillStyle = kept ? rgba(CYAN, 0.08 + 0.85 * v) : rgba(RED, 0.08 + 0.75 * v); c.fillRect(x0 + j * s, y0 + i * s, Math.max(0.5, s - gap), Math.max(0.5, s - gap));
          }
          c.lineWidth = 1; c.strokeStyle = "rgba(7,6,15,.9)"; for (let k = 1; k < m + b; k++) { line(c, [x0, y0 + 7 * k * s], [x0 + side, y0 + 7 * k * s]); line(c, [x0 + 7 * k * s, y0], [x0 + 7 * k * s, y0 + side]); }
          const ky = y0 + side + fs * 1.1; c.fillStyle = CYAN; dot(c, x0 + side * 0.18, ky, 5); text(c, "edge, kept", x0 + side * 0.18 + 10, ky, fs * 0.9, INK, { align: "left" }); c.fillStyle = RED; dot(c, x0 + side * 0.62, ky, 5); text(c, "dropped", x0 + side * 0.62 + 10, ky, fs * 0.9, INK, { align: "left" });

          // kept share less the bar, for every ω
          const gx = wide ? w * 0.58 : w * 0.17, gw = wide ? w * 0.36 : w * 0.76, gy = wide ? h * 0.15 : h * 0.63, gh = wide ? h * 0.65 : h * 0.27, hi = sq ? 0.008 : 0.005, lo = sq ? -0.002 : -0.045, GX = (v) => gx + (gw * (v - 2)) / (TOP - 2), GY = (v) => gy + (gh * (hi - v)) / (hi - lo);
          box = [gx, gw, gy - 8, gy + gh + 14];
          for (const v of sq ? [0.002, 0.004, 0.006, 0.008] : [-0.04, -0.03, -0.02, -0.01]) { c.lineWidth = 1; c.strokeStyle = "rgba(245,241,232,.1)"; line(c, [gx, GY(v)], [gx + gw, GY(v)]); text(c, (v < 0 ? "−" : "") + Math.abs(v).toFixed(sq ? 3 : 2), gx - 8, GY(v), fs * 0.82, rgba(INK, 0.6), { align: "right" }); }
          c.lineWidth = 1.6; c.strokeStyle = GOLD; line(c, [gx, GY(0)], [gx + gw, GY(0)]); text(c, "0", gx - 8, GY(0), fs * 0.82, GOLD, { align: "right" });
          text(c, "share minus (1 − 1/ω)", gx + gw / 2, gy - fs * 0.9, fs * 0.92, rgba(INK, 0.8));
          for (const v of [2, 5, 10, 15, 20]) text(c, v === 2 ? "ω = 2" : String(v), GX(v), gy + gh + fs * 0.95, fs * 0.85, rgba(INK, 0.65));
          for (let v = 2; v <= TOP; v++) {
            const q = ALL[v], y = (shown[v] = near(shown[v], sq ? q.squared - q.bar : q.plain - q.bar, dt)), on = v === W;
            if (sq) { c.fillStyle = rgba(GREEN, on ? 1 : 0.6); dot(c, GX(v), GY(q.spectral - q.bar), on ? 5.5 : 3.5); }
            c.fillStyle = rgba(y > 0 ? CYAN : RED, on ? 1 : 0.7); dot(c, GX(v), M0H.clamp(GY(y), gy - 4, gy + gh + 4), on ? 5.5 : 3.5);
            if (on || v === over) { c.lineWidth = 1.2; c.strokeStyle = on ? INK : rgba(INK, 0.5); ring(c, GX(v), M0H.clamp(GY(y), gy - 4, gy + gh + 4), 9); }
          }
          if (sq) { const lx = gx + gw, ly = gy + fs * 1.1; text(c, "three eigenvalues", lx, ly, fs * 0.9, GREEN, { align: "right" }); text(c, "kept squares", lx, ly + fs * 1.3, fs * 0.9, CYAN, { align: "right" }); }
          const q = ALL[W], v = sq ? q.squared : q.plain, how = `${m} cycle layer${m > 1 ? "s" : ""}${b ? " and one loose layer" : ""}`;
          ui.read(`ω = ${W}, ${how}: the kept ${sq ? "squares" : "entries"} are ${(100 * v).toFixed(3)}% of the total, ${v > q.bar ? "above" : "below"} ${(100 * q.bar).toFixed(3)}%${sq ? `. Three eigenvalues hold ${(100 * q.spectral).toFixed(3)}%` : ""}`);
        },
      };
    },
  });
}
