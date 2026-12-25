/* Post 7. Two runs of one rule whose gap is multiplied by q at each step, with an error of at most δ added. The next
   gap lies between qd - δ and qd + δ. Where the band meets the diagonal there is a gate at δ/|1 - q|: for q < 1 no
   gap stays above it, and for q > 1 no gap that is above it can come back. */
{
  const STEPS = 40, LIM = 1.2;
  const gate = (q, d) => (Math.abs(q - 1) < 1e-9 ? Infinity : d / Math.abs(1 - q));
  /** The largest and the smallest gap after k steps that errors of size δ allow. */
  const most = (q, d, g, k) => { for (let i = 0; i < k; i++) g = q * g + d; return g; }, least = (q, d, g, k) => { for (let i = 0; i < k; i++) g = Math.max(0, q * g - d); return g; };
  const run = (q, d, g, push, rand) => { const out = [g]; for (let k = 0; k < STEPS; k++) { g = push === "apart" ? q * g + d : push === "together" ? Math.max(0, q * g - d) : Math.abs(q * g + d * (2 * rand() - 1)); out.push(g); } return out; };

  M0H.figure("banach-escape-gate", {
    shape: [1.9, 0.72],
    controls: {
      q: { type: "range", label: "q", min: 50, max: 150, value: 80, show: (v) => (v / 100).toFixed(2) },
      d: { type: "range", label: "Error δ", min: 0, max: 10, value: 6, show: (v) => (v / 100).toFixed(2) },
      g: { type: "range", label: "First gap", min: 0, max: 20, value: 18, show: (v) => (v / 20).toFixed(2) },
      push: { type: "choice", label: "The errors push", options: [["apart", "Apart"], ["chance", "By chance"], ["together", "Together"]], value: "apart" },
    },
    data: { gate, most, least, run, STEPS },
    make(ui) {
      "use strict";
      const { INK, GOLD, CYAN, RED, GREEN, rgba, clamp, near, line, dot, text } = M0H;
      let a = null, b = null, now = {};
      const inside = (x, y, r) => r && x >= r[0] && x <= r[0] + r[2] && y >= r[1] && y <= r[1] + r[3];
      const move = (k, by, lo, hi) => { ui.set(k, clamp(ui.v[k] + by, lo, hi)); ui.settle(); };
      const read = () => ({ q: ui.v.q / 100, d: ui.v.d / 100, g: ui.v.g / 20, push: ui.v.push });   // the sliders hold whole numbers
      return {
        change() { ui.settle(); },
        hover: (x, y) => x !== null && !!(inside(x, y, a) || inside(x, y, b)),
        tap(x, y) { const v = inside(x, y, a) ? (LIM * (x - a[0])) / a[2] : inside(x, y, b) ? LIM * (1 - (y - b[1]) / b[3]) : null; if (v !== null) { ui.set("g", clamp(Math.round(v * 20), 0, 20)); ui.settle(); } },
        key(k) { if (k === "ArrowRight") move("q", 1, 50, 150); else if (k === "ArrowLeft") move("q", -1, 50, 150); else if (k === "ArrowUp") move("g", 1, 0, 20); else if (k === "ArrowDown") move("g", -1, 0, 20); else return false; return true; },
        frame(c, w, h, t, dt) {
          const V = read(), q = (now.q = near(now.q, V.q, dt)), d = (now.d = near(now.d, V.d, dt)), g = (now.g = near(now.g, V.g, dt)), wide = w > 620, fs = clamp(w / 50, 13, 16), G = gate(q, d), shrink = q < 1, hue = q < 1 ? GREEN : RED;
          const side = wide ? Math.min(w * 0.37, h * 0.72) : Math.min(w * 0.76, h * 0.42), ax = wide ? w * 0.08 : w * 0.15, ay = wide ? h * 0.13 : h * 0.06; a = [ax, ay, side, side];
          const bx = wide ? w * 0.57 : w * 0.15, bw = wide ? w * 0.38 : w * 0.78, by = wide ? ay : h * 0.62, bh = wide ? side : h * 0.29; b = [bx, by, bw, bh];
          const X = (v) => ax + (side * v) / LIM, Y = (v) => ay + side * (1 - v / LIM), TX = (k) => bx + (bw * k) / STEPS, TY = (v) => by + bh * (1 - Math.min(v, LIM * 1.02) / LIM);
          const seen = run(q, d, g, V.push, M0H.rng(11));

          // the next gap against this one
          c.save(); c.beginPath(); c.rect(ax, ay, side, side); c.clip();
          c.fillStyle = rgba(hue, 0.08); if (G < LIM) c.fillRect(shrink ? X(0) : X(G), ay, (side * (shrink ? G : LIM - G)) / LIM, side);
          c.fillStyle = "rgba(196,161,255,.2)"; c.beginPath(); c.moveTo(X(0), Y(d)); c.lineTo(X(LIM), Y(q * LIM + d)); c.lineTo(X(LIM), Y(q * LIM - d)); c.lineTo(X(0), Y(-d)); c.closePath(); c.fill();
          c.lineWidth = 1.6; c.strokeStyle = "rgba(196,161,255,.9)"; line(c, [X(0), Y(d)], [X(LIM), Y(q * LIM + d)]); line(c, [X(0), Y(-d)], [X(LIM), Y(q * LIM - d)]);
          c.strokeStyle = rgba(INK, 0.55); line(c, [X(0), Y(0)], [X(LIM), Y(LIM)]);
          c.lineWidth = 2; c.strokeStyle = CYAN; c.beginPath(); c.moveTo(X(seen[0]), Y(0)); for (let k = 1; k <= STEPS && seen[k - 1] < 3; k++) { c.lineTo(X(seen[k - 1]), Y(seen[k])); c.lineTo(X(seen[k]), Y(seen[k])); } c.stroke();
          if (G < LIM) { c.lineWidth = 2; c.strokeStyle = hue; c.setLineDash([5, 5]); line(c, [X(G), Y(0)], [X(G), Y(G)]); c.setLineDash([]); c.fillStyle = hue; dot(c, X(G), Y(G), 6); }
          c.restore();
          c.lineWidth = 1; c.strokeStyle = "rgba(245,241,232,.3)"; c.strokeRect(ax, ay, side, side); c.fillStyle = CYAN; dot(c, X(g), Y(0), 6);
          for (const v of [0, 0.5, 1]) { text(c, String(v), X(v), ay + side + fs, fs * 0.85, rgba(INK, 0.65)); text(c, String(v), ax - 7, Y(v), fs * 0.85, rgba(INK, 0.65), { align: "right" }); }
          text(c, "gap now", ax + side / 2, ay + side + fs * 2.2, fs * 0.92, rgba(INK, 0.85)); text(c, "gap one step later", ax, ay - fs * 0.85, fs * 0.92, rgba(INK, 0.85), { align: "left" }); text(c, "no change", X(0.62), Y(0.74), fs * 0.85, rgba(INK, 0.75), { align: "right" });

          // the gap against the number of steps
          const up = [g], down = [g]; for (let k = 1; k <= STEPS; k++) { up.push(Math.min(9, q * up[k - 1] + d)); down.push(Math.max(0, Math.min(9, q * down[k - 1] - d))); }
          c.save(); c.beginPath(); c.rect(bx, by - 3, bw + 6, bh + 6); c.clip();
          c.fillStyle = "rgba(196,161,255,.14)"; c.beginPath(); up.forEach((v, k) => c[k ? "lineTo" : "moveTo"](TX(k), TY(v))); for (let k = STEPS; k >= 0; k--) c.lineTo(TX(k), TY(down[k])); c.closePath(); c.fill();
          c.lineWidth = 2.4; c.strokeStyle = CYAN; c.beginPath(); seen.forEach((v, k) => c[k ? "lineTo" : "moveTo"](TX(k), TY(v))); c.stroke(); c.fillStyle = CYAN; seen.forEach((v, k) => { if (v <= LIM) dot(c, TX(k), TY(v), 2.6); });
          if (G < LIM) { c.lineWidth = 2; c.strokeStyle = hue; c.setLineDash([5, 5]); line(c, [bx, TY(G)], [bx + bw, TY(G)]); c.setLineDash([]); }
          c.restore();
          c.lineWidth = 1; c.strokeStyle = "rgba(245,241,232,.3)"; line(c, [bx, by], [bx, by + bh]); line(c, [bx, by + bh], [bx + bw, by + bh]);
          for (const k of [0, 10, 20, 30, 40]) text(c, String(k), TX(k), by + bh + fs, fs * 0.85, rgba(INK, 0.65)); for (const v of [0, 0.5, 1]) text(c, String(v), bx - 7, TY(v), fs * 0.85, rgba(INK, 0.65), { align: "right" });
          text(c, "gap after each step", bx, by - fs * 0.85, fs * 0.92, rgba(INK, 0.85), { align: "left" }); text(c, "steps", bx + bw / 2, by + bh + fs * 2.2, fs * 0.92, rgba(INK, 0.85));
          if (G < LIM * 0.96) text(c, shrink ? "δ/(1 − q)" : "δ/(q − 1)", bx + bw, TY(G) - fs * 0.85, fs, GOLD, { align: "right" });

          const e = gate(V.q, V.d), n = (v) => (v > 9999 ? "over 9999" : v.toFixed(3)), head = `q = ${V.q.toFixed(2)}`;
          ui.read(V.q === 1 ? `${head}: no gate. Errors that agree add up, to ${n(V.d * STEPS)} after ${STEPS} steps` : V.q < 1 ? `${head}: every gap is drawn towards ${n(e)} or less, and errors of ${V.d.toFixed(2)} can't hold it higher${V.g <= e ? "" : `. After ${STEPS} steps it is at most ${n(most(V.q, V.d, V.g, STEPS))}`}`
            : V.g > e ? `${head}: the gap ${V.g.toFixed(2)} is past the gate at ${n(e)}. After ${STEPS} steps it is at least ${n(least(V.q, V.d, V.g, STEPS))}, whatever the errors do` : `${head}: the gap ${V.g.toFixed(2)} isn't past the gate at ${n(e)}, so the errors can still hold it, or push it over`);
        },
      };
    },
  });
}
