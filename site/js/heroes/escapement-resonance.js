/* Post 7. A number z that shrinks by e^-γ and turns by ω at every step, and gets a push of 1 every P steps. With
   ω = 0 more pushes always give more. With one turn in 2h steps, a push every half turn meets the last one head on.
   The gauge puts z on a unit sphere and reads its largest coordinate against the typical one: never above √3. */
{
  const LONG = 40;
  /** The size just after a push, once the rhythm has settled, for a turn of `a` per step. */
  const steady = (g, a, P) => { const r = Math.exp(-g * P); return 1 / Math.sqrt((1 - r) ** 2 + 4 * r * Math.sin((a * P) / 2) ** 2); };
  /** The number itself, x steps after the first push. */
  const state = (g, a, P, x) => {
    const m = Math.floor(x / P + 1e-9), s = Math.max(0, x - m * P), pow = (n) => { const r = Math.exp(-g * n); return [r * Math.cos(a * n), r * Math.sin(a * n)]; }, mul = (u, v) => [u[0] * v[0] - u[1] * v[1], u[0] * v[1] + u[1] * v[0]];
    const top = pow((m + 1) * P), one = pow(P), p = [1 - top[0], -top[1]], q = [1 - one[0], -one[1]], d = q[0] ** 2 + q[1] ** 2; return mul(pow(s), [(p[0] * q[0] + p[1] * q[1]) / d, (p[1] * q[0] - p[0] * q[1]) / d]);
  };
  /** Shrunk by the most that pushes at this pace could add up to, and lifted onto the sphere. */
  const lift = (z, g, P) => { const k = 1 - Math.exp(-g * P), x = z[0] * k, y = z[1] * k; return [x, y, Math.sqrt(Math.max(0, 1 - x * x - y * y))]; };
  const crest = (s) => Math.max(...s.map(Math.abs)) / Math.sqrt(s.reduce((a, x) => a + x * x, 0) / s.length);

  M0H.figure("escapement-resonance", {
    shape: [1.8, 0.7],
    controls: {
      kind: { type: "choice", label: "Between pushes", options: [["turn", "It turns"], ["flat", "It only fades"]], value: "turn" },
      once: { type: "button", label: "Push every 2h" }, twice: { type: "button", label: "Push every h" },
      P: { type: "range", label: "Steps between pushes", min: 1, max: LONG, value: 12 },
      h: { type: "range", label: "Half turn h", min: 2, max: 16, value: 6 },
      g: { type: "range", label: "Fading γ", min: 1, max: 20, value: 3, show: (v) => (v / 100).toFixed(2) },
    },
    data: { steady, state, lift, crest },
    make(ui) {
      "use strict";
      const { TAU, INK, GOLD, CYAN, GREEN, RED, VIOLET, rgba, clamp, near, line, dot, ring, box, text } = M0H;
      let plot = null, scale = NaN; const angle = () => (ui.v.kind === "turn" ? Math.PI / ui.v.h : 0), pace = () => Math.max(2 * ui.v.h, 12) / 1.6;
      const set = (P) => { ui.set("P", clamp(P, 1, LONG)); ui.restart(); };
      return {
        moves: true, still: 400,
        step(t) { const n = Math.floor((t * pace()) / ui.v.P + 1e-6) + 1; return (n * ui.v.P) / pace(); },
        change() { ui.restart(); },
        press(k) { set(k === "once" ? 2 * ui.v.h : ui.v.h); },
        hover: (x, y) => x !== null && !!plot && x >= plot[0] - 6 && x <= plot[0] + plot[2] + 6 && y >= plot[1] && y <= plot[1] + plot[3],
        tap(x, y) { if (this.hover(x, y)) set(Math.round(1 + ((LONG - 1) * (x - plot[0])) / plot[2])); },
        key(k) { const by = { ArrowRight: 1, ArrowUp: 1, ArrowLeft: -1, ArrowDown: -1 }[k]; if (!by) return false; set(ui.v.P + by); return true; },
        frame(c, w, h, t, dt) {
          const { P, h: H, kind } = ui.v, g = ui.v.g / 100, a = angle(), wide = w > 620, fs = clamp(w / 50, 13, 16), x = t * pace(), z = state(g, a, P, x), size = steady(g, a, P);
          const R = wide ? Math.min(w * 0.18, h * 0.34) : Math.min(w * 0.33, h * 0.23), cx = wide ? w * 0.23 : w / 2, cy = wide ? h * 0.44 : h * 0.27; scale = near(scale, 1 / Math.max(size, 1), dt, 6);
          const X = (v) => cx + R * v * scale, Y = (v) => cy - R * v * scale;
          c.lineWidth = 1; c.strokeStyle = "rgba(245,241,232,.16)"; line(c, [cx - R * 1.12, cy], [cx + R * 1.12, cy]); line(c, [cx, cy - R * 1.12], [cx, cy + R * 1.12]);
          c.setLineDash([4, 5]); c.lineWidth = 1.4; c.strokeStyle = rgba(GOLD, 0.7); ring(c, cx, cy, R * size * scale); c.setLineDash([]); text(c, `settled size ${size.toFixed(2)}`, cx, cy - R * 1.12 - fs * 0.9, fs * 0.95, INK);
          const back = Math.min(x, Math.max(2.5 * P, 2 * H)), n = 260; let last = null;
          for (let i = 0; i <= n; i++) { const y = x - back + (back * i) / n, p = state(g, a, P, y), q = [X(p[0]), Y(p[1])]; if (last) { c.lineWidth = 1.8; c.strokeStyle = rgba(CYAN, 0.08 + (0.75 * i) / n); line(c, last, q); } last = q; }
          const since = x - Math.floor(x / P + 1e-9) * P, before = state(g, a, P, x - since), fresh = Math.max(0, 1 - since / Math.min(P, 6)); c.lineWidth = 4; c.strokeStyle = rgba(GOLD, 0.25 + 0.75 * fresh); line(c, [X(before[0] - 1), Y(before[1])], [X(before[0]), Y(before[1])]); c.fillStyle = rgba(GOLD, 0.25 + 0.75 * fresh); dot(c, X(before[0]), Y(before[1]), 4);
          c.lineWidth = 2; c.strokeStyle = INK; line(c, [cx, cy], [X(z[0]), Y(z[1])]); c.fillStyle = "#07060f"; dot(c, X(z[0]), Y(z[1]), 8); c.fillStyle = CYAN; dot(c, X(z[0]), Y(z[1]), 6);

          // the crest gauge: from 1, all three coordinates alike, to √3, all in one
          const k = crest(lift(z, g, P)), gw = Math.min(R * 2, w * 0.6), gx = cx - gw / 2, gy = wide ? h * 0.9 : cy + R * 1.12 + fs * 2.3, U = (v) => gx + (gw * (v - 1)) / (Math.sqrt(3) - 1);
          c.fillStyle = "rgba(245,241,232,.1)"; box(c, gx, gy - 4, gw, 8, 4); c.fill(); c.fillStyle = VIOLET; box(c, gx, gy - 4, Math.max(8, U(k) - gx), 8, 4); c.fill(); c.lineWidth = 2.4; c.strokeStyle = GOLD; line(c, [U(Math.sqrt(3)), gy - 10], [U(Math.sqrt(3)), gy + 10]);
          text(c, `crest on the sphere ${k.toFixed(2)}`, cx, gy - fs * 1.25, fs * 0.92, INK); text(c, "1", gx - 9, gy, fs * 0.9, rgba(INK, 0.75), { align: "right" }); text(c, "√3", gx + gw + 9, gy, fs * 0.95, INK, { align: "left" });

          // settled size against the time between pushes, for both kinds
          const px = wide ? w * 0.545 : w * 0.13, pw = wide ? w * 0.41 : w * 0.8, py = wide ? h * 0.13 : h * 0.68, ph = wide ? h * 0.68 : h * 0.24, hi = Math.log(1.3 * steady(g, 0, 1)), lo = Math.log(0.45), GX = (q) => px + (pw * (q - 1)) / (LONG - 1), GY = (v) => py + (ph * (hi - Math.log(v))) / (hi - lo); plot = [px, py, pw, ph];
          for (const v of [0.5, 1, 2, 5, 10, 20, 50, 100]) if (Math.log(v) < hi) { c.lineWidth = 1; c.strokeStyle = "rgba(245,241,232,.11)"; line(c, [px, GY(v)], [px + pw, GY(v)]); if (wide || ![2, 20, 0.5].includes(v)) text(c, String(v), px - 7, GY(v), fs * 0.82, rgba(INK, 0.65), { align: "right" }); }
          for (const q of [1, 10, 20, 30, 40]) text(c, String(q), GX(q), py + ph + fs * 0.95, fs * 0.82, rgba(INK, 0.65));
          text(c, "settled size", px, py - fs * 2, fs * 0.92, rgba(INK, 0.85), { align: "left" }); text(c, "steps between pushes", px + pw / 2, py + ph + fs * (wide ? 2.2 : 2), fs * 0.92, rgba(INK, 0.85));
          for (const [q, name] of [[H, "h"], [2 * H, "2h"]]) { c.lineWidth = 1; c.strokeStyle = rgba(GOLD, 0.5); c.setLineDash([3, 5]); line(c, [GX(q), py], [GX(q), py + ph]); c.setLineDash([]); text(c, name, GX(q), py - fs * 0.1, fs, GOLD, { base: "bottom" }); }
          for (const [name, turn, hue] of [["flat", 0, RED], ["turn", Math.PI / H, GREEN]]) {
            const on = kind === name, v = (q) => steady(g, turn, q); c.lineWidth = on ? 1.6 : 1; c.strokeStyle = rgba(hue, on ? 0.6 : 0.25); c.beginPath(); for (let q = 1; q <= LONG; q++) c[q > 1 ? "lineTo" : "moveTo"](GX(q), GY(v(q))); c.stroke(); c.fillStyle = rgba(hue, on ? 1 : 0.4); for (let q = 1; q <= LONG; q++) dot(c, GX(q), GY(v(q)), on ? 2.8 : 1.8);
            c.lineWidth = on ? 3 : 1.6; c.strokeStyle = rgba(hue, on ? 1 : 0.5); line(c, [GX(H), GY(v(H))], [GX(2 * H), GY(v(2 * H))]);
          }
          c.lineWidth = 2; c.strokeStyle = INK; ring(c, GX(P), GY(size), 8);
          const ly = py + fs * 1.1, lx = px + pw; for (const [i, name, hue] of [[0, "only fades", RED], [1, "turns", GREEN]]) { text(c, name, lx, ly + i * fs * 1.35, fs * 0.92, INK, { align: "right" }); c.fillStyle = hue; dot(c, lx - c.measureText(name).width - 10, ly + i * fs * 1.35, 4); }
          const r = Math.exp(-g * H), n2 = (v) => v.toFixed(2);
          ui.read(`Going from a push every ${H} steps to one every ${2 * H} multiplies the size by ${n2(kind === "turn" ? 1 / (1 - r) : 1 / (1 + r))} ${kind === "turn" ? "when it turns" : "when it only fades"}. Turning against fading: coth(γh/2) = ${n2((1 + r) / (1 - r))}`);
        },
      };
    },
  });
}
