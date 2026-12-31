/* Post 6. The Ṭūsī couple: a circle rolling inside one of twice its radius, and a point of its rim that never
   leaves a diameter. Then three couples a third of a turn apart, a rolling circle of the wrong size, and the
   same two turns made on a sphere. The large circle has radius 1 throughout. */
{
  const RAD = Math.PI / 180, SA = 3 / 5, CA = 4 / 5;   // the tilt on the sphere: a 3-4-5 angle, so its points can be checked exactly
  /** The marked point when the rolling circle has 1/n of the large radius: a sum of two turning arms. */
  const roll = (n, a) => [((n - 1) * Math.cos(a) + Math.cos((n - 1) * a)) / n, ((n - 1) * Math.sin(a) - Math.sin((n - 1) * a)) / n];
  /** Turn by q about the tilted axis, then by a about the pole: [along the great circle, off it, up]. */
  const onSphere = (a, q = -2 * a) => {
    const x = CA * SA * Math.cos(q) - SA * CA, y = SA * Math.sin(q), z = SA * SA * Math.cos(q) + CA * CA, c = Math.cos(a), s = Math.sin(a);
    return [-(s * x + c * y), c * x - s * y, z];
  };
  const third = (a) => [0, 1, 2].map((k) => Math.cos(a + (k * 2 * Math.PI) / 3));

  M0H.figure("tusi-coupler", {
    shape: [1.9, 0.84],
    controls: {
      show: { type: "choice", label: "What rolls", options: [["one", "Half the size"], ["three", "Three at once"], ["third", "A third of the size"], ["sphere", "On a sphere"]], value: "one" },
      phase: { type: "range", label: "Phase", min: 0, max: 360, step: 5, value: 40, show: (v) => `${v}°` },
    },
    data: { roll, onSphere, third },
    make(ui) {
      "use strict";
      const { TAU, INK, GOLD, CYAN, VIOLET, rgba, line, dot, ring, text } = M0H, HUES = [GOLD, CYAN, VIOLET];
      let dial = null, plot = null;
      const degrees = (t) => (ui.v.phase + t * 30) % 360;
      const go = (d) => { ui.set("phase", ((Math.round(d / 5) * 5) % 360 + 360) % 360); ui.restart(); };
      const spot = (x, y) => {   // the phase under the pointer, on the dial or on the graph
        if (dial && Math.hypot(x - dial[0], y - dial[1]) < dial[2] * 1.08) return Math.atan2(dial[1] - y, x - dial[0]) / RAD;
        if (plot && x >= plot[0] && x <= plot[0] + plot[2] && y >= plot[1] && y <= plot[1] + plot[3]) return ((x - plot[0]) / plot[2]) * 355;
        return null;
      };
      const fixed = (v, n = 3) => { const s = Math.abs(v).toFixed(n); return (v < 0 && Number(s) ? "−" : "") + s; };

      return {
        moves: true, still: 0,
        step: (t) => t + 0.5,
        change() { ui.restart(); },
        hover: (x, y) => x !== null && spot(x, y) !== null,
        tap(x, y) { const d = spot(x, y); if (d !== null) go(d); },
        key(k) { const by = { ArrowRight: 5, ArrowUp: 5, ArrowLeft: -5, ArrowDown: -5 }[k]; if (!by) return false; go(ui.v.phase + by); return true; },
        frame(c, w, h, t) {
          const show = ui.v.show, deg = degrees(t), a = deg * RAD, wide = w > 620, fs = M0H.clamp(w / 50, 13, 16);
          const R = wide ? Math.min(w * 0.2, h * 0.41) : Math.min(w * 0.38, h * 0.29), cx = wide ? w * 0.26 : w / 2, cy = wide ? h * 0.5 : h * 0.33;
          const X = (v) => cx + R * v, Y = (v) => cy - R * v, n = show === "third" ? 3 : 2;
          dial = [cx, cy, R];
          const path = (f, hue, width, from = 0, to = TAU) => { c.lineWidth = width; c.strokeStyle = hue; c.beginPath(); for (let i = 0; i <= 144; i++) { const p = f(from + ((to - from) * i) / 144); c[i ? "lineTo" : "moveTo"](X(p[0]), Y(p[1])); } c.stroke(); };
          c.fillStyle = "rgba(170,165,255,.05)"; dot(c, cx, cy, R); c.lineWidth = 1.6; c.strokeStyle = "rgba(220,214,255,.55)"; ring(c, cx, cy, R);
          let said, series;

          if (show === "sphere") {
            const [x, y] = onSphere(a);
            c.lineWidth = 1; c.strokeStyle = "rgba(245,241,232,.25)"; c.setLineDash([4, 6]); line(c, [X(-1), cy], [X(1), cy]); c.setLineDash([]);
            path((q) => onSphere(a, q), rgba(CYAN, 0.75), 1.6); path((q) => onSphere(q), rgba(GOLD, 0.85), 2.2);
            c.fillStyle = INK; dot(c, cx, cy, 3); c.fillStyle = GOLD; dot(c, X(x), Y(y), 7);
            text(c, "seen from above the pole", cx, cy + R + fs, fs * 0.85, rgba(INK, 0.65));
            series = [[(q) => onSphere(q)[0], INK, "along"], [(q) => onSphere(q)[1], GOLD, "off the great circle"]];
            said = `Phase ${Math.round(deg)}°: ${fixed(x)} along the great circle and ${fixed(y)} off it. The path is a thin figure eight`;
          } else {
            const all = show === "three" ? [0, 1, 2] : [0];
            path((q) => roll(n, q), rgba(show === "three" ? INK : GOLD, 0.5), show === "third" ? 2.2 : 3);
            all.forEach((k) => {
              const b = a + (k * TAU) / 3, d = 1 - 1 / n, o = [X(d * Math.cos(b)), Y(d * Math.sin(b))], p = roll(n, b), hue = HUES[k];
              c.fillStyle = rgba(hue, 0.07); dot(c, o[0], o[1], R / n); c.lineWidth = 1.6; c.strokeStyle = rgba(hue, 0.75); ring(c, o[0], o[1], R / n);
              c.lineWidth = 2; c.strokeStyle = rgba(hue, 0.8); line(c, [cx, cy], o); line(c, o, [X(p[0]), Y(p[1])]);
              c.fillStyle = hue; dot(c, o[0], o[1], 3); c.fillStyle = "#07060f"; dot(c, X(p[0]), Y(p[1]), 9); c.fillStyle = hue; dot(c, X(p[0]), Y(p[1]), 7);
            });
            c.fillStyle = INK; dot(c, cx, cy, 3);
            const [x, y] = roll(n, a);
            if (show === "three") {
              const v = third(a); series = [0, 1, 2].map((k) => [(q) => third(q)[k], HUES[k], ""]);
              said = `Phase ${Math.round(deg)}°: ${v.map((q) => fixed(q)).join(", ")}. They add to 0 and their squares add to 3/2`;
            } else {
              series = [[(q) => roll(n, q)[0], GOLD, "along"], [(q) => roll(n, q)[1], CYAN, "off the line"]];
              said = `Phase ${Math.round(deg)}°: the point is ${fixed(x)} along the diameter and ${fixed(y)} off it${n === 3 ? ". Its path has three corners" : ""}`;
            }
          }

          // the same motion against the phase
          const gx = wide ? w * 0.54 : w * 0.09, gw = wide ? w * 0.41 : w * 0.82, gy = wide ? h * 0.16 : h * 0.7, gh = wide ? h * 0.62 : h * 0.2, GX = (d) => gx + (gw * d) / 360, GY = (v) => gy + (gh * (1 - v)) / 2;
          plot = [gx, gy, gw, gh];
          c.lineWidth = 1; c.strokeStyle = "rgba(245,241,232,.12)"; for (const v of [-1, 0, 1]) line(c, [gx, GY(v)], [gx + gw, GY(v)]);
          for (const d of [0, 120, 240, 360]) { line(c, [GX(d), gy], [GX(d), gy + gh]); text(c, `${d}°`, GX(d), gy + gh + fs * 0.95, fs * 0.85, rgba(INK, 0.65)); }
          let tx = gx;
          series.forEach(([f, hue, name]) => {
            c.lineWidth = 2.2; c.strokeStyle = hue; c.beginPath(); for (let i = 0; i <= 120; i++) c[i ? "lineTo" : "moveTo"](GX(i * 3), GY(f(i * 3 * RAD))); c.stroke();
            c.fillStyle = "#07060f"; dot(c, GX(deg), GY(f(a)), 7); c.fillStyle = hue; dot(c, GX(deg), GY(f(a)), 5);
            if (name) { text(c, name, tx, gy - fs * 0.9, fs * 0.95, hue, { align: "left" }); tx += c.measureText(name).width + fs * 1.4; }
          });
          if (show === "three") text(c, "three points on one diameter", gx, gy - fs * 0.9, fs * 0.95, INK, { align: "left" });
          ui.read(said);
        },
      };
    },
  });
}
