/* Post 7. A unit arrow s that turns about a field n and leans towards it, one exact rotation at a time. Both ends of
   the field axis stand still, and so does every other length along it. The state is kept on a grid of step 2^-15
   in four ways. With a steady field the chart shows the distance to n, with a changing one the squared length lost. */
{
  const ONE = 32768, TOP = 12, N = [2 / 3, 2 / 3, 1 / 3], POLES = [N, [-2 / 7, 3 / 7, 6 / 7], [4 / 9, -4 / 9, 7 / 9]];
  const STARTS = { side: [48 / 53, -8 / 53, 21 / 53], far: N.map((x) => -x), short: [1 / 2, 1 / 2, 1 / 4] };
  const dot3 = (a, b) => a[0] * b[0] + a[1] * b[1] + a[2] * b[2], cross = (a, b) => [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]];
  /** One step: the rotation by the vector n/4 + (s × n)/4, by Rodrigues' formula. It keeps the length of s. */
  const turn = (s, n) => { const c = cross(s, n), o = n.map((x, i) => (x + c[i]) / 4), k = 2 / (1 + dot3(o, o)), u = cross(o, s), v = cross(o, u); return s.map((x, i) => x + k * (u[i] + v[i])); };
  const nearest = (x) => Math.max(-ONE, Math.min(ONE - 1, Math.floor(x * ONE + 0.5))) / ONE;
  const KEEP = {
    none: (s) => s, cut: (s) => s.map((x) => Math.trunc(x * ONE) / ONE), near: (s) => s.map(nearest),
    renew: (s) => { const v = s.map(nearest), l = Math.sqrt(dot3(v, v)); return v.map((x) => x / l); },
  };
  const orbit = (start, field, keep, steps = 4096) => { const out = [STARTS[start]]; for (let k = 1; k <= steps; k++) out.push(KEEP[keep](turn(out[k - 1], field === "steady" ? N : POLES[k % 3]))); return out; };
  const away = (s) => Math.hypot(s[0] - N[0], s[1] - N[1], s[2] - N[2]), lost = (s) => 1 - dot3(s, s);
  /** The factor q on the cap that starts at height z = s·n, and the error δ of rounding followed by renormalising. */
  const cap = (z) => Math.sqrt(1 - ((3 / 8) * (1 + z)) / (1 + 1 / 8)), DELTA = (2 * Math.sqrt(3)) / ONE;

  M0H.figure("llg-sphere-cap", {
    shape: [1.8, 0.74],
    controls: {
      field: { type: "choice", label: "Field", options: [["steady", "Steady field"], ["switch", "Changing field"]], value: "switch" },
      keep: { type: "choice", label: "How each step is stored", options: [["none", "No rounding"], ["cut", "Cut off"], ["near", "To nearest"], ["renew", "To nearest, length reset"]], value: "cut" },
      start: { type: "choice", label: "Start", options: [["side", "From the side"], ["far", "At the far pole"], ["short", "On the axis, ¾ long"]], value: "side" },
      k: { type: "range", label: "Steps", min: 0, max: TOP, value: TOP, show: (v) => String(2 ** v) },
    },
    data: { turn, orbit, away, lost, cap, DELTA, STARTS, POLES },
    make(ui) {
      "use strict";
      const { TAU, INK, GOLD, CYAN, RED, GREEN, VIOLET, rgba, clamp, line, dot, ring, text } = M0H, NAMES = { cut: "cut off", near: "to nearest", renew: "length reset", none: "no rounding" }, HUE = { cut: RED, near: CYAN, renew: GREEN, none: VIOLET };
      const e1 = (() => { const v = STARTS.side, z = dot3(v, N), u = v.map((x, i) => x - z * N[i]), l = Math.sqrt(dot3(u, u)); return u.map((x) => x / l); })(), e2 = cross(N, e1), place = (s) => [dot3(s, e1), dot3(s, N), dot3(s, e2)];
      let O, box = null;
      const load = () => { O = Object.fromEntries(Object.keys(KEEP).map((m) => [m, orbit(ui.v.start, ui.v.field, m)])); };
      const power = (t) => Math.min(TOP, (ui.v.k + 0.8 * t) % (TOP + 5)), sci = (v) => { if (v < 1e-12) return "0"; if (v >= 0.01) return v.toFixed(3); const e = Math.floor(Math.log10(v)); return `${(v / 10 ** e).toFixed(2)}·10${[...String(-e)].reduce((s, d) => s + "⁰¹²³⁴⁵⁶⁷⁸⁹"[d], "⁻")}`; };
      load();
      return {
        moves: true, still: 0, turns: true,
        change(k) { if (k !== "k") load(); ui.restart(); },
        step: (t) => { const p = (ui.v.k + 0.8 * t) % (TOP + 5); return t + ((p >= TOP - 1e-9 ? TOP + 5 : Math.floor(p + 1e-9) + 1) - p) / 0.8; },
        hover: (x, y) => x !== null && !!box && x >= box[0] && x <= box[0] + box[2] && y >= box[1] && y <= box[1] + box[3],
        tap(x, y) { if (this.hover(x, y)) { const u = (x - box[0]) / box[2]; ui.set("k", clamp(Math.round(ui.v.field === "steady" ? u * TOP : Math.log2(Math.max(1, u * 4096))), 0, TOP)); ui.restart(); } },
        frame(c, w, h, t) {
          const steady = ui.v.field === "steady", keep = ui.v.keep, start = ui.v.start, path = O[keep], K = Math.round(2 ** power(t)), s = path[K], wide = w > 620, fs = clamp(w / 50, 13, 16);
          const R = wide ? Math.min(w * 0.2, h * 0.4) : Math.min(w * 0.36, h * 0.255), cx = wide ? w * 0.24 : w / 2, cy = wide ? h * 0.5 : h * 0.29, far = 5;
          const at = M0H.view(2 * cx, 2 * cy, R, 0.5 + ui.yaw, 0.32 + ui.pitch, far), P = (v) => at(place(v)), rim = (R * far) / Math.sqrt(far * far - 1);
          c.fillStyle = "rgba(170,165,255,.06)"; dot(c, cx, cy, rim); c.lineWidth = 1.4; c.strokeStyle = "rgba(220,214,255,.5)"; ring(c, cx, cy, rim);
          /** A circle of height z about the field axis, the far half fainter. */
          const parallel = (z, hue, a, width) => { const r = Math.sqrt(Math.max(0, 1 - z * z)); for (let i = 0; i < 72; i++) { const [p, q] = [i, i + 1].map((j) => at([r * Math.cos((j * TAU) / 72), z, r * Math.sin((j * TAU) / 72)])); c.lineWidth = width; c.strokeStyle = rgba(hue, p[2] > 1 ? a : a * 0.35); line(c, p, q); } };
          for (const z of [-0.7, 0, 0.7]) parallel(z, INK, 0.22, 1);
          const z0 = dot3(STARTS[start], N), bound = steady && start === "side"; if (bound) parallel(z0, GOLD, 0.8, 1.8);
          const n = P(N), m = P(STARTS.far), out = P(N.map((x) => 1.28 * x)); c.lineWidth = 1.2; c.strokeStyle = rgba(GOLD, 0.45); c.setLineDash([4, 5]); line(c, m, n); c.setLineDash([]);
          if (steady) { c.lineWidth = 2.4; c.strokeStyle = GOLD; line(c, n, out); }
          else POLES.forEach((q, i) => { const a = P(q), b = P(q.map((x) => 1.28 * x)), on = i === K % 3; c.lineWidth = on ? 2.6 : 1.2; c.strokeStyle = rgba(GOLD, on ? 1 : 0.4); line(c, a, b); });
          const from = steady ? 0 : Math.max(0, K - 45), to = steady ? Math.min(K, 60) : K, hue = HUE[keep];
          for (let i = from + 1; i <= to; i++) { const p = P(path[i - 1]), q = P(path[i]); c.lineWidth = 1.5; c.strokeStyle = rgba(hue, (q[2] > 1 ? 0.75 : 0.35) * (steady ? 1 : 0.25 + (0.75 * (i - from)) / (to - from))); line(c, p, q); if (steady && i < 22) { c.fillStyle = rgba(hue, 0.9); dot(c, q[0], q[1], 2.2); } }
          for (const [p, on, name] of [[n, true, "n"], [m, false, "−n"]]) { c.fillStyle = "#07060f"; dot(c, p[0], p[1], 7); c.lineWidth = 1.8; c.strokeStyle = GOLD; if (on) { c.fillStyle = GOLD; dot(c, p[0], p[1], 5); } else ring(c, p[0], p[1], 5); text(c, name, p[0] + 15, p[1] + (on ? 2 : 6), fs, GOLD, { align: "left" }); }
          const o = P([0, 0, 0]), tip = P(s); c.lineWidth = 2.6; c.strokeStyle = INK; line(c, o, tip); c.fillStyle = "#07060f"; dot(c, tip[0], tip[1], 8); c.fillStyle = INK; dot(c, tip[0], tip[1], 6);
          text(c, `length ${Math.sqrt(dot3(s, s)).toFixed(4)}`, cx, cy + rim + fs * 1.2, fs, INK);

          // the chart: how far from n, on log scales, or how much squared length has gone
          const gx = wide ? w * 0.565 : w * 0.16, gw = wide ? w * 0.36 : w * 0.76, gy = wide ? h * 0.16 : h * 0.66, gh = wide ? h * 0.64 : h * 0.25; box = [gx, gy, gw, gh];
          const top = steady ? 0.5 : Math.max(0.2, ...Object.values(O).map((q) => Math.max(lost(q[0]), lost(q[4096])) * 1.15)), GX = (k) => gx + (steady ? (gw * Math.log2(Math.max(1, k))) / TOP : (gw * k) / 4096), GY = (v) => (steady ? gy + (gh * (top - clamp(Math.log10(Math.max(v, 1e-9)), -5.5, 0.5))) / 6 : gy + gh * (1 - clamp(v, 0, top) / top));
          text(c, steady ? "distance from n" : "squared length lost", gx, gy - fs * 1.1, fs * 0.95, rgba(INK, 0.85), { align: "left" });
          c.lineWidth = 1;
          for (const v of steady ? [0, -1, -2, -3, -4, -5] : top > 0.3 ? [0, 0.2, 0.4] : [0, 0.05, 0.1, 0.15]) { const y = GY(steady ? 10 ** v : v); c.strokeStyle = "rgba(245,241,232,.12)"; line(c, [gx, y], [gx + gw, y]); text(c, steady ? (v ? `10${"⁰⁻¹⁻²⁻³⁻⁴⁻⁵".match(/⁻?./g)[-v]}` : "1") : `${Math.round(v * 100)}%`, gx - 7, y, fs * 0.82, rgba(INK, 0.65), { align: "right" }); }
          for (const k of steady ? [1, 16, 256, 4096] : [0, 1024, 2048, 3072, 4096]) text(c, String(k), GX(k), gy + gh + fs, fs * 0.82, rgba(INK, 0.65));
          text(c, "steps", gx + gw / 2, gy + gh + fs * 2.2, fs * 0.9, rgba(INK, 0.8));
          const f = steady ? away : lost, ks = steady ? Array.from({ length: 145 }, (_, i) => Math.round(2 ** (i / 12))) : Array.from({ length: 129 }, (_, i) => i * 32), curve = (q, end) => { c.beginPath(); ks.filter((k) => k <= end).concat(end).forEach((k, i) => c[i ? "lineTo" : "moveTo"](GX(k), GY(f(q[k])))); c.stroke(); };
          let floor = 0;
          if (bound) {
            const q = cap(z0), r = away(STARTS.side); floor = DELTA / (1 - q); const b = (k) => q ** k * r + floor;
            c.fillStyle = rgba(GOLD, keep === "renew" ? 0.13 : 0.05); c.beginPath(); c.moveTo(GX(1), gy + gh); ks.forEach((k) => c.lineTo(GX(k), GY(b(k)))); c.lineTo(gx + gw, gy + gh); c.closePath(); c.fill();
            c.lineWidth = 1.6; c.strokeStyle = rgba(GOLD, keep === "renew" ? 1 : 0.4); c.beginPath(); ks.forEach((k, i) => c[i ? "lineTo" : "moveTo"](GX(k), GY(b(k)))); c.stroke(); text(c, "δ/(1 − q)", gx + gw, GY(floor) - fs * 0.8, fs * 0.95, GOLD, { align: "right" });
          }
          for (const q of ["cut", "near", "renew"]) if (q !== keep) { c.lineWidth = 1.2; c.strokeStyle = rgba(HUE[q], 0.35); curve(O[q], 4096); }
          c.lineWidth = 2.6; c.strokeStyle = hue; curve(path, K); c.fillStyle = "#07060f"; dot(c, GX(K), GY(f(s)), 7); c.fillStyle = hue; dot(c, GX(K), GY(f(s)), 5);
          if (!steady && start === "side") { text(c, "cut off", GX(3000), GY(lost(O.cut[3000])) - fs * 1.1, fs * 0.92, INK, { align: "right" }); text(c, "to nearest", GX(3300), GY(0) - fs * 0.9, fs * 0.92, INK, { align: "right" }); }
          const d = away(s), g = lost(s), said = `Step ${K}, ${NAMES[keep]}: `;
          ui.read(said + (steady ? (start === "far" && d > 1.99 ? "still at the far pole, which is a fixed point too" : start === "short" && Math.abs(d - 0.25) < 1e-3 ? "the length stays wrong, because nothing in the step corrects it" : `${sci(d)} from n${floor && keep === "renew" ? `, and the floor of the bound is ${sci(floor)}` : ""}`)
            : g < 1e-12 ? "no length is lost" : `${g < 0 ? "a gain of " : ""}${(100 * Math.abs(g)).toFixed(Math.abs(g) < 0.001 ? 4 : 1)}% of the squared length ${g < 0 ? "" : "is gone"}`));
        },
      };
    },
  });
}
