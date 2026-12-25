/* Post 8. One number λ inside the unit circle, applied again and again, with a push of 1 every P steps. The settled size
   is 1/|1 − λ^P|, so the best wait is the power of λ that lands closest to 1. The disc is coloured by that wait. On
   the real line it is 1 on the right and 2 on the left. */
{
  const LONG = 12, PACE = 1.6, power = (r, a, P) => { const s = r ** P; return [s * Math.cos(a * P), s * Math.sin(a * P)]; }, gap = (r, a, P) => { const [x, y] = power(r, a, P); return Math.hypot(1 - x, y); }, size = (r, a, P) => 1 / gap(r, a, P);
  /** The wait with the largest settled size, the shortest one if two are level. */
  const best = (r, a, top = LONG) => { let b = 1; for (let P = 2; P <= top; P++) if (gap(r, a, P) < gap(r, a, b) - 1e-12) b = P; return b; };
  /** The upper half of the disc in rows of cells, n to the radius, as runs [row, from, to, wait] of one colour. */
  const drawn = {}, map = (n) => (drawn[n] ||= Array.from({ length: n }, (_, j) => {
    const y = (j + 0.5) / n, end = Math.sqrt(1 - y * y), runs = []; let from = 0, last = 0;
    for (let i = -n; i <= n; i++) { const x = (i + 0.5) / n, b = i < n && Math.abs(x) <= end ? nearest(x, y) : 0; if (b === last) continue; if (last) runs.push([j, from, i, last]); last = b; from = i; }
    return runs;
  }).flat());
  const nearest = (x, y) => { let u = 1, v = 0, b = 0, least = Infinity; for (let P = 1; P <= LONG; P++) { [u, v] = [u * x - v * y, u * y + v * x]; const d = (1 - u) ** 2 + v * v; if (d < least - 1e-12) { least = d; b = P; } } return b; };
  const SHADES = ["#ff6b8b", "#ffd166", "#67e8f9", "#9be564", "#c4a1ff", "#ffa07a", "#5b8def", "#f29bd4", "#3fb8a0", "#d6c26a", "#8f7bd9", "#b0c4c9"];

  M0H.figure("real-multiplier-obstruction", {
    shape: [1.8, 0.7],
    controls: {
      line: { type: "choice", label: "Multiplier", options: [["any", "Any complex number"], ["real", "Real numbers only"]], value: "any" },
      a: { type: "range", label: "Angle", min: -180, max: 180, step: 3, value: 120, show: (v) => `${String(v).replace("-", "−")}°` },
      r: { type: "range", label: "Size of λ", min: 5, max: 98, value: 90, show: (v) => (v / 100).toFixed(2) },
    },
    data: { power, size, best, nearest, LONG },
    make(ui) {
      "use strict";
      const { TAU, INK, GOLD, rgba, clamp, line, dot, ring, text } = M0H; let disc = null, chart = null, held = 0; const real = () => ui.v.line === "real", snap = () => { if (real() && ui.v.a % 180) ui.set("a", Math.abs(ui.v.a) > 90 ? 180 : 0); };
      const wait = (x, y) => (chart && x >= chart[0] && x < chart[0] + chart[2] && y >= chart[1] && y <= chart[1] + chart[3] ? 1 + Math.floor((LONG * (x - chart[0])) / chart[2]) : 0), within = (x, y) => !!disc && Math.hypot(x - disc[0], y - disc[1]) <= disc[2] * 1.04; snap();
      return {
        moves: true, still: 1.5 / PACE,
        step(t) { held = 0; return (Math.floor(t * PACE + 1e-6) + 1) / PACE; },
        change() { held = 0; snap(); ui.restart(); },
        hover: (x, y) => x !== null && (within(x, y) || wait(x, y) > 0),
        tap(x, y) {
          const P = wait(x, y); if (P) { held = held === P ? 0 : P; return; } if (!within(x, y)) return;
          const u = (x - disc[0]) / disc[2], v = real() ? 0 : (disc[1] - y) / disc[2]; ui.set("r", clamp(Math.round(100 * Math.hypot(u, v)), 5, 98)); ui.set("a", clamp(3 * Math.round((Math.atan2(v, u) * 60) / Math.PI), -180, 180)); held = 0; ui.restart();
        },
        key(k) {
          const turn = { ArrowLeft: 3, ArrowRight: -3 }[k], grow = { ArrowUp: 2, ArrowDown: -2 }[k]; if (!turn && !grow) return false; held = 0;
          if (grow) ui.set("r", clamp(ui.v.r + grow, 5, 98)); else ui.set("a", real() ? (ui.v.a ? 0 : 180) : ui.v.a + turn > 180 ? -177 : ui.v.a + turn < -180 ? 177 : ui.v.a + turn); ui.restart(); return true;
        },
        frame(c, w, h, t) {
          const r = ui.v.r / 100, a = (ui.v.a * Math.PI) / 180, wide = w > 620, fs = clamp(w / 50, 13, 16), R = wide ? Math.min(w * 0.215, h * 0.41) : Math.min(w * 0.4, h * 0.265), cx = wide ? w * 0.25 : w / 2, cy = wide ? h * 0.5 : h * 0.31, X = (z) => [cx + R * z[0], cy - R * z[1]], P = held || 1 + (Math.floor(t * PACE + 1e-6) % LONG), win = best(r, a), dim = real(); disc = [cx, cy, R];
          // every λ in the disc, coloured by the wait it likes best; the lower half mirrors the upper one
          const u = 2, n = Math.ceil(R / u); c.globalAlpha = dim ? 0.12 : 0.42;
          for (const [j, from, to, b] of map(n)) { c.fillStyle = SHADES[b - 1]; for (const s of [-(j + 1), j]) c.fillRect(cx + (from * R) / n, cy + (s * R) / n, ((to - from) * R) / n, R / n); }
          c.globalAlpha = 1; c.lineWidth = 1.4; c.strokeStyle = rgba(INK, 0.6); ring(c, cx, cy, R); c.lineWidth = 3.5; c.strokeStyle = SHADES[1]; line(c, X([-1, 0]), X([0, 0])); c.strokeStyle = SHADES[0]; line(c, X([0, 0]), X([1, 0]));
          // the powers of λ, and how far the current one is from 1
          const z = Array.from({ length: LONG + 1 }, (_, i) => X(power(r, a, i))), one = z[0]; c.lineWidth = 1.3; c.strokeStyle = rgba(INK, 0.75); c.beginPath(); z.forEach((p, i) => c[i ? "lineTo" : "moveTo"](...p)); c.stroke();
          z.forEach((p, i) => { if (!i) return; c.fillStyle = "#07060f"; dot(c, ...p, 5); c.fillStyle = i === win ? SHADES[win - 1] : INK; dot(c, ...p, 3.4); }); c.lineWidth = 3; c.strokeStyle = GOLD; line(c, one, z[P]); c.fillStyle = "#07060f"; dot(c, ...one, 7); c.fillStyle = GOLD; dot(c, ...one, 5);
          c.fillStyle = "#07060f"; dot(c, ...z[P], 9); c.fillStyle = SHADES[P - 1]; dot(c, ...z[P], 7); c.lineWidth = 2; c.strokeStyle = INK; ring(c, ...z[1], 10); text(c, "λ", z[1][0] + (z[1][0] < cx - R * 0.9 ? 18 : -18), z[1][1] - 12, fs * 1.2, INK, { italic: true }); text(c, "1", one[0] + 13, one[1], fs, GOLD);
          if (!dim) for (const [b, x, y] of [[1, 0.42, 0.3], [2, -0.6, 0.17], [3, -0.55, 0.6], [4, 0, 0.8]]) { const p = X([x, y]); c.fillStyle = "rgba(7,6,15,.72)"; dot(c, p[0], p[1], fs * 0.72); text(c, String(b), p[0], p[1] + 0.5, fs, INK); }
          text(c, dim ? "only the real line is allowed" : "colour: the best wait", cx, cy + R + fs * 1.3, fs * 0.92, rgba(INK, 0.85));

          // the settled size for each wait
          const px = wide ? w * 0.555 : w * 0.1, pw = wide ? w * 0.41 : w * 0.85, py = wide ? h * 0.17 : h * 0.7, ph = wide ? h * 0.62 : h * 0.2, all = Array.from({ length: LONG }, (_, i) => size(r, a, i + 1)), hi = Math.max(1.6, ...all) * 1.12, q = pw / LONG, Y = (v) => py + ph * (1 - v / hi); chart = [px, py, pw, ph];
          text(c, "settled size for each wait", px + pw / 2, py - fs * 1.1, fs * 0.95, INK); c.lineWidth = 1; c.strokeStyle = rgba(INK, 0.3); c.setLineDash([4, 5]); line(c, [px, Y(1)], [px + pw, Y(1)]); c.setLineDash([]); text(c, "1", px - 8, Y(1), fs * 0.85, rgba(INK, 0.7), { align: "right" });
          all.forEach((v, i) => { const x = px + i * q, on = i + 1 === win; c.fillStyle = rgba(SHADES[i], on ? 1 : 0.4); c.fillRect(x + q * 0.14, Y(v), q * 0.72, py + ph - Y(v)); if (i + 1 === P) { c.lineWidth = 2; c.strokeStyle = GOLD; c.strokeRect(x + q * 0.14, Y(v), q * 0.72, py + ph - Y(v)); } text(c, String(i + 1), x + q / 2, py + ph + fs * 0.9, fs * 0.88, on ? INK : rgba(INK, 0.65)); if (on) text(c, v.toFixed(2), x + q / 2, Y(v) - fs * 0.65, fs * 0.92, INK); });
          text(c, "steps between pushes", px + pw / 2, py + ph + fs * 2.2, fs * 0.9, rgba(INK, 0.8));
          const flat = ui.v.a % 180 === 0, l = flat ? `λ = ${ui.v.a ? "−" : ""}${r.toFixed(2)} is real` : `|λ| = ${r.toFixed(2)} at ${String(ui.v.a).replace("-", "−")}°`;
          ui.read(`${l}. The best wait is ${win}, with size ${size(r, a, win).toFixed(2)}. ${flat ? (ui.v.a ? "Every wait of 3 or more is worse than 2" : "Every longer wait is worse") : win > 2 ? "No real multiplier has a best wait of 3 or more" : "At this size the turning doesn't reach a longer wait"}`);
        },
      };
    },
  });
}
