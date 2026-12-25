/* Post 8. A few points around the origin and their mirror image. Each point carries an arrow, which turns and flips
   with the cloud, and numbers made from its distance to the origin, which don't. The determinant built from arrows and
   arrows can't tell the mirror image from the cloud. The one built from numbers and arrows changes its sign. */
{
  const CLOUDS = {
    2: { hand: [[3, 0], [-1, 2], [-2, -2]], flat: [[3, 3], [-1, -1], [-2, -2]], alike: [[2, 1], [-1, 1], [-2, -1], [1, -1]] },
    3: { hand: [[-2, -1, -1], [0, 0, -2], [1, 0, 2], [1, 1, 1]], flat: [[2, 0, 2], [-1, 2, -1], [-1, -1, -1], [0, -1, 0]], alike: [[1, 2, 3], [1, -2, -3], [-1, 2, -3], [-1, -2, 3]] },
  };
  const size2 = (v) => v.reduce((s, x) => s + x * x, 0), det = (M) => (M.length ? M[0].reduce((s, x, j) => s + (j % 2 ? -x : x) * det(M.slice(1).map((r) => r.filter((_, k) => k !== j))), 0) : 1);
  const moment = (A, B) => A[0].map((_, a) => B[0].map((_, b) => A.reduce((s, r, i) => s + r[a] * B[i][b], 0)));
  /** Numbers for each point: r², r⁴, r⁶, as many as there are dimensions. And a second arrow: the point times r². */
  const numbers = (X) => X.map((x) => x.map((_, a) => size2(x) ** (a + 1))), arrows = (X) => X.map((x) => x.map((v) => v * size2(x)));
  const one = (X) => det(moment(numbers(X), X)), two = (X) => det(moment(X, arrows(X)));
  /** Squeeze the first coordinate by m, from 1 to −1 for the mirror, then turn by a in the first two. */
  const move = (X, m, a) => X.map(([x, y, ...z]) => [m * x * Math.cos(a) - y * Math.sin(a), m * x * Math.sin(a) + y * Math.cos(a), ...z]);

  M0H.figure("chirality-reflection-blindness", {
    shape: [1.8, 0.72],
    controls: {
      d: { type: "choice", label: "Space", options: [["2", "Plane"], ["3", "Space"]], value: "3" },
      cloud: { type: "choice", label: "Cloud", options: [["hand", "Handed"], ["flat", "Flat"], ["alike", "Handed, corners alike"]], value: "hand" },
      mirror: { type: "toggle", label: "Mirror", value: false },
      turn: { type: "range", label: "Turn", min: -180, max: 180, step: 15, value: 0, show: (v) => `${String(v).replace("-", "−")}°` },
    },
    data: { CLOUDS, one, two, move, moment, numbers, arrows, det },
    make(ui) {
      "use strict";
      const { INK, GOLD, CYAN, RED, GREEN, VIOLET, rgba, clamp, near, line, dot, ring, box, text } = M0H; let m = ui.v.mirror ? -1 : 1, a = (ui.v.turn * Math.PI) / 180;
      const whole = (v) => { const r = Math.round(v); return r ? M0H.num(r).replace("-", "−") : "0"; };
      return {
        turns: true,
        change(k) { if (k === "mirror" || k === "turn") ui.settle(1.3); },
        frame(c, w, h, t, dt) {
          const d = +ui.v.d, X = CLOUDS[d][ui.v.cloud], wide = w > 620, fs = clamp(w / 50, 13, 16), goal = ui.v.mirror ? -1 : 1, aim = (ui.v.turn * Math.PI) / 180; m = near(m, goal, dt, 6); a = near(a, aim, dt, 8); if (Math.abs(m - goal) < 0.01) m = goal; if (Math.abs(a - aim) < 0.01) a = aim;
          const now = move(X, m, a), end = move(X, goal, aim), R = wide ? Math.min(w * 0.23, h * 0.4) : Math.min(w * 0.4, h * 0.27), cx = wide ? w * 0.27 : w / 2, cy = wide ? h * 0.5 : h * 0.3, reach = Math.sqrt(Math.max(...X.map(size2))) * 1.12;
          const flat = ([x, y]) => [cx + (R * x) / reach, cy - (R * y) / reach, 1], solid = M0H.view(2 * cx, 2 * cy, R, 0.55 + ui.yaw, 0.35 + ui.pitch, 5), at = d === 2 ? flat : ([x, y, z]) => solid([x / reach, y / reach, z / reach]), o = at([0, 0, 0]);
          // the mirror, seen as a line or a plane
          c.strokeStyle = rgba(VIOLET, 0.5); c.lineWidth = 1.4; const q = reach * (d === 2 ? 0.98 : 0.68);
          if (d === 2) { c.setLineDash([5, 6]); line(c, at([0, -q]), at([0, q])); c.setLineDash([]); } else { const f = [[0, -q, -q], [0, q, -q], [0, q, q], [0, -q, q]].map(at); c.beginPath(); f.forEach((p, i) => c[i ? "lineTo" : "moveTo"](p[0], p[1])); c.closePath(); c.fillStyle = rgba(VIOLET, 0.07); c.fill(); c.stroke(); }
          const pairs = X.flatMap((_, i) => X.map((_, j) => [i, j])).filter(([i, j]) => i < j && !(d === 2 && X.length === 4 && j - i === 2)), HUES = [CYAN, GOLD, GREEN, RED];
          if (m !== 1 || a) { c.lineWidth = 1.1; c.strokeStyle = rgba(INK, 0.28); c.setLineDash([3, 5]); for (const [i, j] of pairs) line(c, at(X[i]), at(X[j])); c.setLineDash([]); }
          c.lineWidth = 1.6; c.strokeStyle = rgba(INK, 0.55); for (const [i, j] of pairs) line(c, at(now[i]), at(now[j]));
          now.forEach((x, i) => { const p = at(x); c.lineWidth = 2.2; c.strokeStyle = rgba(HUES[i], 0.8); line(c, o, p); });
          now.map((x, i) => [at(x), i]).sort((p, r) => p[0][2] - r[0][2]).forEach(([p, i]) => { const r = clamp(10 * p[2], 8, 13); c.fillStyle = "#07060f"; dot(c, p[0], p[1], r + 1.5); c.fillStyle = HUES[i]; dot(c, p[0], p[1], r); text(c, String(Math.round(size2(X[i]))), p[0], p[1] + 0.5, r * 1.1, "#07060f"); });
          c.fillStyle = INK; dot(c, o[0], o[1], 2.5); text(c, "each point shows its squared distance r²", cx, wide ? h * 0.955 : cy + R * 1.14, fs * 0.9, rgba(INK, 0.8));

          // two gauges, each scaled to its own value for the cloud at the start
          const gx = wide ? w * 0.58 : w * 0.09, gw = wide ? w * 0.38 : w * 0.82, rows = [["numbers × arrows", one, CYAN], ["arrows × arrows", two, GOLD]];
          rows.forEach(([name, f, hue], i) => {
            const y = wide ? h * (0.3 + 0.36 * i) : h * (0.73 + 0.16 * i), full = f(X), v = full ? clamp(f(now) / Math.abs(full), -1.12, 1.12) : 0, mid = gx + gw / 2, to = mid + (v * gw) / 2.3, first = full ? mid + (Math.sign(full) * gw) / 2.3 : mid;
            text(c, name, gx, y - fs * 1.75, fs, hue, { align: "left" }); text(c, whole(f(m === goal && a === aim ? end : now)), gx + gw, y - fs * 1.75, fs * 1.1, INK, { align: "right" });
            c.fillStyle = "rgba(245,241,232,.08)"; box(c, gx, y - 7, gw, 14, 6); c.fill(); c.fillStyle = hue; box(c, Math.min(mid, to), y - 7, Math.abs(to - mid), 14, 4); c.fill();
            c.lineWidth = 1.5; c.strokeStyle = rgba(INK, 0.7); line(c, [mid, y - 12], [mid, y + 12]); c.lineWidth = 2; c.strokeStyle = INK; ring(c, first, y, 9); text(c, "0", mid, y + fs * 1.45, fs * 0.85, rgba(INK, 0.7)); if (full) text(c, "at the start", first, y + fs * 1.45, fs * 0.85, rgba(INK, 0.7), { align: full > 0 ? "right" : "left" });
          });
          const [p, r] = [one, two].map((f) => [whole(f(X)), whole(f(end))]), how = ui.v.mirror ? "In the mirror" : ui.v.turn ? "Turned" : "As it stands";
          ui.read(ui.v.cloud === "flat" ? `${how}: both are 0. A ${d === 3 ? "flat cloud can be turned over in space, so it" : "cloud on a line"} has no handedness to find`
            : ui.v.cloud === "alike" ? `${how}: numbers × arrows gives 0, although this cloud ${d === 3 ? "and its mirror image can't be turned into each other" : "can't be turned into its mirror image"}. A zero proves nothing`
            : !ui.v.mirror && !ui.v.turn ? `As it stands: numbers × arrows gives ${p[0]}, arrows × arrows gives ${r[0]}` : `${how}: numbers × arrows goes from ${p[0]} to ${p[1]}. Arrows × arrows ${r[0] === r[1] ? "stays" : "goes to"} ${r[1]}`);
        },
      };
    },
  });
}
