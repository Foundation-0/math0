/* Post 1. One class of seven twins in the blow-up of C₁₁, divided between the two sides of a cut. When its
   neighbours lie on opposite sides, each twin that crosses frees seven edges on one side and spoils seven on the
   other. When they lie on the same side, each twin that crosses spoils fourteen. Every count is taken from the edges. */
M0H.figure("split-class", {
  shape: [1.85, 0.86],
  controls: {
    where: { type: "choice", label: "Neighbouring classes", options: [["opposite", "Neighbours on opposite sides"], ["same", "Neighbours on the same side"]], value: "opposite" },
    s: { type: "range", label: "Twins across", min: 0, max: 7, value: 3 },
  },
  data: {
    /** Side of every vertex of C₁₁[7], class by class, with s twins of class `at` moved across. */
    cut(where, s) {
      const n = 11, m = 7, at = where === "opposite" ? 0 : 5;
      const side = Array.from({ length: n }, (_, i) => Array.from({ length: m }, (_, j) => (i + (i === at && j < s ? 1 : 0)) % 2));
      const bad = side.map((a, i) => a.reduce((sum, x) => sum + side[(i + 1) % n].filter((y) => y === x).length, 0));   // edges to the next class inside one side
      return { n, m, at, side, bad, total: bad.reduce((x, y) => x + y, 0) };
    },
  },
  make(ui) {
    "use strict";
    const { TAU, INK, GOLD, CYAN, VIOLET, rgba, mix, line, dot, ring, text, frac } = M0H, cutOf = M0H.figures["split-class"].data.cut;
    let shown = [], spots = [];
    const find = (x, y) => spots.findIndex((p) => Math.hypot(p[0] - x, p[1] - y) < 20);

    return {
      change() { ui.settle(); },
      hover: (x, y) => x !== null && find(x, y) >= 0,
      tap(x, y) { const j = find(x, y); if (j >= 0) { ui.set("s", j < ui.v.s ? j : j + 1); ui.settle(); } },
      frame(c, w, h, t, dt) {
        const cut = cutOf(ui.v.where, ui.v.s), { n, m, at, side, bad, total } = cut, wide = w > 620;
        const aw = wide ? w * 0.62 : w, ah = wide ? h : h * 0.62, fs = M0H.clamp(aw / 30, 13, 17), left = (at + n - 1) % n, right = (at + 1) % n;
        const y = (j) => ah * 0.2 + (ah * 0.62 * j) / (m - 1), X = [aw * 0.17, aw * 0.5, aw * 0.83], cols = [left, at, right];
        side[at].forEach((s, j) => { shown[j] = M0H.near(shown[j], s, dt, 8); });
        const hue = (i, j) => (i === at ? mix(CYAN, VIOLET, shown[j]) : side[i][j] ? VIOLET : CYAN);

        [0, 1].forEach((g) => { for (let a = 0; a < m; a++) for (let b = 0; b < m; b++) {
          const gold = side[cols[g]][a] === side[cols[g + 1]][b], p = [X[g], y(a)], q = [X[g + 1], y(b)];
          c.lineWidth = gold ? 1.6 : 1; c.strokeStyle = gold ? rgba(GOLD, 0.62) : "rgba(170,165,255,.13)"; line(c, p, q);
        } });
        spots = [];
        cols.forEach((i, g) => side[i].forEach((_, j) => {
          const r = g === 1 ? 9 : 7;
          c.fillStyle = "#07060f"; dot(c, X[g], y(j), r + 3); c.fillStyle = hue(i, j); dot(c, X[g], y(j), r);
          if (g === 1) { spots.push([X[1], y(j)]); if (j < ui.v.s) { c.lineWidth = 1.6; c.strokeStyle = INK; ring(c, X[1], y(j), r + 4.5); } }
        }));
        ["class before", "the divided class", "class after"].forEach((s, g) => text(c, s, X[g], ah * 0.085, fs * 0.95, rgba(INK, g === 1 ? 1 : 0.7), { italic: true }));
        [bad[left], bad[at]].forEach((v, g) => text(c, String(v), (X[g] + X[g + 1]) / 2, ah * 0.93, fs * 1.35, v ? GOLD : rgba(INK, 0.5)));

        // the whole ring, one mark for each class
        const cx = wide ? w * 0.81 : w * 0.3, cy = wide ? h * 0.4 : h * 0.81, R = wide ? Math.min(w * 0.14, h * 0.27) : Math.min(w * 0.2, h * 0.14);
        const on = (i) => { const a = ((i - at) / n) * TAU - TAU / 4; return [cx + Math.cos(a) * R, cy + Math.sin(a) * R]; };
        for (let i = 0; i < n; i++) { c.lineWidth = bad[i] ? 2 + (bad[i] / 49) * 5 : 1.4; c.strokeStyle = bad[i] ? GOLD : "rgba(170,165,255,.4)"; line(c, on(i), on((i + 1) % n)); }
        for (let i = 0; i < n; i++) {
          const [x, z] = on(i), r = R * 0.12;
          c.fillStyle = "#07060f"; dot(c, x, z, r + 2.5);
          if (i !== at) { c.fillStyle = hue(i, 0); dot(c, x, z, r); } else {   // the divided class as a pie
            const f = shown.reduce((a, b) => a + b, 0) / m;
            c.fillStyle = CYAN; dot(c, x, z, r * 1.3); c.fillStyle = VIOLET; c.beginPath(); c.moveTo(x, z); c.arc(x, z, r * 1.3, -TAU / 4, -TAU / 4 + f * TAU); c.closePath(); c.fill();
            c.lineWidth = 1.4; c.strokeStyle = INK; ring(c, x, z, r * 1.3 + 3);
          }
        }
        const tx = wide ? cx : w * 0.74, ty = wide ? h * 0.79 : h * 0.77;
        text(c, `${total} edges deleted`, tx, ty, fs * 1.15, GOLD); text(c, `B/m² = ${frac(total, m * m)}`, tx, ty + fs * 1.6, fs, rgba(INK, 0.85)); text(c, "C₁₁ itself needs 1", tx, ty + fs * 2.9, fs * 0.9, rgba(INK, 0.65));
        const s = ui.v.s;
        ui.read(ui.v.where === "opposite" ? `${s} of 7 twins across: ${bad[left]} + ${bad[at]} = ${total} deletions, the same as with none`
          : `${s} of 7 twins across: 49 deletions elsewhere in the ring and ${total - 49} here, ${total} in all`);
      },
    };
  },
});
