/* Post 2. The witnesses F_m: the share of members that contain the commonest base point, for m = 1 to 40. It
   falls towards the constant of the theorem and stays above it. The counts are the formulas in the post, and
   scripts/test_heroes.js builds F_1 and F_2 in full to check them. */
M0H.figure("witness-limit", {
  shape: [1.9, 0.95],
  controls: {
    pair: { type: "choice", label: "The two 3-sets", options: [["124", "{1,2,3} and {1,2,4}"], ["145", "{1,2,3} and {1,4,5}"]], value: "124" },
    m: { type: "range", label: "m", min: 1, max: 40, value: 1 },
  },
  data: {
    CASES: { 124: { size: (m) => 55 * m + 20, most: (m) => 27 * m + 11, p: 27, q: 55 }, 145: { size: (m) => 47 * m + 36, most: (m) => 23 * m + 19, p: 23, q: 47 } },
  },
  make(ui) {
    "use strict";
    const { INK, GOLD, CYAN, rgba, line, dot, ring, text } = M0H, D = M0H.figures["witness-limit"].data, LAST = 40;
    let over = null, box = null, shown = [];

    return {
      change() { ui.settle(); },
      hover(x) { over = x === null || !box ? null : M0H.clamp(Math.round(1 + ((x - box[0]) / box[1]) * (LAST - 1)), 1, LAST); return over !== null; },
      tap() { if (over) ui.set("m", over); },
      frame(c, w, h, t, dt) {
        const K = D.CASES[ui.v.pair], m = over || ui.v.m, limit = K.p / K.q, fs = M0H.clamp(w / 48, 12, 16), wide = w > 620;
        const x0 = w * (wide ? 0.09 : 0.13), x1 = w * (wide ? 0.88 : 0.84), y0 = h * 0.87, y1 = h * 0.08, lo = 0.483, hi = 0.511;
        const X = (i) => x0 + ((x1 - x0) * (i - 1)) / (LAST - 1), Y = (v) => y0 - ((y0 - y1) * (v - lo)) / (hi - lo), at = (i) => K.most(i) / K.size(i);
        box = [x0, x1 - x0];
        for (const v of [0.485, 0.49, 0.495, 0.5, 0.505, 0.51]) { c.lineWidth = 1; c.strokeStyle = "rgba(245,241,232,.09)"; line(c, [x0, Y(v)], [x1, Y(v)]); text(c, v.toFixed(3), x0 - 8, Y(v), fs * 0.85, rgba(INK, 0.6), { align: "right" }); }
        for (const i of [1, 10, 20, 30, 40]) text(c, i === 1 ? "m = 1" : String(i), X(i), y0 + fs * 1.1, fs * 0.85, rgba(INK, 0.6));
        c.setLineDash([5, 6]); c.lineWidth = 1.4; c.strokeStyle = rgba(INK, 0.65); line(c, [x0, Y(0.5)], [x1, Y(0.5)]); c.setLineDash([]);
        text(c, "1/2", x1 + 8, Y(0.5), fs, rgba(INK, 0.85), { align: "left" });
        c.lineWidth = 2; c.strokeStyle = GOLD; line(c, [x0, Y(limit)], [x1, Y(limit)]);
        text(c, `${K.p}/${K.q}`, x1 + 8, Y(limit), fs, INK, { align: "left" });
        c.fillStyle = rgba(CYAN, 0.1); c.beginPath(); c.moveTo(X(1), Y(limit));
        for (let i = 1; i <= LAST; i++) { shown[i] = M0H.near(shown[i], at(i), dt); c.lineTo(X(i), Y(shown[i])); }
        c.lineTo(X(LAST), Y(limit)); c.closePath(); c.fill();
        for (let i = 1; i <= LAST; i++) { c.fillStyle = rgba(CYAN, i === m ? 1 : 0.75); dot(c, X(i), Y(shown[i]), wide ? 4 : 3); }
        c.lineWidth = 1.4; c.strokeStyle = rgba(INK, 0.6); line(c, [X(m), Y(shown[m]) + 9], [X(m), Y(limit)]);
        c.lineWidth = 2; c.strokeStyle = INK; ring(c, X(m), Y(shown[m]), 8);
        const right = m < 26, tx = X(m) + (right ? 14 : -14);
        text(c, `${K.most(m)}/${K.size(m)}`, tx, Y(shown[m]) - fs * 0.9, fs * 1.15, INK, { align: right ? "left" : "right" });
        const v = 2 * K.most(m) - K.size(m), side = v > 0 ? "above 1/2" : v === 0 ? "exactly 1/2" : "below 1/2";
        ui.read(`m = ${m}: the commonest point is in ${M0H.num(K.most(m))} of ${M0H.num(K.size(m))} members, ${at(m).toFixed(4)}, ${side} and ${(at(m) - limit).toFixed(4)} above ${K.p}/${K.q}`);
      },
    };
  },
});
