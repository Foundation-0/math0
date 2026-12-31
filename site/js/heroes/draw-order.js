/* Post 5. The page of rhythm waawaawaa three beats in, as two programs draw it. One moves each tile in and out before
   the next, the other moves tiles in pairs. The pictures are the same stroke for stroke. The strokes come in the order
   of the program, so two groups of four change places in the first pair of tiles and two in the second. */
{
  const ORDER = { AB: ["1I", "1O", "2I", "2O", "3I", "3O", "4I"], story: ["1I", "2I", "1O", "2O", "3I", "4I", "3O"] }, FIRST = 93;
  const BEAT = { "1I": 0, "1O": 1, "2I": 1, "2O": 2, "3I": 2, "3O": 3, "4I": 3 };
  /** Each move is four strokes: an arc, its two end dots and the number of the tile. */
  const strokes = (who) => ORDER[who].flatMap((m) => [0, 1, 2, 3].map((k) => `${m}${k}`));

  M0H.figure("draw-order", {
    shape: [1.9, 0.72],
    controls: {
      n: { type: "range", label: "Strokes drawn", min: 0, max: 28, step: 1, value: 8 },
      next: { type: "button", label: "Next move" },
      mark: { type: "toggle", label: "Show what changed places", value: true },
    },
    data: { ORDER, BEAT, FIRST, strokes },
    make(ui) {
      "use strict";
      const { TAU, INK, GOLD, CYAN, RED, rgba, line, dot, box, text, clamp } = M0H, A = strokes("AB"), B = strokes("story");
      return {
        press() { ui.set("n", ui.v.n >= 28 ? 0 : Math.min(28, (Math.floor(ui.v.n / 4) + 1) * 4)); },
        change() {},
        frame(c, w, h) {
          const { n, mark } = ui.v, big = w > 620, fs = clamp(w / 48, 12.5, 16);
          [["AB", "tile by tile", A], ["story", "in pairs", B]].forEach(([who, name, S], j) => {
            const pw = w * (big ? 0.42 : 0.86), x0 = big ? w * (j ? 0.55 : 0.05) : w * 0.08, y0 = big ? h * 0.06 : h * (j ? 0.52 : 0.02), ph = h * (big ? 0.6 : 0.3), u = pw / 4.4, X = (b) => x0 + pw * 0.06 + b * u, lane = [y0 + ph * 0.37, y0 + ph * 0.8], ry = Math.min(ph * 0.17, u * 0.5);
            text(c, `program ${who === "AB" ? "AB" : "story.AB"}, ${name}`, x0, y0 + fs * 0.4, fs, INK, { align: "left" }); c.lineWidth = 1; for (let b = 0; b <= 4; b++) { c.strokeStyle = b === 3 ? rgba(GOLD, 0.7) : rgba(INK, 0.15); line(c, [X(b), y0 + ph * 0.13], [X(b), y0 + ph]); text(c, String(b), X(b), y0 + ph + fs * 0.7, fs * 0.8, rgba(INK, 0.6)); }
            ["A", "B"].forEach((s, k) => { text(c, s, X(0) - fs * 0.9, lane[k], fs, rgba(INK, 0.75)); });
            S.slice(0, n).forEach((s) => { const m = s.slice(0, 2), k = +s[2], out = m[1] === "O", y = lane[+m[0] % 2 ? 0 : 1], a = X(BEAT[m]) + 2, b = X(BEAT[m] + 1) - 2, col = out ? GOLD : CYAN; c.strokeStyle = col; c.fillStyle = col; if (k === 0) { c.lineWidth = 2; c.beginPath(); c.ellipse((a + b) / 2, y, (b - a) / 2, ry, 0, 0, TAU / 2, !out); c.stroke(); } else if (k < 3) dot(c, k === 1 ? a : b, y, 4); else text(c, m[0], (a + b) / 2, y + (out ? 1 : -1) * ry * 0.45, fs * 1.05, INK); });
            // the list of strokes
            const ly = y0 + ph + fs * (big ? 3.4 : 2.6), cell = pw / 28, other = j ? A : B;
            S.forEach((s, i) => { const on = i < n, moved = s !== other[i], col = s[1] === "O" ? GOLD : CYAN; box(c, x0 + i * cell + 0.6, ly, cell - 1.2, fs * 1.5, 2); c.fillStyle = rgba(col, on ? 0.75 : 0.18); c.fill(); if (mark && moved) { c.fillStyle = RED; c.fillRect(x0 + i * cell, ly + fs * 1.7, cell, 3); } });
            ORDER[who].forEach((m, i) => text(c, `${m[0]} ${m[1] === "O" ? "out" : "in"}`, x0 + (i + 0.5) * 4 * cell, ly - fs * 0.6, fs * 0.8, rgba(INK, 0.75)));
          });
          const a = A.slice(0, n), same = a.every((s) => B.slice(0, n).includes(s)), last = a.at(-1), end = big ? h * 0.955 : 0; if (end) text(c, `strokes ${FIRST} to ${FIRST + 27} of 0 to 192. The other 165 come in the same order`, w * 0.5, end, fs * 0.88, rgba(INK, 0.7), { italic: true });
          ui.read(n === 0 ? "The two pages have drawn the same background so far" : n === 28 ? "The finished pictures are the same. 16 strokes came at a different moment" : same ? `After ${n} of these strokes the two pictures are the same` : `After ${n} of these strokes the pictures differ: ${last[0]} ${last[1] === "O" ? "out" : "in"} against ${B[n - 1][0]} ${B[n - 1][1] === "O" ? "out" : "in"}`);
        },
      };
    },
  });
}
