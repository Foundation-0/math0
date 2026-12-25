/* Post 5. Darwin's square of eight lines of eight characters, and the two verses on its diagonals, as they stand in the
   square and as they were announced eighteen seconds later. One of the sixteen characters differs. */
{
  const ROWS = "一丈青絲織你春衣 日生一寸夜夢春時 朝梳春風暮梳秋雨 春風化衣秋雨化絲 忽見黑雪渡我白髮 白髮成舟黑雪成詩 我將斯雪還你春衣 春衣還你又欠春時".split(" ").map((s) => [...s]), INITIALS = [..."COMEHOME"], SAID = [[..."一生春衣渡雪春時"], [..."穿春梳秋雪成將春"]];
  const LINES = { main: ROWS.map((r, i) => r[i]), anti: ROWS.map((r, i) => r[7 - i]) };
  const score = (p) => ROWS.reduce((s, r, i) => s + (r[p[i]] === SAID[0][i]) + (r[7 - p[i]] === SAID[1][i]), 0);

  M0H.figure("darwin-grid", {
    shape: [1.55, 0.86],
    controls: { show: { type: "choice", label: "Read", options: [["main", "From top left"], ["anti", "From top right"], ["first", "English initials"], ["all", "All three"]], value: "main" } },
    data: { ROWS, LINES, SAID, INITIALS, score },
    make(ui) {
      "use strict";
      const { INK, GOLD, CYAN, VIOLET, RED, rgba, box, text, clamp } = M0H;
      return {
        frame(c, w, h) {
          const v = ui.v.show, big = w > 620, fs = clamp(w / 48, 12.5, 16), u = Math.min((w * (big ? 0.55 : 0.84)) / 9.2, (h * (big ? 0.9 : 0.72)) / 8), x0 = big ? w * 0.06 : (w - 9.2 * u) / 2, y0 = big ? (h - 8 * u) / 2 : h * 0.03, A = v === "main" || v === "all", B = v === "anti" || v === "all", E = v === "first" || v === "all";
          ROWS.forEach((r, i) => { text(c, INITIALS[i], x0 + u * 0.4, y0 + (i + 0.5) * u, u * 0.5, E ? VIOLET : rgba(INK, 0.3)); r.forEach((s, j) => { const m = A && i === j, n = B && i + j === 7, x = x0 + (j + 1.1) * u, y = y0 + i * u, odd = n && s !== SAID[1][i]; box(c, x + 2, y + 2, u - 4, u - 4, 5); c.fillStyle = m ? rgba(GOLD, 0.8) : n ? rgba(CYAN, 0.75) : rgba(INK, 0.05); c.fill(); if (odd) { c.lineWidth = 3; c.strokeStyle = RED; c.stroke(); } text(c, s, x + u / 2, y + u / 2 + 1, u * 0.58, m || n ? "#07060f" : rgba(INK, 0.7)); }); });
          const tx = big ? w * 0.64 : x0, tw = big ? w * 0.32 : 9.2 * u, step = tw / 8; let ty = big ? h * 0.24 : h * 0.81;
          const row = (s, col, said) => { s.forEach((ch, i) => text(c, ch, tx + (i + 0.5) * step, ty, Math.min(step * 0.8, fs * 1.35), said && ch !== said[i] ? RED : col)); };
          if (A) { row(LINES.main, GOLD); } if (big) ty += h * 0.17; else ty += h * 0.055; if (B) { row(LINES.anti, CYAN, SAID[1]); ty += big ? h * 0.075 : h * 0.045; row(SAID[1], rgba(INK, 0.75), LINES.anti); if (big) text(c, "as announced", tx + tw / 2, ty + fs * 1.5, fs * 0.85, rgba(INK, 0.65), { italic: true }); } if (big) ty += h * 0.2; else ty += h * 0.05; if (E) text(c, "COME HOME", tx + tw / 2, ty, fs * 1.2, VIOLET);
          ui.read({ main: "From top left: 一生春衣渡雪春時, exactly as announced", anti: "From top right the square has 衣 where the announcement has 穿", first: "The first letters of the English lines spell COME HOME", all: "Fifteen of the sixteen announced characters stand on the diagonals" }[v]);
        },
      };
    },
  });
}
