/* Post 5. The vow, line by line. Only the first letters matter, so the eleven lines are kept as E and Y. Three sets of
   places must each hold an even number of Ys. The sets that fail name one place, which is both the letter to put right
   and a digit of the second message. Tap a letter to misread it. */
{
  const LINES = "EEEEEYY EEEEYEY YEEYYYE YYEEYYE YYYYEYE YEYYYYE YYEEYEE EYEYEYE EEEEYYY EEEEEYE YEYYYEY".split(" "), SETS = [[1, 3, 4, 5], [2, 4, 5, 6], [3, 5, 6, 7]], LETTERS = "ADEFILMNOPQRSTUV", ALPHABET = "ABCDEFGHIJKLMNOPQRSTUVWXYZ .";
  const swap = (s, i) => s.slice(0, i - 1) + (s[i - 1] === "Y" ? "E" : "Y") + s.slice(i);
  const read = (s) => {
    const odd = SETS.map((S) => S.filter((i) => s[i - 1] === "Y").length % 2), at = [1, 2, 3, 4, 5, 6, 7].find((i) => SETS.every((S, k) => +S.includes(i) === odd[k])) || 0, right = at ? swap(s, at) : s;
    return { odd, at, right, letter: LETTERS[[...right.slice(0, 4)].reduce((n, x) => 2 * n + (x === "Y"), 0)] };
  };
  /** Six letters from eleven places: the places less one are the digits of a number in base seven, read again in base 28. */
  const second = (at) => { let n = at.reduce((s, d) => 7 * s + d - 1, 0), out = ""; if (n >= 28 ** 6) return null; for (let i = 0; i < 6; i++) { out = ALPHABET[n % 28] + out; n = Math.floor(n / 28); } return out; };

  M0H.figure("vow-decoder", {
    shape: [1.75, 0.92],
    controls: { line: { type: "range", label: "Line", min: 1, max: 11, step: 1, value: 1 }, clear: { type: "button", label: "Read it rightly" } },
    data: { LINES, SETS, read, swap, second, ALPHABET },
    make(ui) {
      "use strict";
      const { INK, GOLD, CYAN, VIOLET, GREEN, RED, rgba, line, dot, ring, box, text, clamp } = M0H; let bad = 0, geo = null;
      const find = (x, y) => (geo && x !== null && y > geo.y - geo.r && y < geo.y + geo.r && x > geo.x && x < geo.x + 7 * geo.u ? Math.floor((x - geo.x) / geo.u) + 1 : 0);
      return {
        change() { bad = 0; }, press() { bad = 0; ui.repaint(); }, hover: (x, y) => find(x, y) > 0,
        tap(x, y) { const i = find(x, y); if (i) { bad = bad === i ? 0 : i; ui.repaint(); } },
        frame(c, w, h) {
          const k = ui.v.line, sent = LINES[k - 1], got = bad ? swap(sent, bad) : sent, R = read(got), all = LINES.map((s, i) => read(i === k - 1 ? got : s)), fs = clamp(w / 48, 12.5, 16), u = Math.min(w * 0.88, 620) / 7, x0 = (w - 7 * u) / 2, y = h * 0.16, r = Math.min(u * 0.38, h * 0.07); geo = { x: x0, y, u, r };
          text(c, "first letters of the seven words", w / 2, h * 0.035, fs * 0.92, rgba(INK, 0.75), { italic: true });
          for (let i = 1; i <= 7; i++) { const x = x0 + (i - 0.5) * u; box(c, x - r, y - r, 2 * r, 2 * r, 7); c.fillStyle = got[i - 1] === "Y" ? rgba(VIOLET, 0.75) : rgba(INK, 0.1); c.fill(); if (i === R.at) { c.lineWidth = 3; c.strokeStyle = GOLD; c.stroke(); } if (i === bad) { c.lineWidth = 2; c.strokeStyle = RED; box(c, x - r - 5, y - r - 5, 2 * r + 10, 2 * r + 10, 9); c.stroke(); } text(c, got[i - 1], x, y + 1, r * 1.15, got[i - 1] === "Y" ? "#07060f" : INK); }
          SETS.forEach((S, j) => { const yy = h * (0.31 + j * 0.075), col = R.odd[j] ? RED : GREEN; c.lineWidth = 1.5; c.strokeStyle = rgba(col, 0.5); line(c, [x0 + (S[0] - 0.5) * u, yy], [x0 + (S[3] - 0.5) * u, yy]); for (const i of S) { c.fillStyle = got[i - 1] === "Y" ? VIOLET : "#07060f"; dot(c, x0 + (i - 0.5) * u, yy, 6); c.lineWidth = 1.5; c.strokeStyle = col; ring(c, x0 + (i - 0.5) * u, yy, 6); } const right = S[3] < 7; text(c, R.odd[j] ? "odd" : "even", x0 + ((right ? S[3] : S[0] - 1) + (right ? 0.05 : -0.05)) * u, yy, fs * 0.88, col, { align: right ? "left" : "right" }); });
          text(c, R.at ? `put place ${R.at} right: ${R.right.slice(0, 4)} is ${R.letter}, and ${R.at} − 1 = ${R.at - 1} is the digit` : "all three are even: a line that is never sent", w / 2, h * 0.55, fs * (w > 620 ? 1 : 0.92), R.at ? GOLD : RED);
          const cw = Math.min((w * 0.9) / 11, 60), cx = (w - 11 * cw) / 2, y1 = h * 0.67, y2 = h * 0.78; all.forEach((v, i) => { const here = i === k - 1, wrong = here && bad; if (here) { box(c, cx + i * cw + 1, y1 - fs * 1.1, cw - 2, y2 - y1 + fs * 2.2, 6); c.fillStyle = rgba(GOLD, 0.13); c.fill(); } text(c, v.at ? v.letter : "?", cx + (i + 0.5) * cw, y1, fs * 1.2, wrong ? RED : INK); text(c, v.at ? String(v.at - 1) : "?", cx + (i + 0.5) * cw, y2, fs * 1.1, wrong ? RED : CYAN); });
          const caught = all.some((v) => !v.at), two = caught ? null : second(all.map((v) => v.at)); text(c, caught ? "second message: a digit is missing" : two === null ? "second message: too large for six letters" : `in base 7, then in base 28:  ${two.replaceAll(" ", "␣")}`, w / 2, h * 0.92, fs * 1.05, two === "YOURS." ? CYAN : RED);
          ui.read(!bad ? `Line ${k}: place ${R.at} is wrong on purpose. The letter is ${R.letter}, the digit ${R.at - 1}` : !R.at ? `Place ${bad} misread: every set is even, and no such line is ever sent. The reader knows` : two === null ? `Place ${bad} misread: ${R.letter} and ${R.at - 1} look fine, but the number is now too large. A reader who expects six letters knows` : `Place ${bad} misread: the reader gets ${R.letter} and ${R.at - 1}, both wrong, and nothing looks amiss`);
        },
      };
    },
  });
}
