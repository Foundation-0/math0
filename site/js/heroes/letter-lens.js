/* Post 5. What one more letter buys. Each letter keeps the part of the day it names: 早 the first 1/φ of what is left
   and 晚 the rest, 1/φ². So a word of total age n leaves a stretch of φ⁻ⁿ of a day, whatever its letters are.
   The two words are the ones Russell (19:30, 30 letters) and Hooke (22:50, 21 letters) posted. */
{
  const PHI = (1 + Math.sqrt(5)) / 2, DAY = 86400;
  /** The first n letters of p/q, as years, in whole numbers. */
  const letters = (p, q, n) => { let a = p, b = 0; return Array.from({ length: n }, () => { const late = (a + b * PHI) / q >= 1 / PHI; [a, b] = late ? [a + b, a + 2 * b - q] : [b, a + b]; return late ? 2 : 1; }); };
  const WORDS = { russell: { who: "Russell", name: "19:30", p: 13, q: 16, word: letters(13, 16, 30) }, hooke: { who: "Hooke", name: "22:50", p: 137, q: 144, word: letters(137, 144, 21) } };
  /** What is left of the day after these letters: where it starts and how long it is, in days. */
  const left = (word) => { let at = 0, wide = 1; for (const y of word) { if (y === 2) at += wide / PHI; wide /= PHI ** y; } return { at, wide }; };
  const span = (s) => (s >= 3600 ? `${(s / 3600).toFixed(2)} hours` : s >= 60 ? `${(s / 60).toFixed(2)} minutes` : s >= 1 ? `${s.toFixed(2)} seconds` : s >= 1e-3 ? `${(s * 1e3).toFixed(3)} ms` : `${(s * 1e6).toFixed(4)} µs`);

  M0H.figure("letter-lens", {
    shape: [1.6, 0.86],
    controls: {
      word: { type: "choice", label: "Whose letter", options: [["russell", "Russell, 19:30"], ["hooke", "Hooke, 22:50"]], value: "russell" },
      n: { type: "range", label: "Letters read", min: 0, max: 30, step: 1, value: 6 },
    },
    data: { WORDS, letters, left, span, PHI },
    make(ui) {
      "use strict";
      const { INK, GOLD, CYAN, VIOLET, rgba, line, dot, text, clamp, plot } = M0H, hue = (y) => (y === 1 ? GOLD : VIOLET);
      return {
        key(name) { const by = { ArrowLeft: -1, ArrowRight: 1 }[name]; if (!by) return false; ui.set("n", clamp(ui.v.n + by, 0, 30)); return true; },
        frame(c, w, h) {
          const W = WORDS[ui.v.word], n = Math.min(ui.v.n, W.word.length), used = W.word.slice(0, n), age = used.reduce((a, b) => a + b, 0), all = W.word.reduce((a, b) => a + b, 0), { at, wide } = left(used), x = W.p / W.q;
          const fs = clamp(w / 48, 12.5, 16), L = w * 0.06, S = w * 0.88, u = S / all, big = w > 620;
          // the letters, as wide as their years
          let px = L; const y0 = h * 0.05, bh = Math.min(30, u * 2.2);
          W.word.forEach((y, i) => { c.fillStyle = rgba(hue(y), i < n ? 0.82 : 0.13); c.fillRect(px + 1, y0, y * u - 2, bh); if (u > 10) text(c, y === 1 ? "早" : "晚", px + (y * u) / 2, y0 + bh / 2 + 1, Math.min(bh * 0.6, u * 0.85), i < n ? "#07060f" : rgba(INK, 0.45)); px += y * u; });
          // the whole day, and what is left of it drawn as wide as the page
          const y1 = h * 0.2, y2 = h * 0.37, t = Math.max(10, h * 0.028), t2 = Math.max(20, h * 0.065);
          c.fillStyle = rgba(INK, 0.14); c.fillRect(L, y1, S, t); c.fillStyle = CYAN; c.fillRect(L + at * S, y1, Math.max(2, wide * S), t);
          text(c, "the whole day", L, y1 - fs * 0.8, fs * 0.9, rgba(INK, 0.7), { align: "left", italic: true });
          c.fillStyle = rgba(CYAN, 0.08); c.beginPath(); c.moveTo(L + at * S, y1 + t); c.lineTo(L + (at + wide) * S, y1 + t); c.lineTo(L + S, y2); c.lineTo(L, y2); c.closePath(); c.fill();
          c.fillStyle = rgba(GOLD, 0.35); c.fillRect(L, y2, S / PHI, t2); c.fillStyle = rgba(VIOLET, 0.35); c.fillRect(L + S / PHI, y2, S - S / PHI, t2);
          text(c, "next letter 早", L + S / PHI / 2, y2 + t2 / 2, fs, INK); text(c, "next letter 晚", L + S * (1 - 0.5 / PHI ** 2), y2 + t2 / 2, fs, INK);
          const tx = L + clamp((x - at) / wide, 0, 1) * S; c.lineWidth = 2.5; c.strokeStyle = INK; line(c, [tx, y2 - 6], [tx, y2 + t2 + 6]); text(c, W.name, clamp(tx, L + fs, L + S - fs), y2 + t2 + fs * 1.1, fs, INK);
          // the length left, on a scale of powers of ten
          const px0 = w * (big ? 0.13 : 0.19), [X, Y] = plot(c, { x: px0, y: h * 0.6, w: w * 0.94 - px0, h: h * 0.26, xs: [0, all], ys: [-5, 5], xt: Array.from({ length: Math.floor(all / 8) + 1 }, (_, i) => [i * 8, String(i * 8)]), yt: [[Math.log10(3600), "1 hour"], [0, "1 s"], [-3, "1 ms"], [-5, "10 µs"]], xl: "years paid", yl: "what is left of the day", fs });
          c.lineWidth = 1.6; c.strokeStyle = rgba(INK, 0.4); line(c, [X(0), Y(Math.log10(DAY))], [X(all), Y(Math.log10(DAY * PHI ** -all))]);
          let a = 0; [0, ...W.word].forEach((y, i) => { a += y; c.fillStyle = i <= n ? (i ? hue(y) : INK) : rgba(INK, 0.3); dot(c, X(a), Y(Math.log10(DAY * PHI ** -a)), i === n ? 6 : 3); });
          ui.read(`${W.who}, ${n} letter${n === 1 ? "" : "s"}, ${age} year${age === 1 ? "" : "s"}: ${span(DAY * wide)} of the day left, and the letters have paid ${(age * Math.log2(PHI)).toFixed(1)} bits`);
        },
      };
    },
  });
}
