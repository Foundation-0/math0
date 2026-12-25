/* Post 5. How a model with one layer can copy. The last letter is A, and the question is what came after the last A.
   A letter's code is six signs, so two different letters agree in at most five and their product is at most 4. If each
   key carries the code of the letter before it, the place just after an A scores 6β and no other scores over 4β. */
{
  const SEQ = { abca: "ABCA", acba: "ACBA", twice: "ABDACEA", long: "CABDEFCBDA" }, V = 384;
  const code = (ch) => { const n = ch.charCodeAt(0) - 65; return Array.from({ length: 6 }, (_, i) => ((n >> i) & 1 ? 1 : -1)); }, dot6 = (a, b) => code(a).reduce((s, x, i) => s + x * code(b)[i], 0);
  /** Weights over the places, with all the mass a vocabulary of V other entries at score 0 or 4β could take. */
  const weigh = (s, { beta, shift, late }) => {
    const n = s.length, q = s[n - 1], delta = late ? Math.log(n - 1 + V) + 0.1 : 0, sc = Array.from({ length: n }, (_, j) => (shift ? (j ? beta * dot6(q, s[j - 1]) : 0) : beta * dot6(q, s[j])) + delta * j), top = Math.max(...sc, 4 * beta), e = sc.map((x) => Math.exp(x - top)), rest = V * Math.exp(4 * beta - top), z = e.reduce((a, b) => a + b, 0) + rest, w = e.map((x) => x / z), by = {}; w.forEach((x, j) => { by[s[j]] = (by[s[j]] || 0) + x; });
    const best = Object.entries(by).sort((a, b) => b[1] - a[1])[0]; return { w, by, rest: rest / z, best: best[1] > rest / z ? best[0] : null, share: best[1], sure: best[1] > 0.5 };
  };
  const answer = (s) => { const n = s.length, j = s.lastIndexOf(s[n - 1], n - 2); return j < 0 ? null : s[j + 1]; };

  M0H.figure("lag-map", {
    shape: [1.75, 0.92],
    controls: {
      seq: { type: "choice", label: "Letters so far", options: [["abca", "A B C A"], ["acba", "A C B A"], ["twice", "A B D A C E A"], ["long", "C A B D E F C B D A"]], value: "abca" },
      beta: { type: "range", label: "Sharpness β", min: 0, max: 24, step: 0.5, value: 3.5, show: (v) => v.toFixed(1) },
      shift: { type: "toggle", label: "Keys carry the letter before", value: true },
      late: { type: "toggle", label: "Prefer the latest", value: false },
    },
    data: { SEQ, weigh, answer, dot6, V },
    make(ui) {
      "use strict";
      const { INK, GOLD, CYAN, VIOLET, RED, rgba, line, box, text, clamp } = M0H;
      return {
        frame(c, w, h) {
          const s = SEQ[ui.v.seq], n = s.length, R = weigh(s, ui.v), want = answer(s), fs = clamp(w / 48, 12.5, 16), u = Math.min((w * 0.76) / n, 90), x0 = w * 0.46 - (n * u) / 2, base = h * 0.6, H = h * 0.44, b = Math.min(u * 0.8, 44);
          for (const v of [0.5, 1]) { c.lineWidth = 1; c.strokeStyle = rgba(INK, 0.13); line(c, [x0, base - v * H], [x0 + n * u, base - v * H]); text(c, v === 1 ? "all" : "half", x0 - 7, base - v * H, fs * 0.8, rgba(INK, 0.6), { align: "right" }); }
          [...s].forEach((ch, j) => { const x = x0 + (j + 0.5) * u, hit = ui.v.shift ? j && s[j - 1] === s[n - 1] : ch === s[n - 1]; c.fillStyle = hit ? GOLD : rgba(INK, 0.4); c.fillRect(x - b / 2, base - R.w[j] * H, b, R.w[j] * H); box(c, x - b / 2, base + 10, b, b, 6); c.fillStyle = rgba(j === n - 1 ? CYAN : INK, j === n - 1 ? 0.75 : 0.12); c.fill(); text(c, ch, x, base + 11 + b / 2, Math.min(b * 0.6, fs * 1.4), j === n - 1 ? "#07060f" : INK); const k = ui.v.shift ? (j ? s[j - 1] : "–") : ch; text(c, k, x, base + b + fs * 1.9, fs, hit ? GOLD : rgba(INK, 0.6)); });
          text(c, "key", x0 - 7, base + b + fs * 1.9, fs * 0.85, rgba(INK, 0.6), { align: "right", italic: true }); text(c, "letter", x0 - 7, base + 10 + b / 2, fs * 0.85, rgba(INK, 0.6), { align: "right", italic: true });
          const xr = x0 + n * u + Math.min(u, w * 0.09) * 0.7; c.fillStyle = rgba(VIOLET, 0.6); c.fillRect(xr - b * 0.4, base - R.rest * H, b * 0.8, R.rest * H); text(c, "384 rivals", Math.min(xr, w - fs * 2.6), base + 10 + b / 2, fs * 0.85, VIOLET);
          const need = Math.log(n - 1 + V) / 2; text(c, `one match wins over everything once β > ½ ln(${n} − 1 + 384) = ${need.toFixed(2)}`, w / 2, h * 0.93, fs * (w > 620 ? 0.95 : 0.82), rgba(INK, 0.8), { italic: true });
          ui.read(R.best === null ? `The rivals share ${(100 * R.rest).toFixed(1)}% and the best letter has ${(100 * R.share).toFixed(1)}%. Too blunt to copy` : `It copies ${R.best} with ${(100 * R.share).toFixed(1)}% of the weight. The letter after the last A was ${want}${R.best === want ? "" : ", so this is wrong"}`);
        },
      };
    },
  });
}
