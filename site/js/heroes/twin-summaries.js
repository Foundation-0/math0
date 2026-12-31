/* Post 5. Different things with the same summary. Two rhythms of 13 transfers agree on both costs and on every extreme
   of load and backlog. Two rhythms of the dial agree on the signed count of each step. And for any number of power sums,
   the binary digits split 0 to 2^(k+1) - 1 into two halves that agree on all of them and differ on the next. */
{
  const PAIR = [[1, 1, 3, 1, 1, 2, 4], [1, 2, 1, 1, 3, 1, 4]], SIGN = [[1, 4, 1, 2], [1, 2, 3, 2]], DIRS = "IIIIOOOO";
  const backlog = (l) => { let q = l.reduce((a, b) => a + b, 0); return l.slice(0, -1).map((v) => (q -= v)); };
  const extremes = (l) => { const lo = Math.min(...l), hi = Math.max(...l); return [lo, l.indexOf(lo), hi, l.indexOf(hi)]; };
  /** Number of steps, twice the first cost, three times the second, and the extremes with the places where they first occur. */
  const summary = (l) => { let q = l.reduce((a, b) => a + b, 0), one = 0, two = 0; for (const v of l) { const p = q - v; one += q + p; two += q * q + q * p + p * p; q = p; } return [l.length, one, two, ...extremes(l), ...extremes(backlog(l))]; };
  const counts = (l, dirs) => { let p = 0; return l.map((v) => { const s = dirs.slice(p, (p += v)), i = [...s].filter((x) => x === "I").length; return [i, v - i]; }); };
  const halves = (k) => { const A = [[], []]; for (let j = 0; j < 2 ** (k + 1); j++) A[[...j.toString(2)].filter((x) => x === "1").length % 2].push(j); return A; };
  const power = (l, e) => l.reduce((s, x) => s + x ** e, 0);

  M0H.figure("twin-summaries", {
    shape: [1.75, 0.82],
    controls: {
      view: { type: "choice", label: "Twins", options: [["box", "Thirteen transfers"], ["sign", "A signed count"], ["morse", "Any number of powers"]], value: "box" },
      k: { type: "range", label: "Powers that agree", min: 1, max: 4, step: 1, value: 2 },
    },
    data: { PAIR, SIGN, DIRS, backlog, summary, counts, halves, power },
    make(ui) {
      "use strict";
      const { INK, GOLD, CYAN, VIOLET, RED, GREEN, rgba, line, dot, ring, box, text, clamp, num, path } = M0H, COL = [GOLD, CYAN], neg = (v) => num(v).replace("-", "−");
      const table = (c, x, y, wide, fs, head, rows) => { const row = fs * 1.5, at = [0, 0.62, 0.86].map((k) => x + wide * k); head.forEach((s, j) => text(c, s, at[j], y, fs * 0.88, j ? COL[j - 1] : rgba(INK, 0.7), { align: j ? "center" : "left", italic: !j })); rows.forEach(([s, a, b], i) => { const yy = y + (i + 1) * row, eq = a === b; text(c, s, at[0], yy, fs * 0.92, rgba(INK, 0.85), { align: "left" }); text(c, a, at[1], yy, fs * 0.92, eq ? INK : RED); text(c, b, at[2], yy, fs * 0.92, eq ? INK : RED); text(c, eq ? "=" : "≠", (at[1] + at[2]) / 2, yy, fs * 0.92, eq ? GREEN : RED); }); };
      /** Points above and below one line of numbers. */
      const beads = (c, x, wide, y, lo, hi, A, B, fs, step) => { const X = (v) => x + ((v - lo) / (hi - lo)) * wide, r = clamp(wide / (hi - lo) / 2.6, 2.5, 7); c.lineWidth = 1; c.strokeStyle = rgba(INK, 0.45); line(c, [x, y], [x + wide, y]); for (let v = lo; v <= hi; v += step) { line(c, [X(v), y - 3], [X(v), y + 3]); text(c, neg(v), X(v), y + r * 2 + fs * 1.5, fs * 0.78, rgba(INK, 0.6)); } [A, B].forEach((l, j) => l.forEach((v) => { c.fillStyle = COL[j]; dot(c, X(v), y + (j ? 1 : -1) * (r + 4), r); })); };
      return {
        frame(c, w, h) {
          const { view, k } = ui.v, big = w > 620, fs = clamp(w / 48, 12.5, 16), L = w * 0.06, S = w * 0.88;
          if (view === "box") {
            const cw = big ? S * 0.5 : S, ch = h * (big ? 0.52 : 0.31), y0 = h * 0.1 + ch, u = cw / 7, v = ch / 13.5, q = PAIR.map((l) => [13, ...backlog(l), 0]);
            text(c, "left to send after each step", L, h * 0.045, fs * 0.9, rgba(INK, 0.75), { align: "left", italic: true }); c.lineWidth = 1; c.strokeStyle = rgba(INK, 0.4); line(c, [L, y0], [L + cw, y0]);
            q.forEach((l, j) => { c.lineWidth = j ? 2 : 3.4; c.strokeStyle = j ? COL[1] : rgba(GOLD, 0.75); path(c, l.map((b, i) => [L + i * u, y0 - b * v])); c.stroke(); l.forEach((b, i) => { c.fillStyle = COL[j]; dot(c, L + i * u, y0 - b * v, j ? 3 : 4.6); const d = q[1 - j][i]; if (i && i < 7) text(c, String(b), L + i * u + (b < d ? -fs * 0.6 : fs * 0.6), y0 - b * v + (b < d ? fs * 0.75 : -fs * 0.65), fs * 0.82, b === d ? INK : COL[j]); }); });
            const [A, B] = PAIR, sa = summary(A), sb = summary(B), pick = (s, a, b) => `${s[a]} at ${s[b] + 1}`, rows = [["steps", 0], ["area × 2", 1], ["area of squares × 3", 2]].map(([s, i]) => [s, String(sa[i]), String(sb[i])]).concat([["least load", 3], ["greatest load", 5], ["least backlog", 7], ["greatest backlog", 9]].map(([s, i]) => [s, pick(sa, i, i + 1), pick(sb, i, i + 1)]));
            table(c, big ? L + S * 0.56 : L, big ? h * 0.08 : y0 + fs * 2, big ? S * 0.44 : S, fs, ["summary", A.join(""), B.join("")], rows);
            const y = h * (big ? 0.82 : 0.885), rest = [[3, -1, -2], [2, 1, -3]]; text(c, "backlogs that differ, less 8", L, y - fs * 2.1, fs * 0.9, rgba(INK, 0.75), { align: "left", italic: true }); beads(c, L + 6, (big ? S * 0.46 : S * 0.55), y, -3, 3, ...rest, fs, 1);
            const tx = L + S * (big ? 0.56 : 0.64); ["sums 0 and 0", "squares 14 and 14", "cubes 18 and −18"].forEach((s, i) => text(c, s, tx, y + (i - 0.8) * fs * 1.35, fs * 0.92, i === 2 ? RED : INK, { align: "left" }));
            ui.read("1131124 and 1211314 agree in every line of the summary, because what differs between them has equal sums and equal squares");
          } else if (view === "sign") {
            const u = S / 8, t = Math.min(u * 0.62, h * 0.12), all = SIGN.map((l) => counts(l, DIRS)), high = h * 0.43;
            SIGN.forEach((l, j) => { const y = h * 0.09 + j * high; let p = 0; text(c, l.join(""), L, y, fs * 1.1, COL[j], { align: "left" }); l.forEach((v, i) => { box(c, L + p * u + 2, y + fs * 1.1, v * u - 4, t + fs * 1.1, 7); c.fillStyle = rgba(INK, 0.06); c.fill(); c.lineWidth = 1.2; c.strokeStyle = rgba(COL[j], 0.7); c.stroke(); for (let s = p; s < p + v; s++) { const x = L + (s + 0.5) * u, inn = DIRS[s] === "I"; c.fillStyle = rgba(inn ? CYAN : GOLD, 0.8); const r = t * 0.3, yy = y + fs * 1.65 + t / 2, d = inn ? -1 : 1; c.beginPath(); c.moveTo(x, yy + d * r); c.lineTo(x - r, yy - d * r * 0.7); c.lineTo(x + r, yy - d * r * 0.7); c.fill(); } const x = L + (p + v / 2) * u, [a, b] = all[j][i], yy = y + t + fs * 3.2, other = all[1 - j][i], diff = a !== other[0] || b !== other[1]; text(c, neg(a - b), x, yy, fs * 1.1, GREEN); text(c, `(${a}, ${b})`, x, yy + fs * 1.4, fs, diff ? RED : INK); p += v; }); });
            text(c, "in", L + u * 2, h * 0.025, fs * 0.9, CYAN); text(c, "out", L + u * 6, h * 0.025, fs * 0.9, GOLD); text(c, "green: in minus out, the same in both. Below it: the pair (in, out)", L, h * 0.96, fs * (big ? 0.92 : 0.82), rgba(INK, 0.75), { align: "left", italic: true });
            ui.read("In minus out is 1, 2, −1, −2 in both rhythms. The pair (in, out) tells them apart in steps 2 and 3");
          } else {
            const [A, B] = halves(k), top = 2 ** (k + 1) - 1, y = h * (big ? 0.2 : 0.14); text(c, "gold: an even number of ones in binary. Cyan: an odd number", L, h * 0.05, fs * (big ? 0.92 : 0.82), rgba(INK, 0.75), { align: "left", italic: true }); beads(c, L + 6, S - 12, y, 0, top, A, B, fs, k > 3 ? 5 : top > 8 ? 3 : 1);
            const rows = Array.from({ length: k + 2 }, (_, e) => [e ? (e === 1 ? "sum" : e === 2 ? "sum of squares" : e === 3 ? "sum of cubes" : `sum of powers ${e}`) : "how many", num(power(A, e)), num(power(B, e))]); table(c, L, h * (big ? 0.42 : 0.32), S, fs * (big ? 1.05 : 1), ["", "gold", "cyan"], rows);
            c.lineWidth = 1.2; c.strokeStyle = VIOLET; ring(c, L + S * 0.74, h * (big ? 0.42 : 0.32) + (k + 2) * fs * (big ? 1.05 : 1) * 1.5, fs * 0.8);
            ui.read(`The two halves of 0 to ${top} agree up to power ${k}. At power ${k + 1} they differ by ${neg(power(A, k + 1) - power(B, k + 1))}`);
          }
        },
      };
    },
  });
}
