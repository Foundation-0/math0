/* Post 5. What the daughter was given to read and what it says when it talks to itself: the themes of 1,689 passages
   and of 1,048,576 conversations. The part of one list that has to be moved to make the other is 125340995/885522432. */
{
  const THEMES = [["Time and memory", 419, 300169], ["Nature and seasons", 300, 115076], ["Song and sound", 250, 135613], ["Speech and thought", 179, 94324], ["Love and feelings", 164, 116558], ["Coming and going", 154, 93969], ["Objects and appearance", 94, 36697], ["You and me", 32, 21028], ["Dreams and sleep", 27, 5491], ["Numbers and amounts", 20, 23551], ["Gifts and trade", 20, 6136], ["Presence and staying", 16, 10563], ["Names and family", 14, 18311], ["Blank", 0, 63174], ["Function words, marks", 0, 7916]];
  const gcd = (a, b) => { while (b) [a, b] = [b, a % b]; return a; };
  /** The share to be moved, as a fraction in lowest terms. */
  const moved = (shared) => { const T = THEMES.filter(([, a]) => !shared || a), n = BigInt(T.reduce((s, r) => s + r[1], 0)), m = BigInt(T.reduce((s, r) => s + r[2], 0)); let up = 0n; for (const [, a, b] of T) { const d = n * BigInt(b) - m * BigInt(a); if (d > 0n) up += d; } const g = gcd(up, n * m); return { up: up / g, all: (n * m) / g, value: Number(up) / Number(n * m), n: Number(n), m: Number(m), T }; };

  M0H.figure("theme-flow", {
    shape: [1.6, 0.72],
    controls: { shared: { type: "toggle", label: "Only the 13 themes in both", value: false } },
    data: { THEMES, moved },
    make(ui) {
      "use strict";
      const { INK, GOLD, CYAN, VIOLET, RED, rgba, line, text, clamp, num } = M0H; let pick = -1, geo = null;
      const find = (x, y) => (geo && x !== null && y > geo.y && y < geo.y + geo.n * geo.u ? Math.floor((y - geo.y) / geo.u) : -1);
      return {
        change() { pick = -1; }, hover: (x, y) => find(x, y) >= 0, tap(x, y) { const i = find(x, y); if (i >= 0) { pick = pick === i ? -1 : i; ui.repaint(); } },
        frame(c, w, h) {
          const M = moved(ui.v.shared), big = w > 620, fs = clamp(w / 48, 12.5, 15), y0 = h * 0.08, u = (h * 0.865) / 15, x0 = w * (big ? 0.27 : 0.42), S = w * (big ? 0.66 : 0.52), top = 0.33, X = (v) => x0 + (v / top) * S, b = u * 0.34; geo = { y: y0, u, n: M.T.length };
          [["read", CYAN], ["said", GOLD]].forEach(([s, col], i) => { const x = x0 + i * fs * 5; c.fillStyle = col; c.fillRect(x, h * 0.035 - 5, 10, 10); text(c, s, x + 15, h * 0.035, fs * 0.92, INK, { align: "left" }); });
          for (const v of [0, 0.1, 0.2, 0.3]) { c.lineWidth = 1; c.strokeStyle = rgba(INK, v ? 0.1 : 0.4); line(c, [X(v), y0], [X(v), y0 + M.T.length * u]); text(c, `${Math.round(v * 100)}%`, X(v), y0 + M.T.length * u + fs * 0.7, fs * 0.78, rgba(INK, 0.6)); }
          M.T.forEach(([name, a, d], i) => { const p = a / M.n, q = d / M.m, y = y0 + i * u, dim = pick >= 0 && pick !== i ? 0.35 : 1; text(c, name, x0 - 8, y + u / 2, fs * (big ? 0.92 : 0.86), rgba(INK, 0.9 * dim), { align: "right" }); c.fillStyle = rgba(CYAN, 0.8 * dim); c.fillRect(X(0), y + u * 0.13, X(p) - X(0), b); c.fillStyle = rgba(GOLD, 0.85 * dim); c.fillRect(X(0), y + u * 0.13 + b + 1, X(q) - X(0), b); });
          if (pick >= 0) { const [name, a, d] = M.T[pick], p = (100 * a) / M.n, q = (100 * d) / M.m; ui.read(`${name}: ${num(a)} of ${num(M.n)} passages (${p.toFixed(1)}%) and ${num(d)} of ${num(M.m)} conversations (${q.toFixed(1)}%)`); }
          else ui.read(`${M.up}/${M.all} = ${(100 * M.value).toFixed(2)}% of one list has to be moved to make the other`);
        },
      };
    },
  });
}
