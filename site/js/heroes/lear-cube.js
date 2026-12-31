/* Post 5. A 4 × 4 × 4 block of bits in which every line of four, in all three directions, holds an even number of ones.
   The 27 gold places can be filled at will and force the rest. Any change of the filling moves at least eight places.
   Site (i, j, k) is 16i + 4j + k, and layer i is drawn as one square. */
{
  const at = (n) => [n >> 4, (n >> 2) & 3, n & 3], FREE = Array.from({ length: 64 }, (_, n) => n).filter((n) => at(n).every((v) => v < 3));
  const LINES = []; for (let a = 0; a < 3; a++) for (let u = 0; u < 4; u++) for (let v = 0; v < 4; v++) LINES.push([0, 1, 2, 3].map((t) => { const p = [u, v]; p.splice(a, 0, t); return 16 * p[0] + 4 * p[1] + p[2]; }));
  /** The whole block from its 27 free bits. */
  const fill = (free) => { const b = Array(64).fill(0); FREE.forEach((n, i) => { b[n] = free[i]; }); for (const s of [1, 4, 16]) for (let n = 0; n < 64; n++) if (((n / s) & 3) === 3) b[n] = b[n - s] ^ b[n - 2 * s] ^ b[n - 3 * s]; return b; };
  const odd = (b) => LINES.map((L, i) => (L.reduce((s, n) => s ^ b[n], 0) ? i : -1)).filter((i) => i >= 0);
  /** All the smallest sets of flips, up to four, that leave these lines odd. */
  const key = (S) => { const v = new Set(); for (const n of S) LINES.forEach((L, i) => { if (L.includes(n)) v.has(i) ? v.delete(i) : v.add(i); }); return v; };
  const HITS = Array.from({ length: 64 }, (_, n) => LINES.flatMap((L, i) => (L.includes(n) ? [i] : [])));
  const explain = (lines) => {
    const go = (bad, k) => { if (!bad.size) return [[]]; if (!k || bad.size > 3 * k) return []; const [first] = bad, out = []; for (const n of LINES[first]) { const b = new Set(bad); for (const i of HITS[n]) b.has(i) ? b.delete(i) : b.add(i); for (const r of go(b, k - 1)) out.push([n, ...r]); } return out; };
    for (let k = 0; k <= 4; k++) { const all = new Map(go(new Set(lines), k).map((s) => [[...s].sort((x, y) => x - y).join(), s])); if (all.size) return [...all.values()].filter((s) => new Set(s).size === s.length); } return [];
  };

  M0H.figure("lear-cube", {
    shape: [2.05, 0.98],
    controls: {
      mode: { type: "choice", label: "A tap", options: [["write", "Writes a gold place"], ["flip", "Misreads a place"]], value: "write" },
      least: { type: "button", label: "Smallest change" },
      one: { type: "button", label: "One flip" },
      two: { type: "button", label: "Two flips" },
      face: { type: "button", label: "A square of four" },
    },
    data: { LINES, FREE, HITS, fill, odd, key, explain, at },
    make(ui) {
      "use strict";
      const { INK, GOLD, CYAN, RED, rgba, line, box, text, clamp, rng } = M0H, r = rng(27); let free = FREE.map(() => +(r() < 0.45)), flips = new Set(), lit = new Set(), geo = null;
      const find = (x, y) => { if (!geo || x === null) return -1; for (let i = 0; i < 4; i++) { const [a, b] = geo.o[i], k = Math.floor((x - a) / geo.u), j = Math.floor((y - b) / geo.u); if (k >= 0 && k < 4 && j >= 0 && j < 4) return 16 * i + 4 * j + k; } return -1; };
      const set = (a) => { flips = new Set(a); lit = new Set(); ui.repaint(); };
      return {
        change() { lit = new Set(); }, hover(x, y) { const n = find(x, y); return n >= 0 && (ui.v.mode === "flip" || FREE.includes(n)); },
        press(name) { if (name === "least") { const old = fill(free), i = FREE.indexOf(21); free = free.map((v, q) => (q === i ? v ^ 1 : v)); const now = fill(free); flips = new Set(); lit = new Set(now.flatMap((v, n) => (v !== old[n] ? [n] : []))); ui.repaint(); } else set({ one: [22], two: [22, 43], face: [0, 1, 4, 5] }[name]); },
        tap(x, y) { const n = find(x, y); if (n < 0) return; if (ui.v.mode === "flip") { if (flips.has(n)) flips.delete(n); else if (flips.size < 4) flips.add(n); lit = new Set(); } else { const i = FREE.indexOf(n); if (i < 0) return; const old = fill(free); free[i] ^= 1; const now = fill(free); flips = new Set(); lit = new Set(now.flatMap((v, q) => (v !== old[q] ? [q] : []))); } ui.repaint(); },
        frame(c, w, h) {
          const b = fill(free); for (const n of flips) b[n] ^= 1; const bad = odd(b), hit = new Set(bad.flatMap((i) => LINES[i])), big = w > 620, fs = clamp(w / 48, 12.5, 16), cols = big ? 4 : 2, u = Math.min((w * 0.9) / (cols * 4 + (cols - 1) * 1.1), (h * (big ? 0.74 : 0.86)) / (big ? 4 : 9.6)), gx = u * 5.1, gy = u * 5.3, x0 = (w - (cols - 1) * gx - 4 * u) / 2, y0 = h * (big ? 0.2 : 0.09), o = [0, 1, 2, 3].map((i) => [x0 + (i % cols) * gx, y0 + Math.floor(i / cols) * gy]); geo = { u, o };
          o.forEach(([x, y], i) => text(c, i === 3 ? "layer 4, forced" : `layer ${i + 1}`, x + 2 * u, y - fs * 0.85, fs * 0.88, rgba(INK, 0.7), { italic: true }));
          for (let n = 0; n < 64; n++) { const [i, j, k] = at(n), x = o[i][0] + k * u, y = o[i][1] + j * u, gold = i < 3 && j < 3 && k < 3; box(c, x + 2, y + 2, u - 4, u - 4, 5); c.fillStyle = b[n] ? rgba(gold ? GOLD : CYAN, 0.78) : rgba(gold ? GOLD : CYAN, 0.09); c.fill(); c.lineWidth = 1; c.strokeStyle = rgba(gold ? GOLD : CYAN, 0.35); c.stroke(); if (hit.has(n)) { c.fillStyle = rgba(RED, 0.2); c.fill(); } if (lit.has(n) || flips.has(n)) { c.lineWidth = 3; c.strokeStyle = flips.has(n) ? RED : INK; c.stroke(); } text(c, String(b[n]), x + u / 2, y + u / 2 + 1, Math.min(fs * 1.05, u * 0.5), b[n] ? "#07060f" : rgba(INK, 0.6)); }
          let s; if (flips.size) { const E = explain(bad), n = flips.size, name = (q) => at(q).map((v) => v + 1).join(", "); s = n === 1 ? `One flip, three odd lines. They cross at (${name(E[0][0])}), one of 64 places, so its position is worth 6 bits` : E.length === 1 ? `${["", "", "Two", "Three", "Four"][n]} flips, ${bad.length} odd lines, and only one way to explain them with so few` : `${["", "", "Two", "Three", "Four"][n]} flips, ${bad.length} odd lines, and ${E.length} equally short explanations`; } else s = lit.size ? `One gold place changed, and ${lit.size} places had to change with it. No change is smaller than 8` : "Every line of four, across, down and through the layers, holds an even number of ones";
          ui.read(s);
        },
      };
    },
  });
}
