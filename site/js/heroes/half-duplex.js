/* Post 5. One pool of ports for both directions. Batches lose cycles every time the direction changes. If g reads and g
   writes take turns, where g is the largest power of 2 that divides the read time, the read time is an odd multiple of g
   and every burst of writes falls into the gap between two bursts of reads. */
{
  const TILES = 512, two = (x) => x & -x;
  /** Buffers that let a pool of P ports work in every cycle, and one fewer never does. */
  const enough = (a, b, P) => Math.ceil((P * (a + b)) / 2) + +(P % 2 === 1 && (a + b) % 2 === 0 && two(a) !== two(b));
  /** Issue a list of moves [tile, 0 in or 1 out] strictly in order, each as early as the shared pool and the buffers allow. */
  const issue = (moves, B, a, b, P) => {
    const r = [], w = []; let t = 0, used = 0; const go = (at) => { if (at > t) { t = at; used = 0; } if (used === P) { t++; used = 0; } used++; return t; };
    for (const [i, out] of moves) if (out) w[i] = go(r[i] + a); else r[i] = go(i >= B ? w[i - B] + b : 0);
    return { r, w };
  };
  /** g reads, then g writes, and so on; with two ports or more, pairs of ports also do one of each in every cycle. */
  const turns = (n, a, b, P) => {
    const d = +(a % 2 === 0 && two(a) !== two(b)), g = two(a + d), r = [], w = [], k = Math.floor(P / 2);
    for (let t = 0; r.length < n; t++) { for (let i = 0; i < k; i++) { r.push(t); w.push(t + a); } if (P % 2 && Math.floor(t / g) % 2 === 0) { r.push(t); w.push(t + a + d); } }
    w.sort((x, y) => x - y); const moves = Array.from({ length: n }, (_, i) => [[r[i], 1, i, 0], [w[i], 0, i, 1]]).flat().sort((x, y) => x[0] - y[0] || x[1] - y[1] || x[2] - y[2]).map((e) => [e[2], e[3]]);
    return { ...issue(moves, enough(a, b, P), a, b, P), g };
  };
  /** Batches of U, so U = 1 is one tile at a time. */
  const batches = (n, U, B, a, b, P) => { const moves = []; for (let s = 0; s < n; s += U) for (const out of [0, 1]) for (let i = s; i < Math.min(n, s + U); i++) moves.push([i, out]); return { ...issue(moves, B, a, b, P), U }; };
  /** Two queues that both send as soon as they can, writes first. */
  const greedy = (n, B, a, b, P) => { const r = [], w = []; for (let t = 0; w.length < n; t++) { let k = 0; while (w.length < r.length && k < P && r[w.length] + a <= t) { w.push(t); k++; } while (r.length < n && k < P && (r.length < B || (r.length - B < w.length && w[r.length - B] + b <= t))) { r.push(t); k++; } } return { r, w, U: 0 }; };
  const ends = (s, b) => s.w.at(-1) + b;
  const rival = (n, B, a, b, P) => { let best = greedy(n, B, a, b, P); for (let U = 1; U <= B; U++) { const s = batches(n, U, B, a, b, P); if (ends(s, b) <= ends(best, b)) best = s; } return best; };

  M0H.figure("half-duplex", {
    shape: [1.7, 0.84],
    controls: {
      a: { type: "range", label: "Read time a", min: 1, max: 16, step: 1, value: 8 },
      b: { type: "range", label: "Write time b", min: 1, max: 8, step: 1, value: 1 },
      P: { type: "range", label: "Shared ports", min: 1, max: 3, step: 1, value: 1 },
    },
    data: { TILES, enough, turns, batches, greedy, rival, ends },
    make(ui) {
      "use strict";
      const { INK, GOLD, CYAN, VIOLET, rgba, line, box, text, clamp, num, path } = M0H, memo = new Map();
      const plans = (a, b, P) => { const k = `${a},${b},${P}`; if (!memo.has(k)) { const B = enough(a, b, P); memo.set(k, { B, mine: turns(TILES, a, b, P), old: rival(TILES, B, a, b, P) }); } return memo.get(k); };
      return {
        frame(c, w, h) {
          const { a, b, P } = ui.v, { B, mine, old } = plans(a, b, P), big = w > 620, fs = clamp(w / 48, 12.5, 16), L = w * 0.05, S = w * 0.9, show = big ? 48 : 30, u = S / show, apart = P * (a + b), block = h * (big ? 0.37 : 0.35);
          const strip = (s, y, label) => {
            text(c, label, L, y, fs * 0.92, rgba(INK, 0.82), { align: "left", italic: true });
            const y0 = y + fs * 0.9, cell = Math.min(u, (block * 0.34) / P, 20), use = Array.from({ length: show }, () => []), held = Array(show).fill(0);
            for (const [l, d] of [[s.r, 0], [s.w, 1]]) for (const t of l) if (t < show) use[t].push(d); s.r.forEach((t, i) => { for (let k = t; k < Math.min(show, s.w[i] + b); k++) held[k]++; });
            use.forEach((l, t) => { for (let k = 0; k < P; k++) { box(c, L + t * u + 0.8, y0 + k * cell, u - 1.6, cell - 1.6, 2.5); if (k < l.length) { c.fillStyle = rgba(l[k] ? GOLD : CYAN, 0.8); c.fill(); } else { c.lineWidth = 1; c.strokeStyle = rgba(INK, 0.22); c.stroke(); } } });
            const base = y + block * 0.86, up = (base - y0 - P * cell - fs * 0.6) / Math.max(B, 1), pts = []; held.forEach((v, t) => pts.push([L + t * u, base - v * up], [L + (t + 1) * u, base - v * up])); c.fillStyle = rgba(VIOLET, 0.2); path(c, [[L, base], ...pts, [L + S, base]]); c.fill(); c.lineWidth = 1.6; c.strokeStyle = VIOLET; path(c, pts); c.stroke(); c.lineWidth = 1; c.strokeStyle = rgba(INK, 0.35); line(c, [L, base], [L + S, base]);
            text(c, `${B} buffer${B > 1 ? "s" : ""}, held at each cycle`, L + 4, base + fs * 0.8, fs * 0.82, VIOLET, { align: "left" });
          };
          const T = ends(mine, b), Q = ends(old, b);
          strip(mine, h * 0.05, P % 2 ? `taking turns, ${mine.g} at a time: ${num(T)} cycles for ${TILES} tiles` : `a read and a write in every cycle: ${num(T)} cycles for ${TILES} tiles`); strip(old, h * 0.075 + block, `${old.U > 1 ? `best batches, ${old.U} at a time` : old.U ? "one tile at a time" : "two eager queues"}: ${num(Q)} cycles`);
          const y = h * 0.075 + 2 * block + fs * 0.6, bw = S * (big ? 0.6 : 0.5), x0 = L + S * (big ? 0.27 : 0.4), bh = Math.min((h * 0.98 - y) / 2, fs * 1.9); [["ports of their own", apart, INK], ["shared ports", B, VIOLET]].forEach(([s, v, col], k) => { text(c, s, x0 - 8, y + (k + 0.4) * bh, fs * 0.92, rgba(INK, 0.8), { align: "right" }); c.fillStyle = rgba(col, k ? 0.8 : 0.3); c.fillRect(x0, y + k * bh, (bw * v) / Math.max(apart, B), bh * 0.72); text(c, `${v} buffers`, x0 + (bw * v) / Math.max(apart, B) + 6, y + (k + 0.4) * bh, fs * 0.9, INK, { align: "left" }); });
          const gain = Q / T; ui.read(`Shared ports stay busy with ${B} buffer${B > 1 ? "s" : ""}, where separate ports need ${apart}. Taking turns is ${gain > 1.005 ? `${gain.toFixed(2)} times as fast as the best older plan` : "no faster than the best older plan here"}`);
        },
      };
    },
  });
}
