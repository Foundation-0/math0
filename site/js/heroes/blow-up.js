/* Post 1. The balanced blow-up of an odd cycle: every vertex of C_n becomes a column of M twins and every
   edge a complete join. The two colours are the sides of a cut; gold edges have both ends on one side and
   must be deleted. A class between two opposite sides can cross over one vertex at a time: each move takes
   M edges off the gold list and puts M back, so the count, taken from the picture every frame, stays M². */
M0H.add((ui) => {
  "use strict";
  const { TAU, GOLD, CYAN, VIOLET, rgba, mix, ease, line, dot } = M0H, M = 7, RATE = 3;
  let n = 11;
  ui.choice("Length of the cycle", ["C₇", "C₉", "C₁₁"], (i) => { n = [7, 9, 11][i]; ui.restart(); }, 2);
  // the k-th move flips vertex k mod M of class floor(k / M) mod n; before any move, class c is on side c mod 2
  const flips = (id, k) => Math.max(0, Math.ceil((k - id) / (n * M)));

  return {
    still: 8.4, turns: true,
    frame(c, w, h, t) {
      const k = Math.floor(t * RATE), e = ease((t * RATE - k) * 1.4);
      const size = Math.min(w * 0.36, h * 0.5), at = M0H.view(w, h * 0.92, size, t * 0.1 + ui.yaw, 0.42 + ui.pitch, 3.8);
      const P = [], now = [], next = [];
      for (let i = 0; i < n; i++) for (let j = 0; j < M; j++) {
        const a = (i / n) * TAU, id = i * M + j;
        P.push(at([Math.cos(a), ((j - (M - 1) / 2) / M) * 0.78, Math.sin(a)]));
        now.push((i + flips(id, k)) % 2); next.push((i + flips(id, k + 1)) % 2);
      }
      const gold = [];
      let count = 0;
      c.globalCompositeOperation = "lighter";
      for (let i = 0; i < n; i++) for (let p = 0; p < M; p++) for (let q = 0; q < M; q++) {
        const a = i * M + p, b = ((i + 1) % n) * M + q, was = now[a] === now[b], will = next[a] === next[b];
        const g = (was ? 1 - e : 0) + (will ? e : 0), near = (P[a][2] + P[b][2]) / 2;
        if (was) count++;
        if (g < 1) { c.lineWidth = 1; c.strokeStyle = rgba(now[a] ? VIOLET : CYAN, (1 - g) * Math.max(0.09, 0.42 * near - 0.2)); line(c, P[a], P[b]); }
        if (g > 0) gold.push([P[a], P[b], g]);
      }
      for (const [a, b, g] of gold) {
        c.lineWidth = 7; c.strokeStyle = rgba(GOLD, 0.05 * g); line(c, a, b);
        c.lineWidth = 1.5; c.strokeStyle = rgba(GOLD, 0.62 * g); line(c, a, b);
      }
      c.globalCompositeOperation = "source-over";
      P.map((p, i) => [p, i]).sort((a, b) => a[0][2] - b[0][2]).forEach(([p, i]) => {
        const s = now[i] + (next[i] - now[i]) * e, col = mix(CYAN, VIOLET, s), r = (size / 62) * p[2] ** 2 * (now[i] === next[i] ? 1 : 1 + Math.sin(e * Math.PI) * 0.8);
        c.fillStyle = "rgba(7,6,15,.9)"; dot(c, p[0], p[1], r + 1.6);
        c.fillStyle = col; dot(c, p[0], p[1], r);
      });
      const N = n * M;
      ui.read(`${N} vertices, ${n * M * M} edges. Deleted: ${count} = ${N}²/${n * n}`);
    },
  };
});
