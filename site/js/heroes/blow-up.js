/* Post 1. The balanced blow-up of an odd cycle: every vertex of C_n becomes a column of m twins and every
   edge a complete join. The two colours are the sides of a cut; gold edges have both ends on one side and
   must be deleted. A class between two opposite sides can cross over one vertex at a time: each move takes
   m edges off the gold list and puts m back, so the count, taken from the picture every frame, stays m². */
M0H.figure("blow-up", {
  shape: [1.8, 1.05],
  controls: {
    n: { type: "choice", label: "Length of the cycle", options: [["5", "C₅"], ["7", "C₇"], ["9", "C₉"], ["11", "C₁₁"]], value: "11" },
    m: { type: "range", label: "Copies m", min: 1, max: 9, value: 7 },
  },
  make(ui) {
    "use strict";
    const { TAU, GOLD, CYAN, VIOLET, rgba, mix, ease, line, dot } = M0H, RATE = 3;

    return {
      still: 8.4, turns: true, moves: true,
      step: (t) => (Math.floor(t * RATE + 1e-6) + 1) / RATE,
      frame(c, w, h, t) {
        const n = +ui.v.n, m = ui.v.m, k = Math.floor(t * RATE + 1e-6), e = ease((t * RATE - k) * 1.4);
        // the k-th move flips vertex k mod m of class floor(k / m) mod n; before any move, class i is on side i mod 2
        const flips = (id, moves) => Math.max(0, Math.ceil((moves - id) / (n * m)));
        const size = Math.min(w * 0.36, h * 0.5), at = M0H.view(w, h * 0.94, size, t * 0.1 + ui.yaw, 0.42 + ui.pitch, 3.8);
        const P = [], now = [], next = [];
        for (let i = 0; i < n; i++) for (let j = 0; j < m; j++) {
          const a = (i / n) * TAU, id = i * m + j;
          P.push(at([Math.cos(a), ((j - (m - 1) / 2) / 7) * 0.78, Math.sin(a)]));
          now.push((i + flips(id, k)) % 2); next.push((i + flips(id, k + 1)) % 2);
        }
        const gold = [];
        let count = 0;
        c.globalCompositeOperation = "lighter";
        for (let i = 0; i < n; i++) for (let p = 0; p < m; p++) for (let q = 0; q < m; q++) {
          const a = i * m + p, b = ((i + 1) % n) * m + q, was = now[a] === now[b], will = next[a] === next[b];
          const g = (was ? 1 - e : 0) + (will ? e : 0), near = (P[a][2] + P[b][2]) / 2;
          if (was) count++;
          if (g < 1) { c.lineWidth = m < 4 ? 1.5 : 1; c.strokeStyle = rgba(now[a] ? VIOLET : CYAN, (1 - g) * Math.max(0.09, 0.42 * near - 0.2) * (m < 4 ? 1.7 : 1)); line(c, P[a], P[b]); }
          if (g > 0) gold.push([P[a], P[b], g]);
        }
        for (const [a, b, g] of gold) {
          c.lineWidth = 7; c.strokeStyle = rgba(GOLD, 0.05 * g); line(c, a, b);
          c.lineWidth = 1.5; c.strokeStyle = rgba(GOLD, 0.62 * g); line(c, a, b);
        }
        c.globalCompositeOperation = "source-over";
        P.map((p, i) => [p, i]).sort((a, b) => a[0][2] - b[0][2]).forEach(([p, i]) => {
          const s = now[i] + (next[i] - now[i]) * e, r = (size / 58) * p[2] ** 2 * (now[i] === next[i] ? 1 : 1 + Math.sin(e * Math.PI) * 0.8);
          c.fillStyle = "rgba(7,6,15,.9)"; dot(c, p[0], p[1], r + 1.6);
          c.fillStyle = mix(CYAN, VIOLET, s); dot(c, p[0], p[1], r);
        });
        const N = n * m;
        ui.read(`${N} vertices, ${N * m} edges. Deleted: ${count} = ${N}²/${n * n}`);
      },
    };
  },
});
