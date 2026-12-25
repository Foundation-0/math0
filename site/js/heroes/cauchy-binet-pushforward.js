/* Post 8. Weighted points of the plane. Every pair has a term: the two weights times the squared area between the two
   arrows. The sum over all pairs is one number read off the 2 × 2 matrix S = Σ w·u·uᵀ. The grid shows ordered pairs,
   so each pair stands there twice. The points and weights are whole numbers, so nothing is rounded. */
{
  const POINTS = [[3, 1], [-1, 2], [2, -2], [-3, -1], [1, 3], [-2, -3], [4, -1], [0, -4], [-4, 2], [2, 4], [-1, -2], [3, -3]], WEIGHTS = [2, 3, 1, 2, 1, 2, 1, 1, 1, 1, 2, 1], HALF = 4;
  const dot2 = (a, b) => a[0] * b[0] + a[1] * b[1], det = (M) => (M.length ? M[0].reduce((s, x, j) => s + (j % 2 ? -x : x) * det(M.slice(1).map((r) => r.filter((_, k) => k !== j))), 0) : 1);
  const subsets = (n, p, from = 0) => (p ? Array.from({ length: Math.max(0, n - from) }, (_, i) => from + i).flatMap((i) => subsets(n, p - 1, i + 1).map((r) => [i, ...r])) : [[]]);
  /** The term of some points: the product of their weights times the determinant of all their dot products. */
  const term = (pts, w, I) => I.reduce((s, i) => s * w[i], det(I.map((i) => I.map((j) => dot2(pts[i], pts[j])))));
  const scatter = (pts, w) => pts.reduce(([a, b, c], [x, y], i) => [a + w[i] * x * x, b + w[i] * x * y, c + w[i] * y * y], [0, 0, 0]);
  /** The coefficients of det(I + λS): 1, the trace, the determinant, and nothing after that. */
  const coeffs = ([a, b, c]) => [1, a + c, a * c - b * b, 0];
  const show = (v) => String(v).replace("-", "−");

  M0H.figure("cauchy-binet-pushforward", {
    shape: [1.95, 0.68],
    controls: {
      p: { type: "choice", label: "Points taken at a time", options: [["1", "Singles"], ["2", "Pairs"], ["3", "Triples"]], value: "2" },
      n: { type: "range", label: "Points", min: 2, max: 12, value: 6 },
      w: { type: "range", label: "Weight of the chosen point", min: -3, max: 5, value: 2, show },
    },
    data: { POINTS, WEIGHTS, subsets, term, scatter, coeffs, det },
    make(ui) {
      "use strict";
      const { INK, GOLD, CYAN, RED, VIOLET, rgba, clamp, line, dot, ring, text, num } = M0H;
      const pts = POINTS.map((p) => p.slice()), w = WEIGHTS.slice(); let at = 0, pair = [0, 1], plane = null, grid = null;
      w[0] = ui.v.w;
      const choose = (i) => { at = i; ui.set("w", w[i]); if (!pair.includes(i)) pair = [i, pair[0]]; };
      const inside = (b, x, y) => !!b && x >= b[0] && x <= b[0] + b[2] && y >= b[1] && y <= b[1] + b[2];
      const cell = (x, y) => { if (ui.v.p === "3" || !inside(grid, x, y)) return null; const q = grid[2] / ui.v.n, i = clamp(Math.floor((y - grid[1]) / q), 0, ui.v.n - 1), j = clamp(Math.floor((x - grid[0]) / q), 0, ui.v.n - 1); return ui.v.p === "2" || i === j ? [i, j] : null; };
      return {
        change(k) { if (k === "w") w[at] = ui.v.w; if (k === "n") { if (at >= ui.v.n) choose(0); if (pair.some((i) => i >= ui.v.n)) pair = [0, 1]; } },
        hover: (x, y) => x !== null && (inside(plane, x, y) || !!cell(x, y)),
        tap(x, y) {
          const c = cell(x, y); if (c) { choose(c[0]); pair = c; return; }
          if (!inside(plane, x, y)) return;
          const q = plane[2] / (2 * HALF + 1), to = [Math.floor((x - plane[0]) / q) - HALF, HALF - Math.floor((y - plane[1]) / q)].map((v) => clamp(v, -HALF, HALF)), hit = pts.findIndex((p, i) => i < ui.v.n && p[0] === to[0] && p[1] === to[1]);
          if (hit >= 0) choose(hit); else pts[at] = to;
        },
        key(k) {
          const by = { ArrowRight: [1, 0], ArrowLeft: [-1, 0], ArrowUp: [0, 1], ArrowDown: [0, -1] }[k];
          if (by) pts[at] = pts[at].map((v, i) => clamp(v + by[i], -HALF, HALF)); else if (k === "Enter") choose((at + 1) % ui.v.n); else return false;
          return true;
        },
        frame(c, W, H) {
          const n = ui.v.n, p = +ui.v.p, wide = W > 620, fs = clamp(W / 50, 13, 16), P = pts.slice(0, n), S = scatter(P, w), e = coeffs(S), all = subsets(n, p).map((I) => term(P, w, I)), sum = all.reduce((a, b) => a + b, 0);
          const s = wide ? Math.min(W * 0.4, H * 0.8) : W * 0.7, x0 = wide ? W * 0.03 : W * 0.15, y0 = wide ? H * 0.13 : H * 0.055, q = s / (2 * HALF + 1), X = (v) => x0 + (v + HALF + 0.5) * q, Y = (v) => y0 + (HALF + 0.5 - v) * q, o = [X(0), Y(0)]; plane = [x0, y0, s];
          text(c, "the points and their weights", x0 + s / 2, y0 - fs * 0.85, fs * 0.95, INK);
          c.fillStyle = "rgba(170,165,255,.05)"; c.fillRect(x0, y0, s, s); c.fillStyle = "rgba(245,241,232,.22)"; for (let a = -HALF; a <= HALF; a++) for (let b = -HALF; b <= HALF; b++) dot(c, X(a), Y(b), 1.1);
          c.lineWidth = 1; c.strokeStyle = "rgba(245,241,232,.2)"; line(c, [x0, Y(0)], [x0 + s, Y(0)]); line(c, [X(0), y0], [X(0), y0 + s]);
          const [i, j] = pair;
          if (p === 2 && i !== j) {   // the area between two arrows, which may reach past the edge of the plane
            c.save(); c.beginPath(); c.rect(x0, y0, s, s); c.clip(); const [a, b] = [P[i], P[j]]; c.beginPath(); c.moveTo(...o); c.lineTo(X(a[0]), Y(a[1])); c.lineTo(X(a[0] + b[0]), Y(a[1] + b[1])); c.lineTo(X(b[0]), Y(b[1])); c.closePath(); c.fillStyle = rgba(GOLD, 0.2); c.fill(); c.lineWidth = 1.3; c.strokeStyle = rgba(GOLD, 0.8); c.stroke(); c.restore();
          }
          P.forEach((a, k) => {
            const on = p === 2 ? pair.includes(k) : k === at, z = [X(a[0]), Y(a[1])], hue = w[k] < 0 ? RED : w[k] ? CYAN : INK; c.lineWidth = on ? 2 : 1; c.strokeStyle = rgba(on ? GOLD : INK, on ? 0.95 : 0.25); line(c, o, z);
            const r = clamp(q * 0.36, 8.5, 13); c.fillStyle = "#07060f"; dot(c, ...z, r + 1.5); c.fillStyle = rgba(hue, w[k] ? 0.9 : 0.3); dot(c, ...z, r); text(c, show(w[k]), z[0], z[1] + 0.5, r * 1.25, "#07060f"); if (k === at) { c.lineWidth = 2; c.strokeStyle = GOLD; ring(c, ...z, r + 3.5); }
          });

          // every term: the diagonal for singles, both triangles for ordered pairs, a sheet of zeros for triples
          const g = wide ? Math.min(W * 0.27, H * 0.62) : W * 0.52, gx = wide ? W * 0.475 : W * 0.05, gy = wide ? H * 0.16 : y0 + s + fs * 2.6, big = Math.max(1, ...all.map(Math.abs)); grid = [gx, gy, g];
          text(c, ["", "one term for each point", "a term for each ordered pair", "a term for each triple"][p], gx + g / 2, gy - fs * 0.9, fs * 0.92, INK);
          if (p < 3) {
            const u = g / n;
            for (let a = 0; a < n; a++) for (let b = 0; b < n; b++) {
              const x = gx + b * u, y = gy + a * u; c.fillStyle = "rgba(245,241,232,.04)"; c.fillRect(x, y, u - 1, u - 1); if ((p === 1) !== (a === b)) continue;
              const v = term(P, w, p === 1 ? [a] : [a, b]); if (v) { c.fillStyle = rgba(v < 0 ? RED : CYAN, 0.12 + 0.75 * Math.sqrt(Math.abs(v) / big)); c.fillRect(x, y, u - 1, u - 1); }
              if (u > 27) text(c, show(v), x + u / 2, y + u / 2, Math.min(fs * 0.85, (u * 1.7) / Math.max(3, show(v).length)), INK);
              if (p === 2 ? (a === i && b === j) || (a === j && b === i) : a === at) { c.lineWidth = 2; c.strokeStyle = GOLD; c.strokeRect(x, y, u - 1, u - 1); }
            }
          } else { const m = Math.max(1, Math.ceil(Math.sqrt(all.length))), u = g / m; all.forEach((v, k) => { const x = gx + (k % m) * u, y = gy + Math.floor(k / m) * u; c.fillStyle = "rgba(245,241,232,.07)"; c.fillRect(x, y, u - 1, u - 1); text(c, show(v), x + u / 2, y + u / 2, Math.min(fs, u * 0.7), rgba(INK, 0.7)); }); }
          text(c, p === 2 ? `half of the grid: ${show(sum)}` : `sum: ${show(sum)}`, gx + g / 2, gy + g + fs * 1.1, fs, CYAN);

          // the small table, and the same number read off it
          const mx = wide ? W * 0.885 : W * 0.79, my = gy + (wide ? g * 0.24 : g * 0.2), dx = clamp(W * 0.05, 24, 40), dy = fs * 1.5; text(c, "S", mx, my - dy * 1.6, fs * 1.15, VIOLET);
          [[S[0], -1, -1], [S[1], 1, -1], [S[1], -1, 1], [S[2], 1, 1]].forEach(([v, a, b]) => text(c, show(v), mx + (a * dx) / 1.2, my + (b * dy) / 2, fs * 1.05, INK));
          c.lineWidth = 1.5; c.strokeStyle = VIOLET; for (const a of [-1, 1]) { const x = mx + a * dx * 1.7; c.beginPath(); c.moveTo(x - a * 5, my - dy); c.lineTo(x, my - dy); c.lineTo(x, my + dy); c.lineTo(x - a * 5, my + dy); c.stroke(); }
          [["trace", 1], ["determinant", 2], ["nothing left", 3]].forEach(([name, k]) => { const y = my + dy * 1.9 + (k - 1) * fs * (wide ? 2.5 : 2.2); text(c, name, mx, y, fs * 0.85, rgba(INK, k === p ? 0.95 : 0.45)); text(c, show(e[k]), mx, y + fs * 1.1, fs * 1.1, k === p ? CYAN : rgba(INK, 0.45)); });
          const what = ["", "points", "pairs", "triples"][p], from = p === 1 ? `${show(S[0])} + ${show(S[2]).replace(/^−(.*)$/, "(−$1)")}` : p === 2 ? `${show(S[0])}·${show(S[2]).replace(/^−(.*)$/, "(−$1)")} − ${show(S[1]).replace(/^−(.*)$/, "(−$1)")}²` : "";
          ui.read(p === 3 ? `${num(all.length)} ${what}, and every term is 0. Three arrows in a plane span no volume` : `${num(all.length)} ${what} add up to ${show(sum)}. From S alone: ${from} = ${show(e[p])}. Forming S takes ${4 * n} products`);
        },
      };
    },
  });
}
