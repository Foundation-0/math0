/* Post 6. Three shares s₁ + s₂ + s₃ = 1 as a point of a triangle, and the same three numbers as three Ṭūsī
   couples of rolling radius r. D₃ = (3s₁-1)(3s₂-1)(3s₃-1) lies between -2r³ and 2r³ and touches an end exactly
   when two shares are equal. A point is three whole numbers over their sum. */
{
  const gcd = (a, b) => { while (b) [a, b] = [b, a % b]; return a; };
  /** Shares of the square after k rounds of incentres: 1/(2S+1) twice and 1/(3S+2), with S = (5/3)^k. */
  const square = (k) => { const F = 5 ** k, T = 3 ** k, p = 2 * F + T, q = 3 * F + 2 * T, g = gcd(q, p); return [q / g, q / g, p / g]; };
  const AT = { cone: () => [1, 1, 2], square, star: () => [1, 1, 1] };
  /** From three whole numbers: the shares, r, the phase, D₃ and the slack 2r³ - |D₃|. */
  const measure = (m) => {
    const n = m[0] + m[1] + m[2], s = m.map((x) => x / n), u = m.map((x) => (3 * x - n) / n), r = Math.sqrt((u[0] ** 2 + u[1] ** 2 + u[2] ** 2) / 6), D3 = u[0] * u[1] * u[2];
    return { n, s, u, r, D3, phase: Math.atan2((u[2] - u[1]) / Math.sqrt(12), u[0] / 2), slack: Math.max(0, 2 * r ** 3 - Math.abs(D3)), tau: r > 1e-12 ? M0H.clamp(D3 / (2 * r ** 3), -1, 1) : 0 };
  };

  M0H.figure("incentre-cone-defect", {
    shape: [1.75, 0.8],
    controls: {
      at: { type: "choice", label: "Point", options: [["cone", "Seven points on a cone"], ["square", "Incentre square"], ["star", "Equal shares"]], value: "cone" },
      depth: { type: "range", label: "Rounds", min: 0, max: 8, value: 1 },
    },
    data: { square, measure },
    make(ui) {
      "use strict";
      const { TAU, INK, GOLD, CYAN, VIOLET, RED, rgba, near, line, dot, ring, text, frac } = M0H, HUES = [GOLD, CYAN, VIOLET], N = 24;
      let m = AT[ui.v.at](ui.v.depth), P = null, shown = [], over = null;
      const free = () => { const n = m[0] + m[1] + m[2]; let q = m.map((x) => Math.round((x * N) / n)); q[2] = N - q[0] - q[1]; return q; };
      const pick = (x, y) => {   // the nearest point with shares in 24ths
        if (!P) return null;
        const [a, b, d] = P, det = (b[1] - d[1]) * (a[0] - d[0]) + (d[0] - b[0]) * (a[1] - d[1]);
        const s0 = ((b[1] - d[1]) * (x - d[0]) + (d[0] - b[0]) * (y - d[1])) / det, s1 = ((d[1] - a[1]) * (x - d[0]) + (a[0] - d[0]) * (y - d[1])) / det;
        if (Math.min(s0, s1, 1 - s0 - s1) < -0.04) return null;
        const i = M0H.clamp(Math.round(s0 * N), 0, N), j = M0H.clamp(Math.round(s1 * N), 0, N - i); return [i, j, N - i - j];
      };
      const put = (q) => { m = q; ui.set("at", null); };

      return {
        change(k) { if (k === "depth") ui.set("at", "square"); m = AT[ui.v.at](ui.v.depth); over = null; ui.settle(); },
        hover(x, y) { over = x === null ? null : pick(x, y); return over !== null; },
        tap(x, y) { const q = pick(x, y); if (q) { put(q); ui.settle(); } },
        key(k) {
          const by = { ArrowUp: [1, 0, -1], ArrowDown: [-1, 0, 1], ArrowRight: [0, -1, 1], ArrowLeft: [0, 1, -1] }[k]; if (!by) return false;
          const q = free().map((x, i) => x + by[i]);
          if (Math.min(...q) >= 0) { put(q); ui.settle(); } return true;
        },
        frame(c, w, h, t, dt) {
          const wide = w > 620, fs = M0H.clamp(w / 50, 13, 16), side = wide ? Math.min(w * 0.46, h * 0.86) : Math.min(w * 0.84, h * 0.5), tx = wide ? w * 0.27 : w / 2, ty = wide ? h * 0.1 : h * 0.055, H = side * 0.866;
          P = [[tx, ty], [tx - side / 2, ty + H], [tx + side / 2, ty + H]];
          const at = (s) => [0, 1].map((i) => s[0] * P[0][i] + s[1] * P[1][i] + s[2] * P[2][i]), poly = (l, hue) => { c.fillStyle = hue; c.beginPath(); l.forEach((s, i) => c[i ? "lineTo" : "moveTo"](...at(s))); c.closePath(); c.fill(); };
          const mid = [1 / 3, 1 / 3, 1 / 3], turn = (s, k) => [0, 1, 2].map((i) => s[(i + 3 - k) % 3]);
          for (let k = 0; k < 3; k++) {   // gold where one share is over a third, red where two are
            poly([[1, 0, 0], [2 / 3, 1 / 3, 0], mid, [2 / 3, 0, 1 / 3]].map((s) => turn(s, k)), rgba(GOLD, 0.15));
            poly([mid, [0, 2 / 3, 1 / 3], [0, 1 / 3, 2 / 3]].map((s) => turn(s, k)), rgba(RED, 0.2));
          }
          c.lineWidth = 1.6; c.strokeStyle = "rgba(220,214,255,.7)"; c.beginPath(); P.forEach((p, i) => c[i ? "lineTo" : "moveTo"](...p)); c.closePath(); c.stroke();
          c.lineWidth = 1; c.strokeStyle = rgba(INK, 0.35); c.setLineDash([4, 5]); for (let k = 0; k < 3; k++) line(c, at(turn([1, 0, 0], k)), at(turn([0, 0.5, 0.5], k))); c.setLineDash([]);
          [["s₁ = 1", P[0], 0, -0.75], ["s₂ = 1", P[1], 0.3, 1], ["s₃ = 1", P[2], -0.3, 1]].forEach(([s, p, a, b], k) => text(c, s, p[0] + a * fs, p[1] + b * fs, fs * 0.9, HUES[k]));
          for (let k = 0; k <= 8; k++) { const q = measure(square(k)); c.fillStyle = rgba(INK, 0.55); dot(c, ...at(q.s), 2.4); }
          c.fillStyle = rgba(INK, 0.9); dot(c, ...at([0.25, 0.25, 0.5]), 3); dot(c, ...at(mid), 3);
          if (over) { c.lineWidth = 1.2; c.strokeStyle = rgba(INK, 0.6); ring(c, ...at(measure(over).s), 8); }
          const q = measure(m); q.s.forEach((v, i) => { shown[i] = near(shown[i], v, dt); });
          const z = at(shown); c.fillStyle = "#07060f"; dot(c, ...z, 9); c.fillStyle = INK; dot(c, ...z, 6.5);

          // the three couples, enlarged when r is small
          const R = wide ? Math.min(w * 0.17, h * 0.31) : Math.min(w * 0.24, h * 0.155), cx = wide ? w * 0.76 : w * 0.5, cy = wide ? h * 0.4 : h * 0.72, u = shown.map((v) => 3 * v - 1), r = Math.sqrt((u[0] ** 2 + u[1] ** 2 + u[2] ** 2) / 6), ph = Math.atan2((u[2] - u[1]) / Math.sqrt(12), u[0] / 2), big = R * Math.min(1, r / 0.3);
          c.lineWidth = 1; c.strokeStyle = "rgba(245,241,232,.16)"; line(c, [cx - R * 1.06, cy], [cx + R * 1.06, cy]);
          c.strokeStyle = "rgba(220,214,255,.6)"; c.lineWidth = 1.5; ring(c, cx, cy, big);
          for (let k = 0; k < 3; k++) {
            const b = ph + (k * TAU) / 3, o = [cx + (big * Math.cos(b)) / 2, cy - (big * Math.sin(b)) / 2], x = cx + big * Math.cos(b);
            c.lineWidth = 1.3; c.strokeStyle = rgba(HUES[k], 0.7); ring(c, ...o, big / 2); c.lineWidth = 1.8; line(c, [cx, cy], o); line(c, o, [x, cy]);
            c.fillStyle = "#07060f"; dot(c, x, cy, 6.5); c.fillStyle = HUES[k]; dot(c, x, cy, 5);
          }
          text(c, "3s − 1 for each share", cx, cy - R - fs * 0.8, fs * 0.9, rgba(INK, 0.75));

          // where D₃ stands between its two ends
          const bw = wide ? w * 0.36 : w * 0.72, bx = cx - bw / 2, by = wide ? h * 0.86 : h * 0.945, tau = shown.tau = near(shown.tau, q.tau, dt);
          c.lineWidth = 5; c.strokeStyle = rgba(RED, 0.45); line(c, [bx, by], [cx, by]); c.strokeStyle = rgba(GOLD, 0.45); line(c, [cx, by], [bx + bw, by]);
          c.fillStyle = INK; dot(c, cx + (bw / 2) * tau, by, 7);
          text(c, "−2r³", bx, by - fs * 1.05, fs * 0.9, rgba(INK, 0.8), { align: "left" }); text(c, "D₃", cx, by - fs * 1.05, fs * 0.9, INK); text(c, "2r³", bx + bw, by - fs * 1.05, fs * 0.9, rgba(INK, 0.8), { align: "right" });

          const say = q.n < 1e4 ? m.map((x) => frac(x, q.n)).join(", ") : q.s.map((x) => x.toFixed(4)).join(", "), d = (q.D3 < 0 ? "−" : "") + Math.abs(q.D3).toFixed(5);
          ui.read(`Shares ${say}: r = ${q.r.toFixed(4)}, D₃ = ${d}. ${q.r < 1e-9 ? "All three are equal" : q.slack < 1e-12 ? `D₃ is at its ${q.D3 > 0 ? "upper" : "lower"} end, because two shares are equal` : `Slack below 2r³: ${q.slack.toFixed(5)}`}`);
        },
      };
    },
  });
}
