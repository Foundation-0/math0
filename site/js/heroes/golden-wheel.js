/* Post 5. The golden-angle wheel turns by 360 / phi^2 degrees at each step.
   At every Fibonacci count F_{m+2}, the circle divides into two arc lengths summing to 1 in Z[phi].
   Adding r further points splits r of the large arcs, giving three lengths that still add to 1 exactly. */
{
  const PHI = (1 + Math.sqrt(5)) / 2, STEP = 2 - PHI;
  const FIB = [0, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144];
  const zAdd = ([a, b], [c, d]) => [a + c, b + d];
  const zMul = ([a, b], [c, d]) => [a * c + b * d, a * d + b * c + b * d];
  const zScale = (n, [a, b]) => [n * a, n * b];
  /** Exact element a + b*phi for phi^(-k) in Z[phi]. */
  const phiNeg = (k) => { let x = [1, 0]; for (let i = 0; i < k; i++) x = zMul(x, [-1, 1]); return x; };
  /** Exact three-distance partition in Z[phi] for N >= 3. */
  const decompose = (N) => {
    let m = 2;
    while (FIB[m + 3] <= N) m++;
    const r = N - FIB[m + 2];
    const counts = [FIB[m + 1] - r, FIB[m] + r, r];
    const powers = [m, m + 1, m + 2];
    const sum = counts.reduce((acc, c, i) => zAdd(acc, zScale(c, phiNeg(powers[i]))), [0, 0]);
    return { m, r, counts, powers, sum };
  };
  /** Points of the N-step golden orbit, sorted around [0, 1), with each adjacent arc classified. */
  const orbit = (N) => {
    const d = decompose(N);
    const lens = d.powers.map((p) => PHI ** (-p));
    const pts = Array.from({ length: N }, (_, k) => {
      const raw = k * STEP;
      return { k, u: raw - Math.floor(raw) };
    }).sort((a, b) => a.u - b.u);
    const arcs = pts.map((p, i) => {
      const nxt = pts[(i + 1) % N];
      const gap = i + 1 < N ? nxt.u - p.u : 1 - p.u + nxt.u;
      let kind = 0, err = Math.abs(gap - lens[0]);
      for (let j = 1; j < 3; j++) { const e = Math.abs(gap - lens[j]); if (e < err) { err = e; kind = j; } }
      return { from: p.u, to: p.u + gap, gap, kind };
    });
    return { pts, arcs, d };
  };
  const sup = (k) => `⁻${String(k).split("").map((ch) => "⁰¹²³⁴⁵⁶⁷⁸⁹"[+ch]).join("")}`;

  M0H.figure("golden-wheel", {
    shape: [1.75, 0.8],
    controls: {
      N: { type: "range", label: "Points", min: 3, max: 60, step: 1, value: 16 },
      cut: { type: "choice", label: "Colouring", options: [["sturm", "Sturmian cut"], ["gaps", "By gap size"]], value: "sturm" },
    },
    data: { PHI, STEP, FIB, phiNeg, decompose, orbit },
    make(ui) {
      "use strict";
      const { INK, GOLD, CYAN, VIOLET, rgba, line, dot, ring, box, text, clamp } = M0H;
      const COLS = [GOLD, CYAN, VIOLET];
      const ang = (u) => -Math.PI / 2 + u * Math.PI * 2;
      return {
        change() {},
        frame(c, w, h) {
          const { N, cut } = ui.v, big = w > 620, fs = clamp(w / 50, 11.5, 15);
          const { pts, arcs, d } = orbit(N);
          const cx = big ? w * 0.27 : w * 0.5, cy = big ? h * 0.5 : h * 0.31;
          const R = big ? Math.min(w * 0.2, h * 0.38) : Math.min(w * 0.34, h * 0.22);

          // base ring and k = 1 spoke (137.51 deg)
          c.lineWidth = 1; c.strokeStyle = rgba(INK, 0.16); ring(c, cx, cy, R);
          const a1 = ang(STEP);
          c.strokeStyle = rgba(GOLD, 0.45); c.setLineDash([4, 4]);
          line(c, [cx, cy], [cx + R * Math.cos(a1), cy + R * Math.sin(a1)]);
          c.setLineDash([]);
          c.fillStyle = rgba(GOLD, 0.7); dot(c, cx + R * 0.56 * Math.cos(a1), cy + R * 0.56 * Math.sin(a1), 2.8);

          // coloured arcs around the rim showing the 2 or 3 gap lengths
          for (const a of arcs) {
            const pad = Math.min(0.015, a.gap * Math.PI * 0.25);
            c.lineWidth = 3.2; c.strokeStyle = rgba(COLS[a.kind], cut === "gaps" ? 0.92 : 0.45);
            c.beginPath(); c.arc(cx, cy, R, ang(a.from) + pad, ang(a.to) - pad); c.stroke();
          }

          // Sturmian complementary arc ticks at 0 and 1/phi
          if (cut === "sturm") {
            for (const u of [0, 1 / PHI]) {
              const th = ang(u);
              c.lineWidth = 1.4; c.strokeStyle = rgba(INK, 0.75);
              line(c, [cx + (R - 8) * Math.cos(th), cy + (R - 8) * Math.sin(th)], [cx + (R + 8) * Math.cos(th), cy + (R + 8) * Math.sin(th)]);
            }
          }

          // orbit points
          const splitStart = FIB[d.m + 2];
          for (const { k, u } of pts) {
            const th = ang(u), px = cx + R * Math.cos(th), py = cy + R * Math.sin(th);
            const col = cut === "sturm" ? (u < 1 / PHI ? GOLD : CYAN) : (k >= splitStart ? VIOLET : INK);
            c.fillStyle = col; dot(c, px, py, N > 36 ? 2.6 : 3.8);
          }
          text(c, `N = ${N}`, cx, cy - fs * 0.35, fs * 1.05, INK);
          text(c, d.r === 0 ? "2 gap sizes" : "3 gap sizes", cx, cy + fs * 0.75, fs * 0.8, rgba(INK, 0.72), { italic: true });

          // right (or bottom): exact Z[phi] three-distance breakdown
          const bx = big ? w * 0.53 : w * 0.08, by = big ? h * 0.14 : h * 0.6;
          const bw = big ? w * 0.43 : w * 0.84, bh = big ? h * 0.72 : h * 0.33;
          const eq = d.r === 0
            ? `${d.counts[0]} φ${sup(d.powers[0])} + ${d.counts[1]} φ${sup(d.powers[1])} = 1`
            : `${d.counts[0]} φ${sup(d.powers[0])} + ${d.counts[1]} φ${sup(d.powers[1])} + ${d.counts[2]} φ${sup(d.powers[2])} = 1`;
          text(c, eq, bx, by + fs * 0.4, fs * 1.02, INK, { align: "left" });
          text(c, `F${d.m + 2} = ${FIB[d.m + 2]},  r = ${d.r}   (sum in Z[φ] = ${d.sum[0]} + ${d.sum[1]}φ)`, bx, by + fs * 1.65, fs * 0.8, rgba(INK, 0.7), { align: "left", italic: true });

          const rowTop = by + fs * 2.8, rowStep = Math.max(22, (bh - fs * 5.2) / 3);
          for (let j = 0; j < 3; j++) {
            const cnt = d.counts[j], p = d.powers[j], share = cnt * (PHI ** (-p));
            const ry = rowTop + j * rowStep, col = COLS[j], z = phiNeg(p);
            const zTxt = `${z[0]} ${z[1] >= 0 ? "+" : "−"} ${Math.abs(z[1])}φ`;
            text(c, `${cnt} × φ${sup(p)}`, bx, ry + fs * 0.4, fs * 0.86, cnt ? col : rgba(INK, 0.35), { align: "left" });
            text(c, `(${zTxt})`, bx + bw, ry + fs * 0.4, fs * 0.74, rgba(INK, cnt ? 0.62 : 0.25), { align: "right" });
            const barY = ry + fs * 1.05, barH = Math.max(5, Math.min(10, rowStep * 0.26));
            box(c, bx, barY, bw, barH, 3); c.fillStyle = rgba(INK, 0.08); c.fill();
            if (share > 0) {
              box(c, bx, barY, Math.max(3, bw * share), barH, 3);
              c.fillStyle = rgba(col, 0.78); c.fill();
            }
          }

          // stacked unit circle strip
          const sy = rowTop + 3 * rowStep + fs * 0.35, sh = Math.max(8, Math.min(14, bh * 0.07));
          let acc = 0;
          for (let j = 0; j < 3; j++) {
            const share = d.counts[j] * (PHI ** (-d.powers[j]));
            if (share > 0) {
              c.fillStyle = rgba(COLS[j], 0.82);
              c.fillRect(bx + acc * bw, sy, share * bw, sh);
              acc += share;
            }
          }
          c.lineWidth = 1; c.strokeStyle = rgba(INK, 0.35); c.strokeRect(bx, sy, bw, sh);
          text(c, "total circumference = 1", bx + bw * 0.5, sy + sh + fs * 0.9, fs * 0.78, rgba(INK, 0.7), { italic: true });

          ui.read(
            d.r === 0
              ? `${N} points (a Fibonacci count): two arc lengths, ${d.counts[0]} of φ${sup(d.powers[0])} and ${d.counts[1]} of φ${sup(d.powers[1])}, adding up to 1 exactly in Z[φ]`
              : `${N} points: three arc lengths, ${d.counts[0]} of φ${sup(d.powers[0])}, ${d.counts[1]} of φ${sup(d.powers[1])} and ${d.counts[2]} of φ${sup(d.powers[2])}, adding up to 1 exactly in Z[φ]`
          );
        },
      };
    },
  });
}
