/* Post 5. Letters that cost different amounts. The best mixture gives a letter of cost c the share ρ^−c, where the shares
   add to one. The bits lost by using all letters equally are the area under (θ − s) Var(s), where Var(s) is the spread
   of the cost when a letter of cost c has weight e^−sc and θ = ln ρ. Below: the largest tree of words within a budget. */
{
  const SETS = { "1,2": [1, 2], "1,3": [1, 3], "1,1,2": [1, 1, 2], "1,2,3": [1, 2, 3] };
  const root = (c) => { let a = 1, b = c.length + 1; for (let i = 0; i < 90; i++) { const m = (a + b) / 2; if (c.reduce((s, x) => s + m ** -x, 0) > 1) a = m; else b = m; } return (a + b) / 2; };
  const spread = (c, s) => { const w = c.map((x) => Math.exp(-s * x)), z = w.reduce((a, b) => a + b, 0), m = w.reduce((a, x, i) => a + x * c[i], 0) / z; return w.reduce((a, x, i) => a + x * (c[i] - m) ** 2, 0) / z; };
  /** ρ, the capacity in bits a year, what equal use gives, and the gap twice: as a divergence and as an area. */
  const facts = (c) => {
    const rho = root(c), top = Math.log(rho), mean = c.reduce((a, b) => a + b, 0) / c.length, n = 2000;
    let area = 0; for (let i = 0; i < n; i++) { const s = ((i + 0.5) / n) * top; area += ((top - s) * spread(c, s) * top) / n; }
    return { rho, top, mean, best: Math.log2(rho), equal: Math.log2(c.length) / mean, gap: c.reduce((a, x) => a + Math.log2(rho ** x / c.length), 0) / c.length / mean, area: area / mean / Math.LN2 };
  };
  const leaves = (c, b) => Math.max(1, c.reduce((s, x) => s + (x <= b ? leaves(c, b - x) : 0), 0));

  M0H.figure("cost-tree", {
    shape: [1.75, 0.82],
    controls: {
      costs: { type: "choice", label: "Cost of each letter", options: Object.keys(SETS).map((k) => [k, k.replaceAll(",", ", ")]), value: "1,2" },
      budget: { type: "range", label: "Budget", min: 1, max: 5, step: 1, value: 5, show: (v) => `${v} year${v > 1 ? "s" : ""}` },
    },
    data: { SETS, facts, leaves },
    make(ui) {
      "use strict";
      const { INK, GOLD, CYAN, VIOLET, rgba, line, dot, text, clamp, plot, path } = M0H, HUES = [GOLD, VIOLET, CYAN];
      return {
        frame(c, w, h) {
          const cost = SETS[ui.v.costs], F = facts(cost), b = ui.v.budget, L = leaves(cost, b), big = w > 620, fs = clamp(w / 48, 12.5, 16), pw = big ? w * 0.36 : w * 0.74, px = big ? w * 0.08 : w * 0.14, ph = h * (big ? 0.42 : 0.19), py = h * (big ? 0.38 : 0.26);
          // equal shares against the best ones
          const by = h * (big ? 0.1 : 0.05), bh = Math.max(15, h * 0.05), bar = (y, share, s) => { let x = px; cost.forEach((v, i) => { const u = share(v) * pw; c.fillStyle = rgba(HUES[i], 0.75); c.fillRect(x, y, u - 2, bh); if (u > 22) text(c, String(v), x + u / 2, y + bh / 2 + 1, fs * 0.85, "#07060f"); x += u; }); text(c, s, px - 7, y + bh / 2, fs * 0.82, rgba(INK, 0.75), { align: "right" }); };
          text(c, "how often each letter is used", px, by - fs * 0.9, fs * 0.9, rgba(INK, 0.7), { align: "left", italic: true }); bar(by, () => 1 / cost.length, "equal"); bar(by + bh * 1.35, (v) => F.rho ** -v, "best");
          // the loss as an area
          const f = (s) => (F.top - s) * spread(cost, s), N = 60, pts = Array.from({ length: N + 1 }, (_, i) => (i / N) * F.top), ym = Math.max(...pts.map(f)) * 1.15;
          const [X, Y] = plot(c, { x: px, y: py, w: pw, h: ph, xs: [0, F.top], ys: [0, ym], xt: [[0, "0, equal use"], [F.top, "ln ρ, best use"]], yl: "remaining tilt × spread of the cost", fs });
          path(c, [[X(0), Y(0)], ...pts.map((s) => [X(s), Y(f(s))]), [X(F.top), Y(0)]]); c.fillStyle = rgba(GOLD, 0.28); c.fill(); path(c, pts.map((s) => [X(s), Y(f(s))])); c.lineWidth = 2.2; c.strokeStyle = GOLD; c.stroke();
          text(c, "the area is the loss", X(F.top * 0.3), Y(ym * 0.24), fs * 0.95, INK, { italic: true });
          // the tree
          const tx = big ? w * 0.53 : w * 0.1, tw = big ? w * 0.43 : w * 0.82, ty = big ? h * 0.12 : h * 0.6, th = h * (big ? 0.7 : 0.31), dx = tw / L; let next = 0;
          for (let y = 0; y <= b; y++) { c.lineWidth = 1; c.strokeStyle = rgba(INK, 0.1); line(c, [tx, ty + (y / b) * th], [tx + tw, ty + (y / b) * th]); text(c, String(y), tx - 9, ty + (y / b) * th, fs * 0.8, rgba(INK, 0.6), { align: "right" }); }
          const grow = (age) => {
            const kids = cost.filter((v) => v <= b - age).length, y = ty + (age / b) * th; if (cost.reduce((s, x) => s + (x <= b - age ? leaves(cost, b - age - x) : 0), 0) < 2 || !kids) { const x = tx + (next++ + 0.5) * dx; c.fillStyle = INK; dot(c, x, y, clamp(dx * 0.3, 1.2, 4.5)); return [x, y]; }
            const at = cost.map((v, i) => (v <= b - age ? [grow(age + v), i] : null)).filter(Boolean), x = (at[0][0][0] + at.at(-1)[0][0]) / 2; c.lineWidth = clamp(dx * 0.22, 0.7, 2.4); for (const [p, i] of at) { c.strokeStyle = rgba(HUES[i], 0.85); line(c, [x, y], p); } return [x, y];
          };
          grow(0); text(c, `years spent: ${L} words end within ${b}`, tx + tw / 2, ty + th + fs * 1.7, fs * 0.95, rgba(INK, 0.8), { italic: true });
          ui.read(`Costs ${ui.v.costs.replaceAll(",", ", ")}: at best ${F.best.toFixed(4)} bits a year, with equal use ${F.equal.toFixed(4)}, so ${F.gap.toFixed(4)} is lost. A budget of ${b} holds ${L} word${L > 1 ? "s" : ""}, and never more than ρ^${b} = ${(F.rho ** b).toFixed(2)}`);
        },
      };
    },
  });
}
