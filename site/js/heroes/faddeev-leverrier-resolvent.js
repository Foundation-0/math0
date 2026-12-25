/* Post 8. A chain of matrices B₀, B₁, ... made from S by products, traces and one division by a whole number each. The
   numbers uᵀB_m u are the coefficients of a polynomial in λ, and it equals det(I + λS) times uᵀ(I + λS)⁻¹u. The dots
   are the second way: invert the matrix at each λ. Everything is a fraction, so equal means equal. */
{
  const gcd = (a, b) => { while (b) [a, b] = [b, a % b]; return a < 0n ? -a : a; }, Q = (p, q = 1n) => { p = BigInt(p); q = BigInt(q); const g = (q < 0n ? -1n : 1n) * (gcd(p, q) || 1n); return [p / g, q / g]; };
  const add = (a, b) => Q(a[0] * b[1] + b[0] * a[1], a[1] * b[1]), mul = (a, b) => Q(a[0] * b[0], a[1] * b[1]), neg = (a) => [-a[0], a[1]], inv = (a) => Q(a[1], a[0]), O = Q(0), I1 = Q(1), val = (a) => Number(a[0]) / Number(a[1]);
  const say = (a) => `${a[0] < 0n ? "−" : ""}${a[0] < 0n ? -a[0] : a[0]}${a[1] === 1n ? "" : `/${a[1]}`}`, unit = (d) => Array.from({ length: d }, (_, i) => Array.from({ length: d }, (_, j) => (i === j ? I1 : O)));
  const sum = (l) => l.reduce(add, O), times = (A, B) => A.map((r) => B[0].map((_, j) => sum(r.map((x, k) => mul(x, B[k][j]))))), form = (B, u) => sum(u.flatMap((x, i) => u.map((y, j) => mul(mul(x, B[i][j]), y))));
  /** B₀ = I, e_m = tr(S·B_{m−1})/m and B_m = e_m·I − S·B_{m−1}. The last one is always zero. */
  const chain = (S) => { const d = S.length, e = [I1], B = [unit(d)]; for (let m = 1; m <= d; m++) { const M = times(S, B[m - 1]), t = mul(sum(M.map((r, i) => r[i])), Q(1, m)); e.push(t); B.push(M.map((r, i) => r.map((x, j) => add(i === j ? t : O, neg(x))))); } return { e, B }; };
  const at = (cs, x) => cs.reduceRight((s, c) => add(mul(s, x), c), O);
  /** The slow way: elimination on I + λS. Gives the determinant and uᵀ(I + λS)⁻¹u, or null where there is no inverse. */
  const direct = (S, u, x) => {
    const d = S.length, A = S.map((r, i) => [...r.map((v, j) => add(i === j ? I1 : O, mul(x, v))), u[i]]); let det = I1;
    for (let k = 0; k < d; k++) {
      const p = A.findIndex((r, i) => i >= k && r[k][0] !== 0n); if (p < 0) return { det: O, inside: null };
      if (p !== k) { [A[p], A[k]] = [A[k], A[p]]; det = neg(det); } det = mul(det, A[k][k]); const g = inv(A[k][k]); A[k] = A[k].map((v) => mul(v, g));
      A.forEach((r, i) => { if (i !== k && r[k][0] !== 0n) { const f = neg(r[k]); A[i] = r.map((v, j) => add(v, mul(f, A[k][j]))); } });
    }
    return { det, inside: sum(u.map((v, i) => mul(v, A[i][d]))) };
  };
  const CASES = {
    2: [[[0, 1], [-1, -1], [1, 0]], [-1, 2, -1], [0, 1]], 3: [[[0, 0, -1], [-1, 0, 1], [1, 1, 0], [0, 0, -1]], [1, -1, 1, 1], [0, 1, 0]],
    4: [[[1, 1, 1, 1], [0, 0, -1, 0], [1, 0, -1, -1], [0, 0, 0, 1], [-1, 0, -1, -1]], [1, 1, 1, 1, -1], [-1, 0, 0, -1]], 5: [[[1, 1, 0, 1, 1], [1, 0, -1, 0, 0], [1, 0, 1, 0, 0], [1, 0, -1, 0, 1], [-1, 0, 1, 0, -1], [1, 1, 0, 0, 1]], [-1, -1, 1, -1, 2, 1], [1, 1, 0, 1, 0]],
  };
  const STEP = 12, END = 18, scatter = (P, w, d) => Array.from({ length: d }, (_, a) => Array.from({ length: d }, (_, b) => Q(P.reduce((s, p, i) => s + w[i] * p[a] * p[b], 0))));
  const load = (d) => {
    const [P, w, v] = CASES[d], S = scatter(P, w, d), u = v.map((x) => Q(x)), { e, B } = chain(S), c = B.slice(0, d).map((M) => form(M, u)), more = S.map((r, i) => r.map((x, j) => add(x, mul(u[i], u[j])))), rows = [];
    for (let k = -END; k <= END; k++) { const x = Q(k, STEP); const r = { x, ...direct(S, u, x), joined: direct(more, u, x).det }; rows.push({ ...r, real: val(x), dot: r.inside && val(mul(r.det, r.inside)), rule: val(at(c, x)), green: val(r.joined) }); }
    const f = e.map(val), g = c.map(val), poly = (l, x) => l.reduceRight((s, v) => s * x + v, 0), xs = Array.from({ length: 6 * END + 1 }, (_, i) => (i - 3 * END) / (3 * STEP)); return { S, u, e, B, c, rows, lines: [f, g].map((l) => xs.map((x) => [x, poly(l, x)])).concat([xs.map((x) => [x, poly(f, x) + x * poly(g, x)])]) };
  };

  M0H.figure("faddeev-leverrier-resolvent", {
    shape: [1.55, 0.68],
    controls: {
      d: { type: "choice", label: "Dimension", options: [["2", "d = 2"], ["3", "d = 3"], ["4", "d = 4"], ["5", "d = 5"]], value: "3" },
      k: { type: "range", label: "λ", min: -END, max: END, value: 6, show: (v) => say(Q(v, STEP)) },
      join: { type: "toggle", label: "Add u as a new point", value: false },
    },
    data: { CASES, load, chain, at, direct, Q, add, mul, say, END },
    make(ui) {
      "use strict";
      const { INK, GOLD, CYAN, RED, GREEN, VIOLET, rgba, clamp, line, dot, ring, text } = M0H; let D = load(+ui.v.d), box = null; const inside = (x, y) => !!box && x >= box[0] && x <= box[0] + box[2] && y >= box[1] && y <= box[1] + box[3];
      return {
        change(k) { if (k === "d") D = load(+ui.v.d); },
        hover: (x, y) => x !== null && inside(x, y),
        tap(x, y) { if (inside(x, y)) ui.set("k", clamp(Math.round(((x - box[0]) / box[2]) * 2 * END) - END, -END, END)); },
        key(k) { const by = { ArrowRight: 1, ArrowUp: 1, ArrowLeft: -1, ArrowDown: -1 }[k]; if (!by) return false; ui.set("k", clamp(ui.v.k + by, -END, END)); return true; },
        frame(c, w, h) {
          const d = +ui.v.d, wide = w > 620, fs = clamp(w / 50, 13, 16), { B, e, c: cs, rows } = D, now = rows[ui.v.k + END], poly = at(cs, now.x), det = at(e, now.x);
          // the chain of matrices, each with its two numbers
          const n = d + 1, left = wide ? w * 0.1 : w * 0.02, slot = (w - left - w * 0.02) / n, s = Math.min(slot * 0.72, h * (wide ? 0.19 : 0.15)), y0 = h * (wide ? 0.075 : 0.06), top = Math.max(1, ...B.flat(2).map((v) => Math.abs(val(v)))), name = (m) => `B${"₀₁₂₃₄₅"[m]}`;
          for (let m = 0; m < n; m++) {
            const x0 = left + slot * (m + 0.5) - s / 2, q = s / d; text(c, name(m), x0 + s / 2, y0 - fs * 0.8, fs * 0.95, VIOLET);
            if (m) { const x = x0 - (slot - s) * 0.5, y = y0 + s / 2, r = Math.min(6, (slot - s) * 0.3); c.lineWidth = 1.4; c.strokeStyle = rgba(INK, 0.5); line(c, [x - r, y], [x + r, y]); line(c, [x + r, y], [x + r - 4, y - 4]); line(c, [x + r, y], [x + r - 4, y + 4]); }
            B[m].forEach((r, i) => r.forEach((v, j) => { const z = val(v), x = x0 + j * q, y = y0 + i * q; c.fillStyle = z ? rgba(z < 0 ? RED : CYAN, 0.18 + 0.7 * Math.sqrt(Math.abs(z) / top)) : "rgba(245,241,232,.06)"; c.fillRect(x, y, q - 1, q - 1); if (q > 15) text(c, say(v), x + q / 2, y + q / 2, Math.min(fs * 0.85, q * 0.55), INK); }));
            text(c, say(e[m]), x0 + s / 2, y0 + s + fs * 1.05, fs, GOLD); text(c, m < d ? say(cs[m]) : "0", x0 + s / 2, y0 + s + fs * 2.35, fs, m < d ? CYAN : rgba(INK, 0.5));
          }
          if (wide) { text(c, "from traces", w * 0.015, y0 + s + fs * 1.05, fs * 0.9, GOLD, { align: "left" }); text(c, "uᵀBu", w * 0.015, y0 + s + fs * 2.35, fs * 0.95, CYAN, { align: "left" }); } else text(c, "gold: from traces. blue: uᵀBu", w / 2, y0 + s + fs * 3.6, fs * 0.9, rgba(INK, 0.8));

          // both polynomials against λ, on a scale that is even near 0 and logarithmic further out
          const gx = w * (wide ? 0.1 : 0.12), gw = w - gx - w * 0.04, gy = y0 + s + fs * (wide ? 5.3 : 7.6), gh = h - gy - fs * 2.7, squash = (v) => Math.sign(v) * Math.log1p(Math.abs(v)); box = [gx, gy, gw, gh];
          const curves = [[D.lines[0], GOLD, val(det)], [D.lines[1], CYAN, val(poly)]]; if (ui.v.join) curves.push([D.lines[2], GREEN, val(add(det, mul(now.x, poly)))]);
          const seen = curves.flatMap(([l]) => l.map(([, v]) => squash(v))), hi = Math.max(1, ...seen) * 1.08, lo = Math.min(-0.8, ...seen) * 1.08, GX = (v) => gx + (gw * (v * STEP + END)) / (2 * END), GY = (v) => gy + (gh * (hi - squash(v))) / (hi - lo);
          for (const v of [-100, -30, -10, -3, -1, 0, 1, 3, 10, 30, 100]) if (squash(v) < hi && squash(v) > lo) { c.lineWidth = 1; c.strokeStyle = v ? "rgba(245,241,232,.1)" : "rgba(245,241,232,.35)"; line(c, [gx, GY(v)], [gx + gw, GY(v)]); text(c, String(v).replace("-", "−"), gx - 7, GY(v), fs * 0.82, rgba(INK, 0.65), { align: "right" }); }
          for (const k of [-1, -0.5, 0, 0.5, 1]) text(c, { "-1": "−1", "-0.5": "−1/2", 0: "0", 0.5: "1/2", 1: "1" }[k], GX(k), gy + gh + fs * 0.95, fs * 0.85, rgba(INK, 0.7)); text(c, "λ", gx + gw, gy + gh + fs * 0.95, fs, INK, { italic: true });
          for (const r of rows) if (r.inside === null) { const x = GX(r.real); c.lineWidth = 1.2; c.strokeStyle = rgba(RED, 0.75); c.setLineDash([4, 5]); line(c, [x, gy], [x, gy + gh]); c.setLineDash([]); }
          for (const [l, hue] of curves) { c.lineWidth = 2; c.strokeStyle = rgba(hue, 0.85); c.beginPath(); l.forEach(([x, v], i) => c[i ? "lineTo" : "moveTo"](GX(x), GY(v))); c.stroke(); }
          for (const r of rows) { const x = GX(r.real); c.fillStyle = CYAN; if (r.inside) dot(c, x, GY(r.dot), 2.8); else { c.lineWidth = 1.8; c.strokeStyle = RED; ring(c, x, GY(r.rule), 5); } if (ui.v.join) { c.fillStyle = GREEN; dot(c, x, GY(r.green), 2.8); } }
          const x = GX(now.real); c.lineWidth = 1.4; c.strokeStyle = rgba(INK, 0.6); line(c, [x, gy], [x, gy + gh]); for (const [, hue, v] of curves) { const y = GY(v); c.fillStyle = "#07060f"; dot(c, x, y, 7); c.fillStyle = hue; dot(c, x, y, 5); }
          const tags = [["det(I + λS)", GOLD], ["polynomial from the chain", CYAN], ...(ui.v.join ? [["determinant with u added", GREEN]] : [])]; let tx = gx + 6, ty = gy - fs * (wide ? 0.9 : 2.2); tags.forEach(([t, hue]) => { c.font = `${fs * 0.88}px KaTeX_Main, "Times New Roman", serif`; const long = c.measureText(t).width + 30; if (tx + long > w && tx > gx + 6) { tx = gx + 6; ty += fs * 1.25; } c.fillStyle = hue; dot(c, tx, ty, 4); text(c, t, tx + 10, ty, fs * 0.88, INK, { align: "left" }); tx += long; });
          const l = `λ = ${say(now.x)}: `; ui.read(l + (ui.v.join ? `the determinant goes from ${say(det)} to ${say(now.joined)}, a change of λ × ${say(poly)}${now.inside ? "" : ". There is no inverse here, and the rule still holds"}`
            : now.inside ? `by inverting, ${say(now.det)} × ${say(now.inside)} = ${say(mul(now.det, now.inside))}. From the chain, ${say(poly)}` : `I + λS has no inverse. The chain still gives ${say(poly)}`));
        },
      };
    },
  });
}
