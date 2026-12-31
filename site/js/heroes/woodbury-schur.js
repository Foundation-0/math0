/* Post 6. Taking points out of a network one at a time. Each step divides by one pivot and leaves the Schur complement,
   in exact fractions. The square's interior points can go in any order: the same four-corner network is left and the
   pivots have the same product. For the Clebsch matrix A + 3I eleven pivots are positive and the rest is zero. */
{
  const gcd = (a, b) => { while (b) [a, b] = [b, a % b]; return a < 0n ? -a : a; };
  const Q = (n, d = 1n) => { n = BigInt(n); d = BigInt(d); if (d < 0n) { n = -n; d = -d; } const g = gcd(n, d) || 1n; return [n / g, d / g]; };
  const less = (a, b) => Q(a[0] * b[1] - b[0] * a[1], a[1] * b[1]), times = (a, b) => Q(a[0] * b[0], a[1] * b[1]), over = (a, b) => Q(a[0] * b[1], a[1] * b[0]);
  const show = ([n, d]) => `${n < 0n ? "−" : ""}${n < 0n ? -n : n}${d === 1n ? "" : `/${d}`}`, size = ([n, d]) => Number(n) / Number(d);
  /** The square with its centre, and incentres put into every triangle `rounds` times. Unit bars. Corners first. */
  const net = (rounds) => {
    const at = [[-1, 1], [1, 1], [1, -1], [-1, -1], [0, 0]], bars = [[0, 1], [1, 2], [2, 3], [3, 0], [0, 4], [1, 4], [2, 4], [3, 4]];
    let tri = [[0, 1, 4], [1, 2, 4], [2, 3, 4], [3, 0, 4]];
    for (let r = 0; r < rounds; r++) tri = tri.flatMap((t) => {
      const [a, b, c] = t.map((i) => at[i]), len = (p, q) => Math.hypot(p[0] - q[0], p[1] - q[1]), l = [len(b, c), len(c, a), len(a, b)], s = l[0] + l[1] + l[2], v = at.length;
      at.push([0, 1].map((i) => (l[0] * a[i] + l[1] * b[i] + l[2] * c[i]) / s)); t.forEach((i) => bars.push([i, v])); return [[t[0], t[1], v], [t[1], t[2], v], [t[2], t[0], v]];
    });
    const M = at.map(() => at.map(() => Q(0))); bars.forEach(([i, j]) => { M[i][j] = M[j][i] = Q(-1); M[i][i] = less(M[i][i], Q(-1)); M[j][j] = less(M[j][j], Q(-1)); });
    return { at, M, free: at.map((_, i) => i).slice(4) };
  };
  const clebsch = () => {
    const G = [1, 2, 4, 8, 15], at = [], put = (r, a) => [r * Math.sin((a * 2 * Math.PI) / 5), r * Math.cos((a * 2 * Math.PI) / 5)];
    at[0] = [0, 0]; G.forEach((g, i) => { at[g] = put(0.44, i); at[g ^ G[(i + 1) % 5]] = put(1.12, i + 0.5); at[G[(i + 4) % 5] ^ G[(i + 1) % 5]] = put(0.86, i); });
    return { at, M: at.map((_, i) => at.map((_, j) => Q(i === j ? 3 : G.includes(i ^ j) ? 1 : 0))), free: at.map((_, i) => i) };
  };
  /** Take the points out in the given order: the pivots, and the matrix on what is left. A zero pivot must have a zero row. */
  const reduce = (M, order) => {
    let A = M.map((r) => r.slice()); const pivots = [], gone = new Set();
    for (const v of order) {
      const p = A[v][v]; pivots.push(p); gone.add(v); if (p[0] === 0n) continue;
      const B = A.map((r) => r.slice()); A.forEach((r, i) => { if (!gone.has(i) && r[v][0] !== 0n) r.forEach((x, j) => { if (!gone.has(j) && A[v][j][0] !== 0n) B[i][j] = less(x, over(times(r[v], A[v][j]), p)); }); }); A = B;
    }
    return { A, pivots, gone };
  };
  const NETS = { r0: net(0), r1: net(1), r2: net(2), clebsch: clebsch() };

  M0H.figure("woodbury-schur", {
    shape: [1.75, 0.78],
    controls: {
      net: { type: "choice", label: "Network", options: [["r0", "Centre only"], ["r1", "5 inside"], ["r2", "17 inside"], ["clebsch", "Clebsch, A + 3I"]], value: "r1" },
      one: { type: "button", label: "Take one out" }, all: { type: "button", label: "Take all out" }, back: { type: "button", label: "Put back" },
    },
    data: { NETS, reduce, show, size },
    make(ui) {
      "use strict";
      const { INK, GOLD, CYAN, RED, GREEN, VIOLET, rgba, line, dot, ring, text } = M0H;
      let N, order, now, over = -1, P = [];
      const redo = () => { now = reduce(N.M, order); }, load = () => { N = NETS[ui.v.net]; order = []; over = -1; redo(); };
      const left = () => N.free.filter((v) => !now.gone.has(v)), take = (v) => { if (left().includes(v)) { order.push(v); redo(); } };
      const find = (x, y) => left().find((v) => P[v] && Math.hypot(P[v][0] - x, P[v][1] - y) < 18) ?? -1;
      load();
      return {
        change: load,
        press(k) { if (k === "one") { const l = left(); if (l.length) take(l.includes(over) ? over : l[l.length - 1]); } else if (k === "all") { order.push(...left().reverse()); redo(); } else { order.pop(); redo(); } },
        hover(x, y) { over = x === null ? -1 : find(x, y); return over >= 0; },
        tap(x, y) { const v = find(x, y); if (v >= 0) take(v); },
        key(k) {
          const l = left(), i = l.indexOf(over);
          if (k === "Backspace") { order.pop(); redo(); return true; }
          if (!l.length) return false;
          if (k === "ArrowRight" || k === "ArrowDown") over = l[(i + 1) % l.length]; else if (k === "ArrowLeft" || k === "ArrowUp") over = l[(Math.max(i, 0) + l.length - 1) % l.length];
          else if ((k === "Enter" || k === " ") && i >= 0) { take(over); const r = left(); over = r.length ? r[i % r.length] : -1; } else return false;
          return true;
        },
        frame(c, w, h) {
          const wide = w > 620, fs = M0H.clamp(w / 50, 13, 16), cl = ui.v.net === "clebsch", R = wide ? Math.min(w * 0.21, h * 0.37) : Math.min(w * 0.36, h * 0.27), cx = wide ? w * 0.27 : w / 2, cy = wide ? h * 0.5 : h * 0.31, { A, pivots, gone } = now, done = left().length === 0;
          P = N.at.map(([x, y]) => [cx + R * x, cy - R * y]);
          for (let i = 0; i < A.length; i++) for (let j = i + 1; j < A.length; j++) if (!gone.has(i) && !gone.has(j)) {
            const v = size(A[i][j]) * (cl ? 1 : -1); if (!v) continue;
            c.lineWidth = Math.min(7, 0.5 + 2.2 * Math.abs(v)); c.strokeStyle = rgba(v > 0 ? VIOLET : RED, cl ? 0.45 : 0.7); line(c, P[i], P[j]);
          }
          P.forEach(([x, y], v) => {
            if (gone.has(v)) { c.lineWidth = 1; c.strokeStyle = rgba(INK, 0.25); ring(c, x, y, 5); return; }
            const fix = !N.free.includes(v), zero = cl && A[v][v][0] === 0n; c.fillStyle = "#07060f"; dot(c, x, y, fix ? 13 : 9); c.fillStyle = fix ? CYAN : zero ? "#6d6885" : GOLD; dot(c, x, y, fix ? 10.5 : 7);
            if (v === over) { c.lineWidth = 2; c.strokeStyle = INK; ring(c, x, y, 13); }
          });
          if (done && !cl) {
            const side = show([-A[0][1][0], A[0][1][1]]), diag = show([-A[0][2][0], A[0][2][1]]);
            text(c, side, cx, cy - R - fs * 1.1, fs * 1.15, INK); text(c, side, cx, cy + R + fs * 1.1, fs * 1.15, INK); text(c, diag, cx + R * 0.5 + fs * 1.4, cy - R * 0.42, fs * 1.15, INK);
          }

          // the pivots in the order they were divided by
          const gx = wide ? w * 0.56 : w * 0.07, gw = wide ? w * 0.39 : w * 0.86, gy = wide ? h * 0.14 : h * 0.67, cols = wide ? 3 : 4, rows = Math.ceil(N.free.length / cols), rh = Math.min(wide ? h * 0.11 : h * 0.055, fs * 2.1);
          text(c, "pivots, in order", gx, gy - fs * 1.1, fs * 0.95, rgba(INK, 0.8), { align: "left" });
          for (let i = 0; i < N.free.length; i++) {
            const x = gx + (gw / cols) * (i % cols), y = gy + rh * (Math.floor(i / cols) + 0.45), p = pivots[i];
            if (!p) { c.lineWidth = 1; c.strokeStyle = rgba(INK, 0.3); ring(c, x + 5, y, 4); continue; }
            const s = show(p), pos = p[0] > 0n; c.fillStyle = pos ? GREEN : p[0] === 0n ? "#8d88a6" : RED; dot(c, x + 5, y, 5); text(c, s.length > 9 ? size(p).toFixed(4) : s, x + 16, y + 0.5, fs * 0.95, pos ? INK : rgba(INK, 0.65), { align: "left" });
          }
          const plus = pivots.filter((p) => p[0] > 0n), zero = pivots.length - plus.length, prod = plus.reduce(times, Q(1)), ty = gy + rh * rows + fs * 1.2;
          if (pivots.length && !cl) { const s = show(prod); text(c, `product = ${s.length > 20 ? size(prod).toPrecision(6) : s}`, gx, ty, fs, GOLD, { align: "left" }); }
          ui.read(!pivots.length ? (cl ? "Sixteen points, none taken out. The diagonal entries are all 3" : `${N.free.length} inside point${N.free.length > 1 ? "s" : ""}, every bar with conductance 1. Tap a gold point to take it out`)
            : cl ? `${plus.length} positive pivot${plus.length === 1 ? "" : "s"} and ${zero} zero${zero === 1 ? "" : "s"}. ${done ? "The matrix has 11 positive eigenvalues, 5 zero and none negative" : plus.length === 11 ? "Everything that is left is zero" : `${left().length} points left`}`
            : done ? `All out. Each side is ${show([-A[0][1][0], A[0][1][1]])} and each diagonal ${show([-A[0][2][0], A[0][2][1]])}, whatever the order. The pivots multiply to ${show(prod)}`
            : `Pivot ${pivots.length} of ${N.free.length} is ${show(pivots[pivots.length - 1])}. The network that is left looks the same from the corners`);
        },
      };
    },
  });
}
