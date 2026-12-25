/* Post 8. A chain of complex reflections I − τ·u·u* in three dimensions, stored as one block I − U·T·U*. T has a
   triangle of zeros, below or above, and which one depends on the order of the product. All phases are points of the
   circle with fractions for coordinates, so every error below is computed exactly and "0" means zero. */
{
  const gcd = (a, b) => { while (b) [a, b] = [b, a % b]; return a < 0n ? -a : a; };
  /** A complex number (a + bi)/d in whole numbers. */
  const Z = (a, b = 0n, d = 1n) => { a = BigInt(a); b = BigInt(b); d = BigInt(d); const g = (d < 0n ? -1n : 1n) * (gcd(gcd(a, b), d) || 1n); return [a / g, b / g, d / g]; };
  const add = (x, y) => Z(x[0] * y[2] + y[0] * x[2], x[1] * y[2] + y[1] * x[2], x[2] * y[2]), mul = (x, y) => Z(x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0], x[2] * y[2]), neg = (x) => [-x[0], -x[1], x[2]], conj = (x) => [x[0], -x[1], x[2]], O = Z(0), I1 = Z(1), val = (x) => [Number(x[0]) / Number(x[2]), Number(x[1]) / Number(x[2])], size = (x) => Math.hypot(...val(x));
  const sum = (l) => l.reduce(add, O), times = (A, B) => A.map((r) => B[0].map((_, j) => sum(r.map((x, k) => mul(x, B[k][j]))))), star = (A) => A[0].map((_, j) => A.map((r) => conj(r[j]))), plus = (A, B, s = I1) => A.map((r, i) => r.map((x, j) => add(x, mul(s, B[i][j])))), unit = (n) => Array.from({ length: n }, (_, i) => Array.from({ length: n }, (_, j) => (i === j ? I1 : O))), MINUS = Z(-1), worst = (A) => Math.max(...A.flat().map(size));
  const HALF = 16, TOP = 5, VECTORS = [[[1, 0], [1, 1], [0, 0]], [[0, 1], [1, 0], [1, 0]], [[1, 0], [0, 0], [-1, 1]], [[1, 1], [0, -1], [1, 0]], [[0, 0], [1, 0], [0, 1]]].map((u) => u.map(([a, b]) => Z(a, b))), START = [16, 6, -5, 10, -12];
  /** The point number s of 32 on the unit circle: a quarter turn for every 8, and (1 + ik/8)²/(1 + k²/64) for the rest. */
  const QUARTERS = [I1, Z(0, 1), Z(-1), Z(0, -1)], phase = (s) => { const q = Math.floor(s / 8), k = s - 8 * q; return mul(QUARTERS[(q + 8) % 4], Z(64 - k * k, 16 * k, 64 + k * k)); };
  const norm2 = (u) => sum(u.map((x) => mul(x, conj(x)))), mirror = (u, tau) => plus(unit(3), u.map((x) => u.map((y) => mul(mul(tau, x), conj(y)))), MINUS);
  /** The factor τ = (1 − z)/|u|². A zero vector has no length to divide by, so there τ is 1 − z. */
  const scalar = (u, s, half) => { const n = norm2(u), t = mul(add(I1, neg(phase(s))), n[0] ? Z(n[2], 0n, n[0]) : I1); return half ? mul(t, Z(1, 0, 2)) : t; };
  /** T, one reflection at a time. A new factor on the right adds a column −τ·T·U*u, one on the left a row −τ·u*U·T. */
  const block = (us, taus, right) => us.reduce((T, u, k) => {
    const old = us.slice(0, k), g = old.map((v) => sum(v.map((x, i) => mul(conj(x), u[i])))), edge = old.map((_, i) => neg(mul(taus[k], sum(old.map((_, j) => (right ? mul(T[i][j], g[j]) : mul(conj(g[j]), T[j][i])))))));
    return right ? [...T.map((r, i) => [...r, edge[i]]), [...old.map(() => O), taus[k]]] : [...T.map((r) => [...r, O]), [...edge, taus[k]]];
  }, []);
  const work = ({ r, steps, right, zero, half }) => {
    const us = VECTORS.slice(0, r).map((u, k) => (zero && !k ? [O, O, O] : u)), taus = us.map((u, k) => scalar(u, steps[k], half)), T = block(us, taus, right), U = [0, 1, 2].map((i) => us.map((u) => u[i]));
    const whole = us.reduce((M, u, k) => (right ? times(M, mirror(u, taus[k])) : times(mirror(u, taus[k]), M)), unit(3)), short = plus(unit(3), times(times(U, T), star(U)), MINUS), gap = plus(plus(T, star(T)), times(times(star(T), times(star(U), U)), T), MINUS);
    return { us, taus, T, U, whole, gap, errors: [worst(plus(whole, short, MINUS)), worst(plus(times(star(whole), whole), unit(3), MINUS)), worst(gap)] };
  };

  M0H.figure("householder-wy-block", {
    shape: [1.8, 0.7],
    controls: {
      order: { type: "choice", label: "Order of the product", options: [["right", "H₁ on the left"], ["left", "H₁ on the right"]], value: "right" },
      r: { type: "range", label: "Reflections", min: 1, max: TOP, value: 4 },
      k: { type: "range", label: "Chosen", min: 1, max: TOP, value: 2, show: (v) => `H${"₁₂₃₄₅"[v - 1]}` },
      s: { type: "range", label: "Its phase", min: -HALF, max: HALF, value: 6, show: (v) => `${Math.round((Math.atan2(...val(phase(v)).reverse()) * 180) / Math.PI)}°`.replace("-", "−") },
      zero: { type: "toggle", label: "Set u₁ = 0", value: false },
      half: { type: "toggle", label: "Halve every τ", value: false },
    },
    data: { work, phase, VECTORS, START, val, Z, add, mul, conj, size },
    make(ui) {
      "use strict";
      const { TAU, INK, GOLD, CYAN, RED, GREEN, VIOLET, rgba, clamp, line, dot, ring, box, text } = M0H, HUES = [GOLD, CYAN, GREEN, VIOLET, "#ffa07a"], steps = START.slice(); let D = null, wheel = null, grid = null;
      steps[ui.v.k - 1] = ui.v.s; const load = () => { D = work({ r: ui.v.r, steps, right: ui.v.order === "right", zero: ui.v.zero, half: ui.v.half }); }; load();
      const choose = (k) => { ui.set("k", clamp(k, 1, ui.v.r)); ui.set("s", steps[ui.v.k - 1]); }, aim = (s) => { ui.set("s", s); steps[ui.v.k - 1] = s; load(); };
      const near2 = (x, y) => !!wheel && Math.hypot(x - wheel[0], y - wheel[1]) < wheel[2] * 1.25, column = (x, y) => (grid && x >= grid[0] && x < grid[0] + grid[2] && y >= grid[1] && y < grid[1] + grid[2] ? 1 + Math.floor((ui.v.r * (x - grid[0])) / grid[2]) : 0);
      return {
        change(k) { if (k === "s") aim(ui.v.s); else { if (k === "k" || k === "r") choose(ui.v.k); load(); } },
        hover: (x, y) => x !== null && (near2(x, y) || column(x, y) > 0),
        tap(x, y) {
          const k = column(x, y); if (k) { choose(k); return; } if (!near2(x, y)) return; const to = Math.atan2(wheel[1] - y, x - wheel[0]); let best = 0, far = 9;
          for (let s = 1 - HALF; s <= HALF; s++) { const [a, b] = val(phase(s)), q = Math.hypot(a - Math.cos(to), b - Math.sin(to)); if (q < far) { far = q; best = s; } } aim(best);
        },
        key(k) { const by = { ArrowRight: 1, ArrowLeft: -1 }[k], up = { ArrowUp: -1, ArrowDown: 1 }[k]; if (by) aim(clamp(ui.v.s + by, -HALF, HALF)); else if (up) choose(ui.v.k + up); else return false; return true; },
        frame(c, w, h) {
          const { r, k: K } = ui.v, right = ui.v.order === "right", wide = w > 620, fs = clamp(w / 50, 13, 16), R = wide ? Math.min(w * 0.125, h * 0.24) : w * 0.165, cx = wide ? w * 0.16 : w * 0.235, cy = wide ? h * 0.45 : h * 0.23; wheel = [cx, cy, R];
          text(c, "phases", cx, cy - R - fs * 1.7, fs, INK); c.lineWidth = 1.4; c.strokeStyle = rgba(INK, 0.4); ring(c, cx, cy, R); c.lineWidth = 1; c.strokeStyle = "rgba(245,241,232,.15)"; line(c, [cx - R, cy], [cx + R, cy]); line(c, [cx, cy - R], [cx, cy + R]);
          // 1 − τ|u|² for each reflection. On the circle it is unitary
          for (const k of [...D.us.keys()].filter((i) => i !== K - 1).concat(K - 1)) { const n = norm2(D.us[k]), z = val(add(I1, neg(mul(D.taus[k], n[0] ? n : I1)))), on = k === K - 1, x = cx + R * z[0], y = cy - R * z[1]; c.lineWidth = on ? 2 : 1; c.strokeStyle = rgba(HUES[k], on ? 0.9 : 0.4); line(c, [cx, cy], [x, y]); c.fillStyle = "#07060f"; dot(c, x, y, on ? 12 : 9.5); c.fillStyle = rgba(HUES[k], on ? 1 : 0.75); dot(c, x, y, on ? 10 : 7.5); text(c, String(k + 1), x, y + 0.5, on ? 13 : 10.5, "#07060f"); }
          text(c, ui.v.half ? "halved: off the circle" : "on the circle", cx, cy + R + fs * 1.6, fs * 0.88, rgba(ui.v.half ? RED : INK, 0.85));

          // the triangular block: an arrow in each cell for size and direction
          const g = wide ? Math.min(w * 0.28, h * 0.6) : w * 0.42, gx = wide ? w * 0.345 : w * 0.53, gy = cy - g / 2, q = g / r, top = Math.max(1e-9, ...D.T.flat().map(size)), names = Array.from({ length: r }, (_, i) => `H${"₁₂₃₄₅"[i]}`), list = (right ? names : names.slice().reverse()).join(""); grid = [gx, gy, g];
          text(c, wide ? `the block T for ${list}` : `T for ${list}`, gx + g / 2, gy - fs * 1.1, fs, INK);
          D.T.forEach((row, i) => row.forEach((v, j) => {
            const x = gx + j * q, y = gy + i * q, blank = right ? j < i : j > i, z = val(v), s = size(v), hue = HUES[right ? j : i]; c.fillStyle = blank ? "rgba(245,241,232,.02)" : rgba(hue, 0.1 + (i === j ? 0.1 : 0)); c.fillRect(x, y, q - 2, q - 2);
            if (s) { const l = (q * 0.36 * (0.35 + 0.65 * (s / top))) / s, mx = x + q / 2 - 1, my = y + q / 2 - 1, a = [mx - z[0] * l, my + z[1] * l], b = [mx + z[0] * l, my - z[1] * l]; c.lineWidth = 2; c.strokeStyle = hue; line(c, a, b); c.fillStyle = hue; dot(c, b[0], b[1], 3.4); } else text(c, "0", x + q / 2 - 1, y + q / 2 - 1, Math.min(fs, q * 0.5), rgba(INK, blank ? 0.35 : 0.6));
            if (size(D.gap[i][j])) { c.lineWidth = 2; c.strokeStyle = RED; c.strokeRect(x + 1, y + 1, q - 4, q - 4); }
          }));
          text(c, `zeros ${right ? "below" : "above"} the diagonal`, gx + g / 2, gy + g + fs * 1.05, fs * 0.88, rgba(INK, 0.8));

          // three exact errors
          const ex = wide ? w * 0.68 : w * 0.07, ew = wide ? w * 0.29 : w * 0.86, rows = ["the product = I − U T U*", "Q*Q = I", "T + T* = T*(U*U)T"];
          rows.forEach((name, i) => { const y = wide ? h * (0.24 + 0.24 * i) : h * (0.57 + 0.145 * i), v = D.errors[i], hue = v ? RED : GREEN; text(c, name, ex, y, fs * 1.02, INK, { align: "left" }); c.fillStyle = "rgba(245,241,232,.08)"; box(c, ex, y + fs * 0.95, ew, 10, 5); c.fill(); if (v) { c.fillStyle = RED; box(c, ex, y + fs * 0.95, Math.max(10, ew * Math.min(1, v / 4)), 10, 5); c.fill(); } text(c, v ? `off by ${v.toFixed(3)}` : "error 0, exactly", ex, y + fs * 2.25, fs * 0.92, hue, { align: "left" }); });
          const [, e1, e2] = D.errors;
          ui.read(`${r === 1 ? "One reflection" : `${r} reflections`} in one block. ` + (e1 ? `Halving τ leaves the circle: Q isn't unitary (off by ${e1.toFixed(2)}), and the rule for T fails` : e2 ? `H₁ is now the identity and Q is still unitary, but the rule for T is off by ${e2.toFixed(3)}, twice the real part of τ₁` : ui.v.zero ? "With τ₁ = 0 as well, the rule for T holds again" : "Q is unitary, and the rule for T holds"));
        },
      };
    },
  });
}
