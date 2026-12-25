/* Post 5. Which fractions of a day come home at age n. For the unit β with β² = mβ + 1 they are the multiples of 1/g,
   where g is the greatest common divisor of U(n) and U(n−1) − 1 and U is the Fibonacci-like sequence of m.
   The bars are g for every age up to 36, on a scale of powers of ten; m = 1 is the golden clock. */
{
  const TOP = 36;
  const U = (m, n) => { let a = 0n, b = 1n; for (let i = 0; i < n; i++) [a, b] = [b, BigInt(m) * b + a]; return a; };
  const gcd = (a, b) => { while (b) [a, b] = [b, a % b]; return a < 0n ? -a : a; };
  const grid = (m, n) => gcd(U(m, n), U(m, n - 1) - 1n);
  /** The same number by the parity of n and of n/2. */
  const closed = (m, n) => {
    const r = n / 2;
    if (n % 2) return m % 2 && n % 3 === 0 ? [2n, "odd"] : [1n, "odd"];
    return r % 2 ? [U(m, r - 1) + U(m, r + 1), "V"] : [(m % 2 ? 1n : 2n) * U(m, r), "U"];
  };

  M0H.figure("return-grid", {
    shape: [1.7, 0.9],
    controls: {
      m: { type: "choice", label: "Unit", options: [["1", "m = 1, golden"], ["2", "m = 2, silver"], ["3", "m = 3"], ["4", "m = 4"]], value: "1" },
      n: { type: "range", label: "Age in years", min: 1, max: TOP, step: 1, value: 24 },
    },
    data: { U, grid, closed, TOP },
    make(ui) {
      "use strict";
      const { INK, GOLD, CYAN, VIOLET, rgba, line, dot, text, clamp, plot, num } = M0H, HUE = { V: GOLD, U: CYAN, odd: VIOLET };
      let bars = null;
      const find = (x, y) => (bars && x !== null && y >= bars.y && y <= bars.y + bars.h ? clamp(Math.round((x - bars.x) / bars.u + 0.5), 1, TOP) : 0);
      const step = (s) => (s >= 3600 ? `${+(s / 3600).toFixed(3)} hours` : s >= 60 ? `${+(s / 60).toFixed(3)} minutes` : s >= 1 ? `${+s.toFixed(3)} seconds` : `${+(s * 1000).toPrecision(3)} ms`);
      return {
        hover: (x, y) => find(x, y) > 0,
        tap(x, y) { const n = find(x, y); if (n) ui.set("n", n); },
        key(name) { const by = { ArrowLeft: -1, ArrowRight: 1 }[name]; if (!by) return false; ui.set("n", clamp(ui.v.n + by, 1, TOP)); return true; },
        frame(c, w, h) {
          const m = +ui.v.m, n = ui.v.n, g = Number(grid(m, n)), kind = closed(m, n)[1], fs = clamp(w / 48, 12.5, 16), L = w * 0.08, S = w * 0.88, y = h * 0.13, t = h * 0.09;
          // the day, with a mark at every fraction that is home at this age
          text(c, "one day, with every fraction that is home at this age", w / 2, h * 0.055, fs, rgba(INK, 0.8), { italic: true });
          c.fillStyle = rgba(INK, 0.07); c.fillRect(L, y, S, t);
          if (S / g < 2.2) { c.fillStyle = rgba(HUE[kind], 0.7); c.fillRect(L, y, S, t); } else { c.lineWidth = Math.min(2, S / g / 2); c.strokeStyle = HUE[kind]; for (let i = 0; i <= g; i++) line(c, [L + (i / g) * S, y], [L + (i / g) * S, y + t]); }
          for (const [v, s] of [[0, "00:00"], [0.25, "06:00"], [0.5, "12:00"], [0.75, "18:00"], [1, "24:00"]]) text(c, s, L + v * S, y + t + fs * 0.95, fs * 0.82, rgba(INK, 0.65));
          // g for every age
          const top = Math.ceil(Math.log10(Number(grid(m, 34))) + 0.2), by = h * 0.4, bh = h * 0.44, pow = ["1", "10", "100", "1,000", "10⁴", "10⁵", "10⁶", "10⁷", "10⁸", "10⁹", "10¹⁰", "10¹¹"];
          const [X, Y] = plot(c, { x: L, y: by, w: S, h: bh, xs: [0.5, TOP + 0.5], ys: [0, top], xt: [1, 6, 12, 18, 24, 30, 36].map((v) => [v, String(v)]), yt: pow.map((s, i) => [i, s]).filter(([i]) => i <= top && (top < 6 || i % 2 === 0)), xl: "age in years", yl: "marks in a day", fs });
          bars = { x: L, y: by, u: S / TOP, h: bh + fs };
          for (let i = 1; i <= TOP; i++) {
            const v = Math.log10(Number(grid(m, i))), k = closed(m, i)[1], bw = (S / TOP) * 0.62;
            c.fillStyle = rgba(HUE[k], i === n ? 1 : 0.42);
            if (v) c.fillRect(X(i) - bw / 2, Y(v), bw, Y(0) - Y(v)); else dot(c, X(i), Y(0) - 3, 2.2);
          }
          c.fillStyle = INK; dot(c, X(n), Y(Math.log10(g)) - 8, 3.5);
          const why = kind === "odd" ? "an odd age" : kind === "V" ? `${num(g)} = U(${n / 2 - 1}) + U(${n / 2 + 1})` : `${num(g)} = ${m % 2 ? "" : "2 × "}U(${n / 2})`;
          ui.read(g === 1 ? `m = ${m}, ${n} year${n === 1 ? "" : "s"}: only midnight is home, ${why}` : `m = ${m}, ${n} years: a mark every ${step(86400 / g)}. ${why === "an odd age" ? "Midnight and noon only, at an odd age" : why}`);
        },
      };
    },
  });
}
