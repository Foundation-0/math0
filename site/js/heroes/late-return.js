/* Post 5. A clock with letters of one, two and three years (or four), and one with the golden scale but letters of one,
   three and four. A point is kept as a whole-number polynomial in β over q, so "the same point" is an equality.
   The letters from p/q are a tail and then a ring. A time that comes home has no tail. */
{
  const root = (k) => { let a = 1, b = 2; for (let i = 0; i < 80; i++) { const m = (a + b) / 2; let s = 0; for (let j = 1; j <= k; j++) s += m ** -j; if (s > 1) a = m; else b = m; } return (a + b) / 2; };
  /** deg and red: β^deg = red[0] + red[1]β + …; a branch is [years, what is subtracted after stretching]. */
  const CLOCKS = {
    3: { beta: root(3), red: [1, 1, 1], branches: [[1, [0, 0, 0]], [2, [0, 1, 0]], [3, [0, 1, 1]]] },
    4: { beta: root(4), red: [1, 1, 1, 1], branches: [[1, [0, 0, 0, 0]], [2, [0, 1, 0, 0]], [3, [0, 1, 1, 0]], [4, [0, 1, 1, 1]]] },
    gold: { beta: root(2), red: [1, 1], branches: [[1, [0, 0]], [3, [1, 1]], [4, [1, 3]]] },   // φ² = 1 + φ and φ³ + φ = 1 + 3φ
  };
  const CASES = {
    "25-26": ["3", 25, 26], "26-27": ["3", 26, 27], "27-28": ["3", 27, 28], "30-31": ["4", 30, 31], "1-2": ["gold", 1, 2],
  };
  const value = (K, s, q) => s.reduceRight((v, x) => v * K.beta + x, 0) / q;
  /** The letters from p/q, and the letter at which the ring begins. */
  const run = (clock, p, q) => {
    const K = CLOCKS[clock], widths = K.branches.map(([y]) => K.beta ** -y), seen = new Map(), out = [];
    let s = K.red.map((_, i) => (i ? 0 : p));
    for (;;) {
      const id = s.join(); if (seen.has(id)) return { letters: out, start: seen.get(id) };
      seen.set(id, out.length);
      const x = value(K, s, q); let i = 0, low = 0; while (i < widths.length - 1 && x >= low + widths[i] - 1e-12) low += widths[i++];
      const [years, off] = K.branches[i];
      for (let j = 0; j < years; j++) { const top = s.at(-1); s = s.map((_, d) => (d ? s[d - 1] : 0) + top * K.red[d]); }
      s = s.map((v, d) => v - q * off[d]); out.push(years);
    }
  };
  const memo = {}, trip = (id) => (memo[id] ||= (() => { const [k, p, q] = CASES[id], r = run(k, p, q), sum = (a) => a.reduce((x, y) => x + y, 0); return { ...r, p, q, k, tail: sum(r.letters.slice(0, r.start)), years: sum(r.letters.slice(r.start)), ring: r.letters.length - r.start }; })());

  M0H.figure("late-return", {
    shape: [1.6, 0.8],
    controls: { x: { type: "choice", label: "Fraction of a day", options: [["25-26", "25/26"], ["26-27", "26/27"], ["27-28", "27/28"], ["30-31", "30/31, up to 4 years"], ["1-2", "1/2, letters 1, 3, 4"]], value: "26-27" } },
    data: { CLOCKS, CASES, run, trip, value },
    make(ui) {
      "use strict";
      const { TAU, INK, GOLD, CYAN, VIOLET, GREEN, RED, rgba, line, dot, ring, text, clamp, num } = M0H, HUES = ["", GOLD, VIOLET, CYAN, GREEN], RATE = 5;
      return {
        moves: true, still: 1.7,
        step: (t) => (Math.floor(t * RATE + 1e-6) + 1) / RATE + 1e-6,
        frame(c, w, h, t) {
          const T = trip(ui.v.x), wide = w > 620, fs = clamp(w / 48, 12.5, 16), foot = h * 0.2, R = Math.min(w * (wide ? 0.27 : 0.33), (h - foot) * 0.39), cx = w * (wide ? 0.56 : 0.58), cy = (h - foot) * 0.52, shown = Math.min(T.ring, 240);
          const on = (i, r = R) => { const a = (i / T.ring) * TAU + TAU / 2; return [cx + Math.cos(a) * r, cy + Math.sin(a) * r]; };
          for (let j = 0; j < shown; j++) {   // a long ring is drawn from evenly spaced letters
            const i = Math.floor((j * T.ring) / shown), y = T.letters[T.start + i], a0 = (j / shown) * TAU + TAU / 2, pad = Math.min(0.012, TAU / shown / 5);
            c.lineCap = "butt"; c.lineWidth = 9 + 5 * y; c.strokeStyle = rgba(HUES[y], 0.75); c.beginPath(); c.arc(cx, cy, R, a0 + pad, a0 + TAU / shown - pad); c.stroke();
          }
          c.lineCap = "round";
          const gap = Math.min(46, (cx - R - w * 0.05) / Math.max(1, T.start + 0.6)), tx = (i) => cx - R - 16 - (T.start - i) * gap;
          for (let i = 0; i < T.start; i++) { const y = T.letters[i]; c.lineWidth = 9 + 5 * y; c.lineCap = "butt"; c.strokeStyle = rgba(HUES[y], 0.95); line(c, [tx(i) + 2, cy], [tx(i + 1) - 2, cy]); c.lineCap = "round"; if (gap > 13) text(c, String(y), (tx(i) + tx(i + 1)) / 2, cy + 26, fs * 0.9, HUES[y]); }
          if (T.start) { c.lineWidth = 2; c.strokeStyle = RED; ring(c, tx(0), cy, 6); (wide ? ["never here again"] : ["never here", "again"]).forEach((s, i, a) => text(c, s, Math.max(w * 0.02, tx(0) - 8), cy - 30 - (a.length - 1 - i) * fs * 1.15, fs * 0.95, "#ffb3c2", { align: "left" })); } else { c.lineWidth = 2; c.strokeStyle = CYAN; ring(c, ...on(0), 10); text(c, "home", cx - R - 24, cy, fs, CYAN, { align: "right" }); }
          text(c, `${T.p}/${T.q}`, cx, cy - fs * 1.3, fs * 1.8, INK); text(c, `${num(T.ring)} letter${T.ring > 1 ? "s" : ""}, ${num(T.years)} years`, cx, cy + fs * 0.5, fs, rgba(INK, 0.85)); text(c, T.ring > shown ? `(one in ${Math.round(T.ring / shown)} drawn)` : "once round", cx, cy + fs * 1.8, fs * 0.85, rgba(INK, 0.6), { italic: true });
          const n = Math.floor(t * RATE + 1e-6), e = t * RATE - n, inTail = n < T.start, p = inTail ? [tx(n + (e < 0 ? 0 : e)), cy] : on(((n - T.start) % T.ring) + e);
          c.fillStyle = "#07060f"; dot(c, p[0], p[1], 7); c.fillStyle = INK; dot(c, p[0], p[1], 5);
          // the key, and where the first failures lie
          const years = CLOCKS[T.k].branches.map(([y]) => y), ky = h * 0.045; years.forEach((y, i) => { const x = w * 0.03 + i * fs * 4.7; c.fillStyle = HUES[y]; c.fillRect(x, ky - 5, 10, 10); text(c, `${y} year${y > 1 ? "s" : ""}`, x + 15, ky, fs * 0.85, rgba(INK, 0.8), { align: "left" }); });
          const L = w * 0.08, S = w * 0.84, y = h - foot * 0.42;
          if (T.k === "3") {
            const X = (v) => L + ((v - 0.9608) / 0.0042) * S, G = 0.96159173517946807642;
            c.lineWidth = 3; c.strokeStyle = CYAN; line(c, [L, y], [X(G), y]); c.strokeStyle = rgba(RED, 0.7); line(c, [X(G), y], [L + S, y]); c.lineWidth = 2; c.strokeStyle = INK; line(c, [X(G), y - 9], [X(G), y + 9]);
            text(c, wide ? "γ₃ = 0.96159…, below which every fraction comes home" : "γ₃: all below it come home", X(G) + 8, y - fs * 1.1, fs * 0.92, INK, { align: "left" });
            for (const [a, b] of [[25, 26], [26, 27], [27, 28]]) { const here = b === T.q; c.fillStyle = a / b < G ? CYAN : RED; dot(c, X(a / b), y, here ? 7 : 4.5); text(c, `${a}/${b}`, X(a / b), y + fs * 1.25, fs * 0.95, here ? INK : rgba(INK, 0.6)); }
          } else if (T.k === "gold") {
            const F = CLOCKS.gold.beta, X = (v) => L + v * S; c.lineWidth = 6; c.lineCap = "butt"; c.strokeStyle = CYAN; line(c, [X(0), y], [X(1), y]); c.strokeStyle = RED; for (let l = 1; l < 16; l += 2) line(c, [X(1 - F ** (1 - 2 * l)), y], [X(1 - F ** (-1 - 2 * l)), y]); c.lineCap = "round";
            text(c, "red: fractions that do not come home", L, y - fs * 1.2, fs * 0.92, INK, { align: "left" }); c.fillStyle = INK; dot(c, X(0.5), y, 6); text(c, "1/2", X(0.5), y + fs * 1.3, fs * 0.95, INK);
          } else text(c, "Every fraction with a smaller denominator comes home.", w / 2, y, fs, rgba(INK, 0.8), { italic: true });
          const home = `${T.p}/${T.q} comes home after ${T.ring} letters and ${T.years} years`;
          ui.read(T.start ? `${T.p}/${T.q} is never reached again. After ${T.start} letter${T.start > 1 ? "s" : ""} and ${T.tail} years it falls into a ring of ${num(T.ring)} letter${T.ring > 1 ? "s" : ""} and ${num(T.years)} year${T.years > 1 ? "s" : ""}` : home);
        },
      };
    },
  });
}
