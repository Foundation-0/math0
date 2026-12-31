/* Post 3. One hidden block of eight bits from G(K, 8), and what a trail does to it. The curve is the defect the
   checker reports for each number of matching bits. A scout lands, flips one bit at a time while that lowers the
   defect, and stalls. Then the trail is paid: either on the bits of the best site so far, solved or not, or only
   on a block the checker has certified. The next scout draws each bit in proportion to the trail on its two
   values. A model of the credit rule in the post, much simpler than the hybrid itself. */
{
  const S = 8, defect = (n) => (n === S ? 0 : n >= 6 ? S + 1 - n : 2 + n);
  /** Scouts one after another. step() does one thing: land, flip a bit, or stall and pay the trail. */
  function colony(seed, credit) {
    const R = M0H.rng(seed), s = { bits: Array(S).fill(0), good: Array(S).fill(0), bad: Array(S).fill(0), scouts: 0, solved: false, flips: 0, best: null, stalled: false };
    s.n = () => s.bits.reduce((a, b) => a + b, 0);
    s.odds = (i) => (1 + s.good[i]) / (2 + s.good[i] + s.bad[i]);
    s.land = () => { s.bits = s.bits.map((_, i) => (R() < s.odds(i) ? 1 : 0)); s.scouts++; s.stalled = false; };
    s.flip = (i) => { s.bits[i] ^= 1; s.stalled = false; s.solved = s.n() === S; };
    s.pay = () => { for (let i = 0; i < S; i++) (s.best.bits[i] ? s.good : s.bad)[i]++; };
    s.step = () => {
      if (s.solved) return false;
      if (s.stalled) { s.land(); s.solved = s.n() === S; return true; }
      const n = s.n(), able = s.bits.map((b, i) => [i, n + (b ? -1 : 1)]).filter(([, to]) => defect(to) < defect(n));
      if (able.length) { s.flip(able[Math.floor(R() * able.length)][0]); s.flips++; }
      else {
        s.stalled = true;
        if (!s.best || defect(n) < s.best.defect) s.best = { defect: defect(n), bits: s.bits.slice() };
        if (credit === "any") s.pay();
      }
      if (s.solved) { s.best = { defect: 0, bits: s.bits.slice() }; s.pay(); }
      return true;
    };
    s.land(); s.solved = s.n() === S;
    return s;
  }

  M0H.figure("trap-block", {
    shape: [1.75, 0.8],
    controls: {
      credit: { type: "choice", label: "What earns a trail", options: [["any", "Any progress earns credit"], ["verified", "Verified only"]], value: "any" },
      again: { type: "button", label: "New start" },
    },
    data: { S, defect, colony },
    make(ui) {
      "use strict";
      const { INK, GOLD, CYAN, VIOLET, RED, GREEN, rgba, line, dot, ring, box, text } = M0H, RATE = 3.4;
      let seed = 4, s, clock = 0, at, spots = [], shown = [];
      const start = () => { s = colony(seed, ui.v.credit); at = s.n(); clock = 0; shown = []; if (M0H.reduced) for (let i = 0; i < 90 && s.step(); i++); };
      const height = (x) => { const i = Math.min(S - 1, Math.floor(x)), f = x - i, e = f * f * (3 - 2 * f); return defect(i) + (defect(i + 1) - defect(i)) * e; };   // through the nine true values; between them a guide for the eye
      const find = (x, y) => spots.findIndex(([a, b, q]) => x >= a && x <= a + q && y >= b && y <= b + q);
      start();

      return {
        moves: true, still: 1,
        change() { start(); ui.restart(); },
        press() { seed++; start(); ui.restart(); },
        step: (t) => { s.step(); return t; },
        hover: (x, y) => x !== null && find(x, y) >= 0,
        tap(x, y) { const i = find(x, y); if (i >= 0) { s.flip(i); ui.settle(); } },
        frame(c, w, h, t, dt) {
          if (ui.moving()) {
            clock += dt;
            // the first scout is slow enough to follow, and later ones run faster
            const every = 1 / (RATE * Math.min(6, 1 + s.scouts * 0.25));
            while (clock > every) { clock -= every; if (!s.step() && clock > every) { clock = 0; break; } }
          }
          const wide = w > 620, gw = wide ? w * 0.56 : w, gh = wide ? h : h * 0.5, fs = M0H.clamp(w / 50, 13, 16), x0 = gw * 0.13, x1 = gw * 0.95, y0 = gh * 0.84, y1 = gh * 0.12;
          const X = (v) => x0 + ((x1 - x0) * v) / S, Y = (v) => y0 - ((y0 - y1) * v) / 7.4, n = s.n();
          at = M0H.near(at, n, dt || (ui.moving() ? 0 : 1), 13);
          for (let i = 0; i <= S; i++) { text(c, String(i), X(i), y0 + fs * 1.1, fs * 0.9, rgba(INK, i === n ? 1 : 0.55)); }
          text(c, "matching bits", (x0 + x1) / 2, y0 + fs * 2.4, fs * 0.9, rgba(INK, 0.7), { italic: true });
          c.save(); c.translate(x0 - fs * 1.7, (y0 + y1) / 2); c.rotate(-Math.PI / 2); text(c, "defect", 0, 0, fs * 0.9, rgba(INK, 0.7), { italic: true }); c.restore();
          c.beginPath(); for (let v = 0; v <= S + 1e-9; v += 0.1) c.lineTo(X(v), Y(height(Math.min(S, v))));
          const g = c.createLinearGradient(X(0), 0, X(S), 0); g.addColorStop(0, RED); g.addColorStop(0.6, VIOLET); g.addColorStop(1, GOLD);
          c.strokeStyle = g; c.lineWidth = 2.6; c.stroke();
          for (let i = 0; i <= S; i++) { c.fillStyle = i === S ? GOLD : rgba(INK, 0.6); dot(c, X(i), Y(defect(i)), i === S ? 5 : 3); }
          text(c, "trap", X(0) + fs * 1.6, Y(2) + fs * 1.5, fs, "#ffb3c2", { italic: true }); text(c, "answer", X(S) - fs * 1.1, Y(0) - 2, fs, GOLD, { align: "right", italic: true });
          c.fillStyle = rgba(INK, 0.2); dot(c, X(at), Y(height(at)) - 6, 15); c.fillStyle = s.solved ? GOLD : INK; dot(c, X(at), Y(height(at)) - 6, 7);

          // the eight bits, and under each the trail on its right and wrong value
          const bx = wide ? w * 0.6 : w * 0.07, bw = (wide ? w * 0.36 : w * 0.86) / S, q = Math.min(bw - 5, 40), by = wide ? h * 0.2 : h * 0.6, long = wide ? h * 0.2 : h * 0.12, most = Math.max(4, ...s.good, ...s.bad), mid = by + q + long + (wide ? h * 0.09 : h * 0.045);
          text(c, "bits: ✓ matches, × does not", bx + (bw * S) / 2, by - fs * 1.1, fs * 0.9, rgba(INK, 0.75), { italic: true });
          spots = s.bits.map((_, i) => [bx + i * bw + (bw - q) / 2, by, q]);
          s.bits.forEach((b, i) => {
            const [x, y] = spots[i], cx = x + q / 2;
            box(c, x, y, q, q, 5); c.fillStyle = b ? rgba(GOLD, 0.85) : rgba(RED, 0.22); c.fill(); c.lineWidth = 1.2; c.strokeStyle = b ? GOLD : rgba(RED, 0.8); c.stroke();
            text(c, b ? "✓" : "×", cx, y + q / 2 + 1, q * 0.5, b ? "#07060f" : INK);
            [[s.good[i], GOLD, -1], [s.bad[i], RED, 1]].forEach(([v, col, up], j) => {
              const key = i * 2 + j; shown[key] = M0H.near(shown[key], v, dt || 1);
              const len = (long * shown[key]) / most;
              c.fillStyle = rgba(col, 0.85); box(c, cx - q * 0.3, up < 0 ? mid - 1 - len : mid + 1, q * 0.6, len, 3); c.fill();
            });
          });
          c.lineWidth = 1; c.strokeStyle = "rgba(245,241,232,.4)"; line(c, [bx, mid], [bx + bw * S, mid]);
          text(c, "trail on the right value", bx + (bw * S) / 2, mid - long - fs * 0.6, fs * 0.8, rgba(INK, 0.65)); text(c, "trail on the wrong value", bx + (bw * S) / 2, mid + long + fs * 0.8, fs * 0.8, rgba(INK, 0.65));
          const luck = s.bits.reduce((a, _, i) => a + s.odds(i), 0) / S;
          ui.read(s.solved ? `Solved by scout ${s.scouts}` : `Scout ${s.scouts}: ${n} of 8 bits match, defect ${defect(n)}${s.stalled ? ", stalled" : ""}. The next scout gets each bit right with chance ${luck.toFixed(2)}`);
        },
      };
    },
  });
}
