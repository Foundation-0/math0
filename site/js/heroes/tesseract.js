/* Post 2. The subsets of {1..d} are the corners of a d-cube, and moving along an edge adds one point.
   The lit corners are the members of one tight fibre. The seven (or five) fibres of a period are gone
   through in turn; the bars are the share of the members met so far that contain each point. */
{
  const set = (s) => [...s].reduce((m, x) => m | (1 << (x - 1)), 0), family = (s) => s.split(" ").map((x) => (x === "∅" ? 0 : set(x)));
  const a = family("∅ 1 2 12 123 4 14 24 124 1234"), b = family("∅ 1 2 12 124 3 13 23 123 1234"), s7 = family("∅ 3 4 34 123 124 1234");
  const u = family("∅ 1 23 123 145 12345"), v = family("∅ 1 45 145 123 12345");
  const big = [...Array(32).keys()].filter((m) => !(m & 1) || (m & 6) === 6 || (m & 24) === 24);
  const CASES = {
    124: { d: 4, top: 27, all: 55, period: [a, s7, s7, b, s7, s7, s7], sets: [7, 11] },
    145: { d: 5, top: 23, all: 47, period: [u, v, big, u, v], sets: [7, 25] },
  };
  const HOLD = 5, GAP = 0.9, STEP = 0.2;

  M0H.figure("tesseract", {
    shape: [1.7, 0.86],
    controls: { pair: { type: "choice", label: "The two 3-sets", options: [["124", "{1,2,3} and {1,2,4}"], ["145", "{1,2,3} and {1,4,5}"]], value: "124" } },
    data: { CASES },
    make(ui) {
      "use strict";
      const { TAU, INK, GOLD, CYAN, VIOLET, RED, GREEN, rgba, ease, line, dot } = M0H, HUES = [GOLD, CYAN, VIOLET, RED, GREEN];
      const name = (m) => (m ? [1, 2, 3, 4, 5].filter((x) => m & (1 << (x - 1))).join("") : "∅"), span = (f) => f.length * STEP + GAP;
      let shown = [];

      return {
        still: 19.5, turns: true, moves: true,
        change() { shown = []; ui.restart(); },
        /** To the end of the fibre being shown, then to the end of the next one. */
        step(t) {
          const { period } = CASES[ui.v.pair], total = period.reduce((s, f) => s + span(f), 0) + HOLD, lap = Math.floor(t / total) * total;
          let end = lap;
          for (const f of period) { const lit = end + f.length * STEP + 0.1; if (lit > t + 1e-6) return lit; end += span(f); }
          return t < end + 0.1 - 1e-6 ? end + 0.1 : lap + total + period[0].length * STEP + 0.1;
        },
        frame(c, w, h, t, dt) {
          const { d, period, top, all } = CASES[ui.v.pair], len = period.map(span), total = len.reduce((x, y) => x + y, 0) + HOLD;
          let clock = t % total, f = 0;
          while (f < period.length && clock >= len[f]) clock -= len[f++];
          const done = f === period.length, fibre = done ? period[f - 1] : period[f], lit = done ? fibre.length : Math.min(fibre.length, Math.floor(clock / STEP) + 1);
          const met = period.slice(0, f).flat().concat(done ? [] : fibre.slice(0, lit)), count = HUES.slice(0, d).map((_, i) => met.filter((m) => m & (1 << i)).length);

          const wide = w > 620, cw = wide ? w * 0.64 : w, ch = wide ? h : h * 0.66, r = Math.min(cw * 0.42, ch * 0.4);
          const turn = [[0, 3, 0.21], [1, 2, 0.16], [2, 3, 0.13], [0, 1, 0.07], [1, 4, 0.18], [0, 4, 0.11]].filter((q) => q[1] < d);
          const at = M0H.view(cw, ch, r * 1.08, 0.35 + ui.yaw, 0.28 + ui.pitch, 3.4);
          const Q = [...Array(1 << d).keys()].map((m) => {
            const x = [...Array(d).keys()].map((i) => (m & (1 << i) ? 1 : -1) / Math.sqrt(d));
            turn.forEach(([i, j, s], q) => { const g = 0.5 + q * 0.7 + t * s, co = Math.cos(g), si = Math.sin(g), p = x[i], z = x[j]; x[i] = co * p - si * z; x[j] = si * p + co * z; });
            let k = 1;
            for (let i = d - 1; i > 2; i--) k *= 2.7 / (2.7 - x[i] * k);
            return [x[0] * k, x[1] * k, x[2] * k];
          });
          const mid = [0, 1, 2].map((i) => Q.reduce((s, q) => s + q[i], 0) / Q.length), P = Q.map((q) => at(q.map((x, i) => x - mid[i])));
          const order = new Map(fibre.map((m, i) => [m, i])), glow = (m) => (!order.has(m) || order.get(m) >= lit ? 0 : done ? 1 : ease((clock - order.get(m) * STEP) / 0.25));
          c.globalCompositeOperation = "lighter";
          for (let m = 0; m < 1 << d; m++) for (let i = 0; i < d; i++) if (!(m & (1 << i))) {
            const q = m | (1 << i), g = Math.min(glow(m), glow(q));
            c.lineWidth = 1 + g * 1.6; c.strokeStyle = rgba(HUES[i], (d === 5 ? 0.24 : 0.45) + g * 0.6); line(c, P[m], P[q]);
            if (g) { c.lineWidth = 9; c.strokeStyle = rgba(HUES[i], 0.09 * g); line(c, P[m], P[q]); }
          }
          c.globalCompositeOperation = "source-over";
          const fs = Math.max(11, Math.min(17, r / 13)), order2 = [...P.keys()].sort((x, y) => P[x][2] - P[y][2]);
          for (const m of order2) {
            const g = glow(m), [x, y, k] = P[m];
            if (g) { c.fillStyle = `rgba(255,240,205,${0.13 * g})`; dot(c, x, y, fs * 1.5 * k); }
            c.fillStyle = "rgba(7,6,15,.85)"; dot(c, x, y, fs * 0.95 * k);
            c.lineWidth = 1.2; c.strokeStyle = g ? `rgba(255,240,205,${0.4 + 0.6 * g})` : "rgba(245,241,232,.22)"; c.beginPath(); c.arc(x, y, fs * 0.95 * k, 0, TAU); c.stroke();
            M0H.text(c, name(m), x, y + 0.5, (name(m).length > 3 ? 0.62 : 0.8) * fs * k, g ? INK : "rgba(245,241,232,.45)");
          }

          // the bars
          const bx = wide ? w * 0.69 : w * 0.12, bw = wide ? w * 0.23 : w * 0.72, y0 = wide ? h * 0.84 : h * 0.94, bh = wide ? h * 0.62 : h * 0.22, Y = (q) => y0 - (bh * Math.min(q, 0.75)) / 0.75;
          const gap = bw / d, small = Math.max(12, Math.min(16, w / 56));
          count.forEach((n, i) => {
            shown[i] = M0H.near(shown[i], met.length ? n / met.length : 0, dt || 1);
            const x = bx + gap * (i + 0.2), y = Y(shown[i]), fill = c.createLinearGradient(0, y, 0, y0);
            fill.addColorStop(0, rgba(HUES[i], 0.95)); fill.addColorStop(1, rgba(HUES[i], 0.18));
            c.fillStyle = fill; c.fillRect(x, y, gap * 0.6, y0 - y);
            if (y0 - y > small * 1.6) M0H.text(c, String(n), x + gap * 0.3, y + small * 0.85, small, "#07060f");
            M0H.text(c, String(i + 1), x + gap * 0.3, y0 + small, small, HUES[i]);
          });
          c.setLineDash([4, 5]); c.lineWidth = 1; c.strokeStyle = "rgba(245,241,232,.5)"; line(c, [bx, Y(0.5)], [bx + bw, Y(0.5)]); c.setLineDash([]);
          c.strokeStyle = GOLD; c.lineWidth = done ? 2 : 1; line(c, [bx, Y(top / all)], [bx + bw, Y(top / all)]);
          M0H.text(c, "1/2", bx + bw + 6, Y(0.5) - small * 0.55, small, "rgba(245,241,232,.75)", { align: "left" });
          M0H.text(c, `${top}/${all}`, bx + bw + 6, Y(top / all) + small * 0.65, small, GOLD, { align: "left" });
          ui.read(done ? `Full period: ${all} members, and every point is in exactly ${top} of them`
            : `Fibre ${f + 1} of ${period.length}. Members so far: ${met.length} of ${all}`);
        },
      };
    },
  });
}
