/* Post 2. The subsets of {1..d} are the corners of a d-cube, and moving along an edge adds one point.
   The lit corners are the members of one tight fibre. The seven (or five) fibres of a period are gone
   through in turn; the bars are the share of the members met so far that contain each point. */
M0H.add((ui) => {
  "use strict";
  const { TAU, INK, GOLD, CYAN, VIOLET, RED, GREEN, rgba, ease, line, dot } = M0H, HUES = [GOLD, CYAN, VIOLET, RED, GREEN];
  const set = (s) => [...s].reduce((m, x) => m | (1 << (x - 1)), 0), family = (s) => s.split(" ").map((x) => (x === "∅" ? 0 : set(x)));
  const a = family("∅ 1 2 12 123 4 14 24 124 1234"), b = family("∅ 1 2 12 124 3 13 23 123 1234"), s7 = family("∅ 3 4 34 123 124 1234");
  const u = family("∅ 1 23 123 145 12345"), v = family("∅ 1 45 145 123 12345");
  const big = [...Array(32).keys()].filter((m) => !(m & 1) || (m & 6) === 6 || (m & 24) === 24);
  const CASES = [
    { d: 4, top: 27, all: 55, period: [a, s7, s7, b, s7, s7, s7], sets: [7, 11] },
    { d: 5, top: 23, all: 47, period: [u, v, big, u, v], sets: [7, 25] },
  ];
  const HOLD = 5, GAP = 0.9, STEP = 0.2;
  let K = CASES[0], shown = [];
  ui.choice("The two 3-sets", ["{1,2,3} and {1,2,4}", "{1,2,3} and {1,4,5}"], (i) => { K = CASES[i]; shown = []; ui.restart(); });
  M0H.cases = CASES;
  const name = (m) => (m ? [1, 2, 3, 4, 5].filter((x) => m & (1 << (x - 1))).join("") : "∅");

  return {
    still: 19.5, turns: true,
    frame(c, w, h, t, dt) {
      const { d, period, top, all } = K, len = period.map((f) => f.length * STEP + GAP), total = len.reduce((x, y) => x + y, 0) + HOLD;
      let clock = t % total, f = 0;
      while (f < period.length && clock >= len[f]) clock -= len[f++];
      const done = f === period.length, fibre = done ? period[f - 1] : period[f], lit = done ? fibre.length : Math.min(fibre.length, Math.floor(clock / STEP) + 1);
      const met = period.slice(0, f).flat().concat(done ? [] : fibre.slice(0, lit)), count = HUES.slice(0, d).map((_, i) => met.filter((m) => m & (1 << i)).length);

      const wide = w > 680, cw = wide ? w * 0.62 : w, ch = wide ? h : h * 0.66, r = Math.min(cw * 0.42, ch * 0.4);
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
      const fs = Math.max(11, Math.min(17, r / 14)), order2 = [...P.keys()].sort((x, y) => P[x][2] - P[y][2]);
      c.textAlign = "center"; c.textBaseline = "middle";
      for (const m of order2) {
        const g = glow(m), [x, y, k] = P[m];
        if (g) { c.fillStyle = `rgba(255,240,205,${0.13 * g})`; dot(c, x, y, fs * 1.5 * k); }
        c.fillStyle = "rgba(7,6,15,.85)"; dot(c, x, y, fs * 0.95 * k);
        c.lineWidth = 1.2; c.strokeStyle = g ? `rgba(255,240,205,${0.4 + 0.6 * g})` : "rgba(245,241,232,.22)"; c.beginPath(); c.arc(x, y, fs * 0.95 * k, 0, TAU); c.stroke();
        c.font = `${(name(m).length > 3 ? 0.62 : 0.8) * fs * k}px KaTeX_Main, serif`; c.fillStyle = g ? INK : "rgba(245,241,232,.45)"; c.fillText(name(m), x, y + 0.5);
      }

      // the bars
      const bx = wide ? w * 0.68 : w * 0.12, bw = wide ? w * 0.26 : w * 0.72, y0 = wide ? h * 0.82 : h * 0.94, bh = wide ? h * 0.6 : h * 0.2, Y = (q) => y0 - (bh * Math.min(q, 0.75)) / 0.75;
      const gap = bw / d, small = Math.max(12, Math.min(16, w / 60));
      count.forEach((n, i) => {
        const want = met.length ? n / met.length : 0, prev = shown[i] === undefined || !dt ? want : shown[i];
        shown[i] = prev + (want - prev) * Math.min(1, dt * 9);
        const x = bx + gap * (i + 0.2), y = Y(shown[i]), fill = c.createLinearGradient(0, y, 0, y0);
        fill.addColorStop(0, rgba(HUES[i], 0.95)); fill.addColorStop(1, rgba(HUES[i], 0.18));
        c.fillStyle = fill; c.fillRect(x, y, gap * 0.6, y0 - y);
        c.font = `${small}px KaTeX_Main, serif`; c.fillStyle = "#07060f"; if (y0 - y > small * 1.6) c.fillText(String(n), x + gap * 0.3, y + small * 0.85);
        c.fillStyle = HUES[i]; c.fillText(String(i + 1), x + gap * 0.3, y0 + small);
      });
      c.textAlign = "left"; c.font = `${small}px KaTeX_Main, serif`;
      c.setLineDash([4, 5]); c.lineWidth = 1; c.strokeStyle = "rgba(245,241,232,.5)"; line(c, [bx, Y(0.5)], [bx + bw, Y(0.5)]); c.setLineDash([]);
      c.strokeStyle = GOLD; c.lineWidth = done ? 2 : 1; line(c, [bx, Y(top / all)], [bx + bw, Y(top / all)]);
      c.fillStyle = "rgba(245,241,232,.75)"; c.fillText("1/2", bx + bw + 6, Y(0.5) - small * 0.55);
      c.fillStyle = GOLD; c.fillText(`${top}/${all}`, bx + bw + 6, Y(top / all) + small * 0.65);
      ui.read(done ? `Full period: ${all} members, and every point is in exactly ${top} of them`
        : `Fibre ${f + 1} of ${period.length}. Members so far: ${met.length} of ${all}`);
    },
  };
});
