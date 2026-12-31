/* Post 5. The best timetable when reads and writes have ports of their own. The start of read i is the steeper of two
   climbs: one port step for every P tiles, or one whole stay of a + b cycles for every B tiles. The climbs are equally
   steep at B = P(a + b), and from there on more buffers change nothing. */
{
  const start = (i, B, P, h) => { const U = Math.min(B, P * h); return h * Math.floor(i / U) + Math.floor((i % U) / P); };
  const finish = (N, B, P, a, b) => start(N - 1, B, P, a + b) + a + b;

  M0H.figure("buffer-knee", {
    shape: [1.8, 0.78],
    controls: {
      N: { type: "range", label: "Tiles", min: 1, max: 48, step: 1, value: 16 },
      B: { type: "range", label: "Buffers", min: 1, max: 16, step: 1, value: 4 },
      P: { type: "range", label: "Ports each way", min: 1, max: 3, step: 1, value: 1 },
      a: { type: "range", label: "Read time a", min: 1, max: 8, step: 1, value: 4 },
      b: { type: "range", label: "Write time b", min: 1, max: 4, step: 1, value: 1 },
    },
    data: { start, finish },
    make(ui) {
      "use strict";
      const { INK, GOLD, CYAN, VIOLET, RED, rgba, line, dot, text, clamp, plot, path } = M0H;
      const ticks = (top) => { const s = [1, 2, 5, 10, 20, 50, 100, 200].find((v) => top / v <= 5) || 500; return Array.from({ length: Math.floor(top / s) + 1 }, (_, i) => [i * s, String(i * s)]); };
      return {
        frame(c, w, h) {
          const { N, B, P, a, b } = ui.v, hold = a + b, knee = P * hold, T = finish(N, B, P, a, b), floor = Math.floor((N - 1) / P) + hold, big = w > 620, fs = clamp(w / 48, 12.5, 16);
          const one = { x: w * (big ? 0.07 : 0.12), y: h * (big ? 0.13 : 0.07), w: w * (big ? 0.4 : 0.82), h: h * (big ? 0.67 : 0.33) }, two = { x: w * (big ? 0.57 : 0.12), y: h * (big ? 0.13 : 0.57), w: w * (big ? 0.4 : 0.82), h: one.h };
          // cycles against buffers
          const worst = finish(N, 1, P, a, b), top = Math.max(worst, 4) * 1.04, [X, Y] = plot(c, { ...one, xs: [0.5, 16.5], ys: [0, top], xt: [1, 4, 8, 12, 16].map((v) => [v, String(v)]), yt: ticks(top), xl: "buffers", yl: "cycles for the whole copy", fs });
          c.setLineDash([5, 5]); c.lineWidth = 1.5; c.strokeStyle = rgba(CYAN, 0.8); line(c, [X(0.5), Y(floor)], [X(16.5), Y(floor)]); if (knee <= 16) { c.strokeStyle = rgba(VIOLET, 0.8); line(c, [X(knee), Y(0)], [X(knee), Y(top)]); } c.setLineDash([]);
          text(c, "ports alone", X(16.4), Y(floor) + fs * 0.85, fs * 0.85, CYAN, { align: "right" }); if (knee <= 16) text(c, `P(a+b) = ${knee}`, X(knee) + (knee > 11 ? -6 : 6), Y(top * 0.95), fs * 0.88, VIOLET, { align: knee > 11 ? "right" : "left" });
          for (let k = 1; k <= 16; k++) { const v = finish(N, k, P, a, b), on = k === B; c.lineWidth = on ? 3 : 1.4; c.strokeStyle = on ? GOLD : rgba(INK, 0.3); line(c, [X(k), Y(0)], [X(k), Y(v)]); c.fillStyle = on ? GOLD : INK; dot(c, X(k), Y(v), on ? 5.5 : 3); }
          text(c, String(T), X(B), Y(T) - fs * 1.05, fs, GOLD);
          // when each read starts, under the two climbs
          const high = Math.max(start(N - 1, B, P, hold), 2) * 1.12, [U, V] = plot(c, { ...two, xs: [0, Math.max(N, 4)], ys: [0, high], xt: ticks(Math.max(N, 4)), yt: ticks(high), xl: "tile, counted from 0", yl: "cycle in which its read starts", fs });
          const climb = (s, col, width) => { const far = Math.min(Math.max(N, 4), high / s); c.lineWidth = width; c.strokeStyle = col; line(c, [U(0), V(0)], [U(far), V(far * s)]); };
          const tight = B < knee; climb(1 / P, rgba(CYAN, tight ? 0.4 : 0.9), tight ? 1.3 : 2.2); climb(hold / B, rgba(VIOLET, tight ? 0.9 : 0.4), tight ? 2.2 : 1.3);
          const pts = []; for (let i = 0; i < N; i++) { const s = start(i, B, P, hold); pts.push([U(i), V(s)], [U(i + 1), V(s)]); } c.lineWidth = 1.4; c.strokeStyle = rgba(GOLD, 0.6); path(c, pts); c.stroke(); c.fillStyle = GOLD; for (let i = 0; i < N; i++) dot(c, U(i), V(start(i, B, P, hold)), N > 30 ? 2.2 : 3.2);
          text(c, `buffers: ${hold} cycles for ${B} tile${B > 1 ? "s" : ""}`, U(0) + 10, V(high * 0.95), fs * 0.86, VIOLET, { align: "left" }); text(c, `ports: 1 cycle for ${P} tile${P > 1 ? "s" : ""}`, U(0) + 10, V(high * 0.95) + fs * 1.2, fs * 0.86, CYAN, { align: "left" });
          ui.read(tight ? `${T} cycles. The buffers set the pace; with ${knee} of them it would take ${floor}` : `${T} cycles. The ports set the pace, and ${B > knee ? `${B - knee} of the ${B} buffers never matter` : "one buffer fewer would slow a long copy"}`);
          if (B > knee) { c.fillStyle = rgba(RED, 0.1); c.fillRect(X(knee + 0.5), Y(top), X(B + 0.5) - X(knee + 0.5), Y(0) - Y(top)); }
        },
      };
    },
  });
}
