/* Post 3. Electrical routing meets repulsion. A port with k candidates splits its current k ways, so an untested
   candidate in it has weight 1/k. A refuted candidate alone in its port has weight 1/w, where w is the repulsion
   ratio. The dots flow in proportion to the weights. Once k exceeds w the refuted candidate gets more. */
M0H.figure("port-weights", {
  shape: [1.8, 0.88],
  controls: {
    k: { type: "range", label: "Port size kₚ", min: 1, max: 32, value: 16 },
    w: { type: "range", label: "Repulsion ratio w", min: 2, max: 32, value: 11 },
  },
  make(ui) {
    "use strict";
    const { INK, CYAN, RED, GREEN, rgba, line, dot, ring, box, text } = M0H;
    let shown = [];

    return {
      moves: true, still: 3,
      change() {},
      frame(c, w, h, t, dt) {
        const k = ui.v.k, r = ui.v.w, wide = w > 620, gw = wide ? w * 0.62 : w, gh = wide ? h : h * 0.6, fs = M0H.clamp(w / 50, 13, 16);
        const src = [gw * 0.09, gh * 0.5], up = [gw * 0.36, gh * 0.36], low = [gw * 0.36, gh * 0.86], bad = [gw * 0.8, gh * 0.86], span = gh * 0.6, top = gh * 0.1;
        const out = Array.from({ length: k }, (_, i) => [gw * 0.8, k === 1 ? gh * 0.36 : top + (span * i) / (k - 1)]);
        const wire = (a, b, q, col) => { c.lineWidth = Math.max(0.6, 26 * q); c.strokeStyle = rgba(col, 0.3 + 0.25 * Math.min(1, q * 4)); line(c, a, b); };
        const flow = (path, q, col, seed) => {   // dots at one spacing in time, more of them on a heavier wire
          const every = 0.42 / q, len = 2.4;
          for (let s = ((t + seed * every) % every); s < len; s += every) {
            const f = (s / len) * (path.length - 1), i = Math.min(path.length - 2, Math.floor(f)), g = f - i, p = path[i], z = path[i + 1];
            c.fillStyle = col; dot(c, p[0] + (z[0] - p[0]) * g, p[1] + (z[1] - p[1]) * g, 2.6);
          }
        };
        c.lineCap = "butt";
        wire(src, up, 1, CYAN); wire(src, low, 1 / r, RED); out.forEach((p) => wire(up, p, 1 / k, CYAN)); wire(low, bad, 1 / r, RED);
        c.lineCap = "round";
        out.forEach((p, i) => flow([src, up, p], 1 / k, CYAN, (i * 0.618) % 1)); flow([src, low, bad], 1 / r, RED, 0.3);
        for (const [p, s] of [[src, "search"], [up, "port"], [low, "port"]]) { c.fillStyle = "#07060f"; dot(c, p[0], p[1], 10); c.lineWidth = 1.8; c.strokeStyle = INK; ring(c, p[0], p[1], 8); text(c, s, p[0], p[1] + (s === "search" ? 24 : p === up ? -22 : 24), fs * 0.9, rgba(INK, 0.75), { italic: true }); }
        out.forEach((p) => { c.fillStyle = CYAN; dot(c, p[0], p[1], Math.max(2.6, Math.min(6, span / k / 2.4))); });
        c.lineWidth = 3; c.strokeStyle = RED; line(c, [bad[0] - 6, bad[1] - 6], [bad[0] + 6, bad[1] + 6]); line(c, [bad[0] - 6, bad[1] + 6], [bad[0] + 6, bad[1] - 6]);
        text(c, `${k} untested`, gw * 0.84, gh * 0.37, fs * 0.9, INK, { align: "left" }); text(c, "refuted", gw * 0.84, bad[1], fs * 0.9, INK, { align: "left" });

        // what one candidate gets
        const most = Math.max(1 / k, 1 / r), bx = wide ? w * 0.75 : w * 0.2, bw = wide ? w * 0.075 : w * 0.17, y0 = wide ? h * 0.8 : h * 0.93, bh = wide ? h * 0.58 : h * 0.23;
        [[1 / k, CYAN, `1/${k}`, "each untested"], [1 / r, RED, `1/${r}`, "the refuted"]].forEach(([q, col, s, what], i) => {
          shown[i] = M0H.near(shown[i], q / most, dt || 1);
          const x = bx + i * bw * (wide ? 1.75 : 2.4), g = bh * shown[i];
          c.fillStyle = rgba(col, 0.85); box(c, x, y0 - g, bw, g, 4); c.fill();
          text(c, s, x + bw / 2, y0 - g - fs * 0.9, fs * 1.15, INK); text(c, what, x + bw / 2, y0 + fs, fs * 0.85, rgba(INK, 0.8));
        });
        ui.read(k > r ? `1/${k} < 1/${r}: the search prefers the candidate already refuted to any untested one` : k === r ? `1/${k} = 1/${r}: the largest port for which the refuted candidate is not preferred` : `1/${k} > 1/${r}: each untested candidate outweighs the refuted one`);
      },
    };
  },
});
