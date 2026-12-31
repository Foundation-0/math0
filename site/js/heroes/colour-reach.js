/* Post 1. How far three colours can see. A rule on three points joins three walks of at most c steps, so it
   covers at most 3c edges of the cycle C_{2k-1} that has to be excluded. Below ceil((2k-1)/3) a gap is left. */
M0H.figure("colour-reach", {
  shape: [2, 1.05],
  controls: {
    k: { type: "range", label: "Case k", min: 3, max: 8, value: 5 },
    c: { type: "range", label: "Largest colour c", min: 1, max: 5, value: 2 },
  },
  data: {
    /** The three walks along C_{2k-1} with colours up to c: as even as possible once they reach round. */
    arcs(k, c) {
      const n = 2 * k - 1, top = Math.min(c, k - 1);
      return 3 * top < n ? [top, top, top] : [0, 1, 2].map((i) => Math.floor((n + i) / 3)).reverse();
    },
  },
  make(ui) {
    "use strict";
    const { TAU, INK, GOLD, CYAN, VIOLET, RED, GREEN, rgba, ease, line, dot, text } = M0H, HUES = [CYAN, GOLD, VIOLET];
    let grown = 1;

    return {
      change() { grown = M0H.reduced ? 1 : 0; ui.settle(1.1); },
      frame(c, w, h, t, dt) {
        const { k } = ui.v, top = Math.min(ui.v.c, k - 1), n = 2 * k - 1, arcs = M0H.figures["colour-reach"].data.arcs(k, ui.v.c), reach = arcs.reduce((a, b) => a + b, 0), shut = reach === n, least = Math.ceil(n / 3);
        grown = Math.min(1, grown + dt / 0.9);
        const R = Math.min(w * 0.34, h * 0.36), cx = w / 2, cy = h * 0.5, fs = M0H.clamp(R / 8, 13, 19);
        const on = (i, r = R) => { const a = (i / n) * TAU - TAU / 4; return [cx + Math.cos(a) * r, cy + Math.sin(a) * r]; };
        for (let i = 0; i < n; i++) { c.lineWidth = 1.4; c.strokeStyle = "rgba(245,241,232,.3)"; line(c, on(i), on(i + 1)); }
        const ends = [0, arcs[0], arcs[0] + arcs[1], reach];
        let left = ease(grown) * reach;
        arcs.forEach((len, j) => {
          for (let s = 0; s < len; s++, left--) {
            if (left <= 0) return;
            const a = on(ends[j] + s), b = on(ends[j] + s + 1), f = Math.min(1, left), e = [a[0] + (b[0] - a[0]) * f, a[1] + (b[1] - a[1]) * f];
            c.lineWidth = 12; c.strokeStyle = rgba(HUES[j], 0.13); line(c, a, e);
            c.lineWidth = 4; c.strokeStyle = HUES[j]; line(c, a, e);
          }
          const [x, y] = on(ends[j] + len / 2, R * 1 + fs * 1.5);
          text(c, String(len), x, y, fs * 1.1, HUES[j]);
        });
        if (!shut) {
          c.setLineDash([6, 7]); c.lineWidth = 3; c.strokeStyle = rgba(RED, 0.95);
          for (let i = reach; i < n; i++) line(c, on(i), on(i + 1));
          c.setLineDash([]);
          const [x, y] = on((reach + n) / 2, R + fs * 1.6);
          text(c, `gap ${n - reach}`, x, y, fs, RED);
        }
        for (let i = 0; i < n; i++) { const [x, y] = on(i), mark = ends.slice(0, shut ? 3 : 4).includes(i); c.fillStyle = "#07060f"; dot(c, x, y, mark ? 10 : 5.5); c.fillStyle = mark ? INK : "rgba(245,241,232,.6)"; dot(c, x, y, mark ? 7.5 : 3.6); }
        text(c, `C${String(n).replace(/\d/g, (d) => "₀₁₂₃₄₅₆₇₈₉"[d])}`, cx, cy - fs * 1.5, fs * 1.5, INK, { italic: true });
        text(c, `3 × ${top} = ${3 * top}`, cx, cy + fs * 0.3, fs * 1.1, shut ? GREEN : RED);
        text(c, shut ? `reaches ${n}` : `falls short of ${n}`, cx, cy + fs * 1.8, fs * 0.95, rgba(INK, 0.75));
        const said = ui.v.c > k - 1 ? `Colours stop at k − 1 = ${k - 1}. ` : "";
        ui.read(`${said}${shut ? `The walks ${arcs.join(", ")} close round all ${n} edges, so the rule sees the cycle` : `Three walks of ${top} cover ${reach} of ${n} edges, so the rule cannot see the cycle`}. Least colour needed: ${least}`);
      },
    };
  },
});
