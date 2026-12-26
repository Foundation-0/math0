/* Model bounds for a single stalled tile. The measured cycle counts use a separate row. */
(() => {
  "use strict";
  const H = window.M0H;
  const depths = [
    { depth: 6, base: 4382.25, first: 61.75, last: 70.75, measured: 4506, colour: H.GOLD },
    { depth: 8, base: 4400.25, first: 189.75, last: 198.75, measured: 4490, colour: H.CYAN },
  ];
  const bound = (d, stall) => [d.base + Math.max(0, stall - d.last), d.base + Math.max(0, stall - d.first)];

  M0H.figure("rolling-slack", {
    shape: [1.9, 1.03],
    controls: {
      stall: { type: "range", label: "Added stall", min: 0, max: 256, step: 0.25, value: 128, show: (v) => v + " cycles" },
    },
    data: { depths, bound },
    make(ui) {
      return {
        frame(c, w, h) {
          const fs = H.clamp(w / 31, 12, 16);
          const left = w > 620 ? 69 : 51;
          const [X, Y] = H.plot(c, {
            x: left, y: h * 0.15, w: w - left - 20, h: h * 0.56, xs: [0, 256], ys: [4360, 4580],
            xt: [[0, "0"], [64, "64"], [128, "128"], [192, "192"], [256, "256"]],
            yt: [4380, 4440, 4500, 4560].map((v) => [v, H.num(v)]),
            xl: "Added stall (cycles)", yl: "Model finish (cycles)", fs,
          });
          for (const d of depths) {
            const upper = [0, d.first, 256].map((v) => [X(v), Y(bound(d, v)[1])]);
            const lower = [256, d.last, 0].map((v) => [X(v), Y(bound(d, v)[0])]);
            c.fillStyle = H.rgba(d.colour, 0.23);
            H.path(c, [...upper, ...lower]); c.closePath(); c.fill();
            c.strokeStyle = d.colour; c.lineWidth = 1.5;
            H.path(c, upper); c.stroke();
            H.path(c, lower); c.stroke();
          }
          const x = X(ui.v.stall);
          c.strokeStyle = H.rgba(H.INK, 0.55);
          H.line(c, [x, Y(4360)], [x, Y(4580)]);
          for (const d of depths) {
            const [lo, hi] = bound(d, ui.v.stall);
            c.strokeStyle = c.fillStyle = d.colour;
            c.lineWidth = 2;
            H.line(c, [x, Y(lo)], [x, Y(hi)]);
            H.dot(c, x, Y(lo), 3.5);
            if (hi !== lo) H.dot(c, x, Y(hi), 3.5);
          }
          H.text(c, "Measured on the RTX 3080", w * 0.5, h * 0.87, fs);
          for (const [i, d] of depths.entries()) {
            H.text(c, "C = " + d.depth + "  ·  " + H.num(d.measured) + " cycles", w * (0.27 + i * 0.46), h * 0.94, fs, d.colour);
          }
          const times = depths.map((d) => {
            const [lo, hi] = bound(d, ui.v.stall);
            return "C = " + d.depth + ": " + lo.toFixed(2) + (lo === hi ? "" : " to " + hi.toFixed(2));
          });
          ui.read("Model finish at h = " + ui.v.stall + ". " + times.join(" cycles. ") + " cycles.");
        },
      };
    },
  });
})();
