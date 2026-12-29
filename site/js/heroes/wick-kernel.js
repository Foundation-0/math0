/* The fixed-argument kernels, before minimising the queue objective. */
(() => {
  "use strict";
  const H = window.M0H;
  const steklov = (u) => u === 0 ? 1 : (u / Math.sin(u)) ** 2;
  const queue = (u) => u === 0 ? 1 : (u / Math.sinh(u)) ** 2;
  const curves = [
    { name: "Steklov", value: steklov, colour: H.GOLD },
    { name: "Flat", value: () => 1, colour: H.VIOLET },
    { name: "Queue", value: queue, colour: H.CYAN },
  ];

  M0H.figure("wick-kernel", {
    shape: [1.94, 1.06],
    controls: {
      u: { type: "range", label: "Argument u", min: 0, max: 1.5, step: 0.01, value: 0.2, show: (v) => v.toFixed(2) },
    },
    data: { steklov, queue },
    make(ui) {
      return {
        frame(c, w, h) {
          const fs = H.clamp(w / 31, 12, 16);
          const left = w > 620 ? 64 : 50;
          const [X, Y] = H.plot(c, {
            x: left, y: h * 0.22, w: w - left - 21, h: h * 0.59, xs: [0, 1.5], ys: [0.4, 2.4],
            xt: [0, 0.5, 1, 1.5].map((v) => [v, String(v)]),
            yt: [0.5, 1, 1.5, 2].map((v) => [v, String(v)]), xl: "u", yl: "Kernel value", fs,
          });
          for (const [i, curve] of curves.entries()) {
            H.text(c, curve.name, w * (0.22 + i * 0.28), h * 0.09, fs, curve.colour);
            c.strokeStyle = curve.colour; c.lineWidth = 2;
            const points = Array.from({ length: 91 }, (_, j) => [X(j / 60), Y(curve.value(j / 60))]);
            H.path(c, points); c.stroke();
          }
          const u = ui.v.u, x = X(u);
          c.strokeStyle = H.rgba(H.INK, 0.55);
          H.line(c, [x, Y(0.4)], [x, Y(2.4)]);
          for (const curve of curves) {
            c.fillStyle = curve.colour;
            H.dot(c, x, Y(curve.value(u)), 4);
          }
          ui.read("At u = " + u.toFixed(2) + ", Steklov gives " + steklov(u).toFixed(8) +
            " and the queue kernel gives " + queue(u).toFixed(8) + ". The flat value is 1.");
        },
      };
    },
  });
})();
