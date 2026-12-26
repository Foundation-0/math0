/* Finite small-divisor floors and the first Fourier mode on two sampling grids. */
(() => {
  "use strict";
  const H = window.M0H;
  const goldenStep = (Math.sqrt(5) - 1) / 2;
  function floors(alpha) {
    const rows = [];
    let value = Infinity, at = 0;
    for (let q = 1; q <= 113; q++) {
      const phase = q * alpha;
      const test = q * Math.abs(phase - Math.round(phase));
      if (test < value) { value = test; at = q; }
      rows.push({ value, at });
    }
    return rows;
  }
  const phi = floors(goldenStep), pi = floors(Math.PI);
  const quadrature = [];
  let sum = 0;
  for (let k = 0; k < 64; k++) {
    sum += Math.cos(H.TAU * ((k * goldenStep) % 1));
    quadrature.push(Math.abs(sum / (k + 1)));
  }

  M0H.figure("hurwitz-quadrature", {
    shape: [1.86, 1.02],
    controls: {
      view: { type: "choice", label: "Compare", options: [["floor", "Small divisors"], ["quadrature", "Periodic quadrature"]], value: "floor" },
      limit: { type: "range", label: "Denominator limit", min: 1, max: 113, step: 1, value: 113, visible: ({ view }) => view === "floor" },
      samples: { type: "range", label: "Samples", min: 2, max: 64, step: 1, value: 16, visible: ({ view }) => view === "quadrature" },
    },
    data: { phi, pi, quadrature },
    make(ui) {
      return {
        frame(c, w, h) {
          const floor = ui.v.view === "floor";
          const fs = H.clamp(w / 32, 12, 16), left = w > 620 ? 73 : 57;
          const legends = floor ? ["Golden step 1/φ", "Step π"] : ["Golden grid", "Uniform grid"];
          H.text(c, legends[0], w * 0.28, h * 0.09, fs, H.GOLD);
          H.text(c, legends[1], w * 0.73, h * 0.09, fs, H.CYAN);
          const ticks = floor ? [1, 28, 56, 84, 113] : [2, 16, 32, 48, 64];
          const [X, Y] = H.plot(c, {
            x: left, y: h * 0.22, w: w - left - 23, h: h * 0.58,
            xs: [ticks[0], ticks.at(-1)], ys: floor ? [-2.65, 0] : [0, 0.28],
            xt: ticks.map((v) => [v, String(v)]),
            yt: floor ? [[-2, "0.01"], [-1, "0.1"], [0, "1"]] : [[0, "0"], [0.1, "0.1"], [0.2, "0.2"]],
            xl: floor ? "Denominator limit" : "Number of samples",
            yl: floor ? "Small-divisor floor (log scale)" : "Absolute cosine integration error", fs,
          });
          const selected = floor ? ui.v.limit : ui.v.samples;
          const series = floor ? [phi.map((r) => Math.log10(r.value)), pi.map((r) => Math.log10(r.value))] :
            [quadrature.slice(1), quadrature.slice(1).map(() => 0)];
          c.strokeStyle = H.rgba(H.INK, 0.55);
          H.line(c, [X(selected), Y(floor ? -2.65 : 0)], [X(selected), Y(floor ? 0 : 0.28)]);
          for (const [i, values] of series.entries()) {
            const colour = i === 0 ? H.GOLD : H.CYAN;
            const start = ticks[0];
            const points = [[X(start), Y(values[0])]];
            for (let j = 1; j < values.length; j++) {
              if (floor) points.push([X(j + start), Y(values[j - 1])]);
              points.push([X(j + start), Y(values[j])]);
            }
            c.strokeStyle = colour; c.lineWidth = 2;
            H.path(c, points); c.stroke();
            c.fillStyle = colour;
            H.dot(c, X(selected), Y(values[selected - start]), 4);
          }
          if (floor) {
            const a = phi[selected - 1], b = pi[selected - 1];
            ui.read("Through q = " + selected + ", the golden floor is " + a.value.toFixed(6) +
              " (q = " + a.at + "), and the π floor is " + b.value.toFixed(6) + " (q = " + b.at +
              "). Ratio " + (a.value / b.value).toFixed(2) + ".");
          } else {
            ui.read("At N = " + selected + ", the golden grid has error " + quadrature[selected - 1].toFixed(6) +
              ". The uniform grid has error 0 by exact cancellation.");
          }
        },
      };
    },
  });
})();
