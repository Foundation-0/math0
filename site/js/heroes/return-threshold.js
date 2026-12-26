// The certified cubic cutoff and the two exact digit histories that merge.
{
  const SCALE = 10n ** 20n;
  const LOW = 96159173517946807642n;
  const HIGH = LOW + 1n;
  const WORDS = ["11010101", "01101000"];
  const CASES = {
    "26/27": { boundary: 9, period: 117 },
    "27/28": { boundary: 10, period: 48 },
  };

  M0H.figure("return-threshold", {
    shape: [1.85, 1.05],
    controls: {
      fraction: { type: "choice", label: "Starting time", options: [["26/27", "26/27"], ["27/28", "27/28"]], value: "26/27" },
      year: { type: "range", label: "Year", min: 0, max: 10, step: 1, value: 8 },
    },
    data: { SCALE, LOW, HIGH, WORDS, CASES },
    make(ui) {
      const { INK, GOLD, CYAN, VIOLET, rgba, line, dot, text, clamp } = M0H;
      return {
        frame(c, w, h) {
          const { fraction, year } = ui.v;
          const { boundary, period } = CASES[fraction];
          const fs = clamp(w / 48, 13, 17);
          const x = (i) => w * (0.075 + 0.85 * i / boundary);
          const first = h * 0.44;
          const second = h * 0.66;
          const center = (first + second) / 2;
          const at = (i, row) => [x(i), i < 8 ? row : center];

          text(c, "The certified interval for γ₃", w / 2, h * 0.075, fs, INK);
          text(c, `0.${LOW} < γ₃ <`, w / 2, h * 0.15, fs, CYAN);
          text(c, `0.${HIGH} < 26/27`, w / 2, h * 0.225, fs, CYAN);
          text(c, "x", x(0), first - fs * 1.35, fs, GOLD);
          text(c, "x + Δ", x(0), second + fs * 1.2, fs, VIOLET);
          WORDS.forEach((word, j) => {
            const row = j ? second : first;
            const color = j ? VIOLET : GOLD;
            for (let i = 1; i <= 8; i++) {
              const p = at(i - 1, row);
              const q = at(i, row);
              c.globalAlpha = i <= year ? 1 : 0.26;
              c.strokeStyle = color;
              c.lineWidth = 2;
              line(c, p, q);
              text(c, word[i - 1], (p[0] + q[0]) / 2, (p[1] + q[1]) / 2 + (j ? 1 : -1) * fs * 0.85, fs, color);
              if (word[i - 1] === "0" && i < 8) {
                c.fillStyle = color;
                dot(c, ...q, 3.5);
              }
            }
          });
          c.globalAlpha = 1;
          c.strokeStyle = rgba(CYAN, year >= 8 ? 1 : 0.26);
          c.lineWidth = 2.5;
          line(c, [x(8), center], [x(boundary), center]);
          c.fillStyle = rgba(CYAN, year >= 8 ? 1 : 0.26);
          dot(c, x(8), center, 4.5);
          c.fillStyle = rgba(CYAN, year >= boundary ? 1 : 0.26);
          dot(c, x(boundary), center, 5.5);
          text(c, "year 8", x(8), center - fs * 3.4, fs * 0.88, INK);
          text(c, `year ${boundary}`, x(boundary), center + fs * 2.4, fs * 0.88, INK, { align: "right" });
          c.fillStyle = INK;
          if (year < 8) for (const row of [first, second]) dot(c, ...at(year, row), 4.5);
          else dot(c, x(Math.min(year, boundary)), center, 3.2);

          let state = "The letter cycle is underway";
          if (year < 8) state = "Two distinct states";
          else if (year < boundary) state = "Same state, different letter boundaries";
          else if (year === boundary) state = "First shared letter ending";
          text(c, state, w / 2, h * 0.91, fs, INK);
          ui.read(`${fraction}, year ${year}. ${state}. The digit histories merge at year 8. The fourth letter ends at year ${boundary}, and the cycle lasts ${period} years.`);
        },
      };
    },
  });
}
