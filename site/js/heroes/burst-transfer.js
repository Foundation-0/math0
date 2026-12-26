// g'(A), computed as an integer matrix over a common denominator.
{
  const identity = (size) => Array.from({ length: size }, (_, i) =>
    Array.from({ length: size }, (_, j) => Number(i === j)));

  function transfer(B) {
    const d = B - 1;
    const shift = identity(B).map((row, i) => row.map((_, j) =>
      i === B - 1 ? (j === 0 ? 1 : 2) : (j === i + 1 ? d : 0)));
    const matrix = identity(B);
    let power = identity(B);
    for (let k = 1; k < B; k++) {
      power = power.map((row) => row.map((_, j) =>
        row.reduce((sum, value, i) => sum + value * shift[i][j], 0)));
      matrix.forEach((row, i) => row.forEach((value, j) => {
        row[j] = d * value + (k + 1) * power[i][j];
      }));
    }
    return { matrix, denominator: d ** (B - 1) };
  }

  function spectralRadius(matrix) {
    let vector = matrix.map(() => 1);
    let radius = 0;
    for (let k = 0; k < 80; k++) {
      const next = matrix.map((row) => row.reduce((sum, value, i) => sum + value * vector[i], 0));
      radius = Math.max(...next);
      vector = next.map((value) => value / radius);
    }
    return radius;
  }

  const LOGS = [
    ["dots", "Dots"],
    ["times", "Nonzero times"],
    ["sizes", "Magnitudes"],
    ["both", "Dots + magnitudes"],
  ];
  const MAGNITUDE_RATE = Math.log2((3 + Math.sqrt(5)) / 2);

  M0H.figure("burst-transfer", {
    shape: [1.7, 0.85],
    controls: {
      B: { type: "range", label: "Arrival limit, B", min: 2, max: 6, step: 1, value: 2 },
      log: { type: "choice", label: "Retained log", options: LOGS, value: "dots" },
    },
    data: { transfer, spectralRadius, MAGNITUDE_RATE },
    make(ui) {
      const { INK, GOLD, CYAN, VIOLET, rgba, text, dot, clamp } = M0H;
      return {
        frame(c, w, h) {
          const { B, log } = ui.v;
          const { matrix, denominator } = transfer(B);
          const peak = Math.max(...matrix.flat());
          const lambda = spectralRadius(matrix) / denominator;
          const rate = Math.log2(lambda);
          const rates = [rate, rate, MAGNITUDE_RATE, 0];
          const wide = w > 620;
          const fs = clamp(w / 47, 13, 17);
          const center = w * (wide ? 0.25 : 0.5);
          const cell = Math.min(w * (wide ? 0.36 : 0.76), h * (wide ? 0.65 : 0.41), B * 63) / B;
          const x = center - cell * B / 2;
          const y = h * (wide ? 0.16 : 0.14);
          text(c, denominator === 1 ? "M = g′(A)" : `${denominator} × M, where M = g′(A)`, center, y - fs * 1.45, fs, INK);
          matrix.forEach((row, i) => row.forEach((v, j) => {
            c.fillStyle = rgba(CYAN, 0.07 + 0.5 * Math.sqrt(v / peak));
            c.fillRect(x + j * cell, y + i * cell, cell - 2, cell - 2);
            text(c, String(v), x + (j + 0.5) * cell, y + (i + 0.5) * cell, Math.min(fs, 1.55 * cell / String(v).length), INK);
          }));
          text(c, `ρ(M) ≈ ${lambda.toFixed(4)}`, center, y + B * cell + fs, fs, CYAN);

          const left = w * (wide ? 0.54 : 0.09);
          const start = h * (wide ? 0.17 : 0.67);
          const stride = h * (wide ? 0.17 : 0.087);
          const color = [GOLD, GOLD, VIOLET, CYAN];
          LOGS.forEach(([id, label], i) => {
            const row = start + i * stride;
            const current = id === log;
            const bar = w * (wide ? 0.37 : 0.82);
            text(c, label, left, row, fs, current ? color[i] : INK, { align: "left" });
            text(c, rates[i].toFixed(4), left + bar, row, fs, current ? color[i] : INK, { align: "right" });
            c.fillStyle = rgba(color[i], current ? 0.9 : 0.32);
            const baseline = row + fs * 0.72;
            c.fillRect(left, baseline, bar * rates[i] / rate, 3);
            if (!rates[i]) dot(c, left, baseline + 1, 2.5);
          });
          const selected = LOGS.findIndex(([id]) => id === log);
          const result = ["log₂ ρ(M)", "log₂ ρ(M)", "2 log₂ φ", "0"][selected];
          ui.read(`B = ${B}. ${LOGS[selected][1]} leave ${result} bits per burst${selected === 3 ? "" : ` (about ${rates[selected].toFixed(4)})`}. The matrix has spectral radius about ${lambda.toFixed(4)}.`);
        },
      };
    },
  });
}
