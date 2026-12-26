// The small integer family for the two acts. Literal contacts set two gaps to zero.
{
  const observations = [
    ["moves", "Movements"],
    ["first", "Contact at +2"],
    ["both", "Both contacts"],
  ];
  function tables(stage) {
    const result = [];
    for (let z = 1; z <= 4; z++) {
      for (let u = 1; u <= z; u++) {
        for (let v = 1; v <= 1 + z - u; v++) {
          if (stage > 0 && u !== 1) continue;
          if (stage > 1 && u + v !== 1 + z) continue;
          result.push({ z, u, v, start: 8 + z });
        }
      }
    }
    return result;
  }
  const all = tables(0);

  M0H.figure("marionette-rank", {
    shape: [1.9, 1.05],
    controls: {
      know: { type: "choice", label: "Observations", options: observations, value: "moves" },
      start: { type: "range", label: "C3 start at rest", min: 9, max: 12, step: 1, value: 10, visible: ({ know }) => know === "both" },
    },
    data: { tables },
    make(ui) {
      const { INK, GOLD, CYAN, VIOLET, rgba, dot, line, text, clamp } = M0H;
      return {
        frame(c, w, h) {
          const stage = observations.findIndex(([id]) => id === ui.v.know);
          const remaining = tables(stage);
          const fs = clamp(w / 47, 13, 17);
          const x = (z) => w * (0.13 + 0.245 * (z - 1));
          const top = h * 0.28;
          const dy = h * 0.047;
          const rank = 3 + stage;

          text(c, `${remaining.length} tables · rank ${rank} · ${6 - rank} left free`, w / 2, h * 0.1, fs, INK);
          for (let z = 1; z <= 4; z++) {
            const column = all.filter((row) => row.z === z);
            text(c, `z = ${z}`, x(z), h * 0.2, fs, INK);
            column.forEach(({ u, v, start }, i) => {
              const survives = (stage === 0 || u === 1) && (stage < 2 || u + v === 1 + z);
              const chosen = stage === 2 && survives && start === ui.v.start;
              c.fillStyle = chosen ? GOLD : survives ? CYAN : rgba(INK, 0.15);
              dot(c, x(z), top + i * dy, chosen ? 6.5 : 4.5);
            });
          }
          c.strokeStyle = rgba(VIOLET, 0.65);
          c.lineWidth = 1;
          line(c, [w * 0.06, h * 0.76], [w * 0.94, h * 0.76]);
          text(c, "C3 start at rest", w / 2, h * 0.815, fs, VIOLET);
          for (let z = 1; z <= 4; z++) {
            text(c, String(8 + z), x(z), h * 0.92, fs * 1.1, stage === 2 && ui.v.start === 8 + z ? GOLD : INK);
          }
          ui.read(`${remaining.length} tables fit. Affine rank ${rank} in six unknowns.${stage === 2 ? ` At absolute C3 start ${ui.v.start}, only (4, 1, ${ui.v.start - 8}, 1, ${ui.v.start - 8}, 5) survives.` : " Each column holds tables with the same C3 start."}`);
        },
      };
    },
  });
}
