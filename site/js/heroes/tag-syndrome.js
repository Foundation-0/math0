// A Lear syndrome lists the dual checks that changed. The vow counts another channel.
{
  function checks(site) {
    const x = Math.floor(site / 16);
    const y = Math.floor(site / 4) % 4;
    const z = site % 4;
    return [4 * y + z, 16 + 4 * x + z, 32 + 4 * x + y];
  }

  function syndrome(tag, flip) {
    const planned = checks(tag);
    const extra = checks(flip);
    return [...planned, ...extra].filter((check) => planned.includes(check) !== extra.includes(check));
  }

  function vowRates() {
    const q = 7;
    const length = 11;
    const M = 28 ** 6;
    const lines = q ** (length - 1);
    const t = Math.floor(M / lines);
    const r = M % lines;
    let extra = 0;
    for (let place = 1; place < q ** length; place *= q) {
      const tail = M % (q * place);
      const a = Math.floor(tail / place);
      const b = tail % place;
      extra += b * (a + 1) * (q - 1 - a) + (place - b) * a * (q - a);
    }
    const total = q * M;
    const silent = lines * t * (t - 1) + 2 * r * t;
    return [[1, q], [length * M + extra, length * total], [total - silent, total]];
  }

  M0H.figure("tag-syndrome", {
    shape: [1.76, 1.0],
    controls: {
      view: { type: "choice", label: "Code", options: [["lear", "Lear cube"], ["vow", "Vow remapping"]], value: "lear" },
      tag: { type: "range", label: "Tag position", min: 1, max: 64, step: 1, value: 1, visible: ({ view }) => view === "lear" },
      flip: { type: "range", label: "Extra flip", min: 1, max: 64, step: 1, value: 2, visible: ({ view }) => view === "lear" },
    },
    data: { checks, syndrome, vowRates },
    make(ui) {
      const { INK, GOLD, CYAN, RED, VIOLET, rgba, text, clamp, frac } = M0H;
      return {
        frame(c, w, h) {
          const fs = clamp(w / 47, 13, 17);
          if (ui.v.view === "vow") {
            const labels = ["Line check only", "Six-character cutoff", "Balanced digit sums"];
            const rates = vowRates();
            text(c, "Additional flips detected", w / 2, h * 0.11, fs * 1.1, INK);
            rates.forEach(([p, q], i) => {
              const y = h * (0.27 + 0.23 * i);
              const color = [VIOLET, CYAN, GOLD][i];
              const left = w * 0.09;
              const bar = w * 0.82;
              text(c, labels[i], left, y, fs, INK, { align: "left" });
              text(c, frac(p, q), left + bar, y, fs, color, { align: "right" });
              c.fillStyle = rgba(INK, 0.11);
              c.fillRect(left, y + fs, bar, 8);
              c.fillStyle = color;
              c.fillRect(left, y + fs, bar * p / q, 8);
            });
            ui.read(`The vow, averaged over the same six-character payloads. ${rates.map(([p, q], i) => `${labels[i]} ${frac(p, q)}`).join(". ")}.`);
            return;
          }

          const { tag, flip } = ui.v;
          const sent = checks(tag - 1);
          const observed = syndrome(tag - 1, flip - 1);
          const wide = w > 620;
          const step = Math.min(w * (wide ? 0.045 : 0.094), h * (wide ? 0.10 : 0.05));
          const size = 4 * step;
          const labels = ["Along x", "Along y", "Along z"];
          text(c, "The 48 line checks of the Lear cube", w / 2, h * 0.085, fs, INK);
          for (let axis = 0; axis < 3; axis++) {
            const x = (wide ? w * (0.19 + 0.31 * axis) : w * 0.6) - size / 2;
            const y = h * (wide ? 0.33 : 0.17 + 0.23 * axis);
            const labelX = wide ? x + size / 2 : w * 0.2;
            const labelY = wide ? y - fs * 1.15 : y + size / 2;
            text(c, labels[axis], labelX, labelY, fs, INK);
            for (let i = 0; i < 16; i++) {
              const index = axis * 16 + i;
              const cx = x + step * (i % 4);
              const cy = y + step * Math.floor(i / 4);
              c.fillStyle = observed.includes(index) ? rgba(RED, 0.72) : rgba(INK, 0.09);
              c.fillRect(cx, cy, step - 3, step - 3);
              if (sent.includes(index)) {
                c.strokeStyle = GOLD;
                c.lineWidth = 1.5;
                c.strokeRect(cx + 1, cy + 1, step - 5, step - 5);
              }
            }
          }
          text(c, "Gold outline · expected odd check", w / 2, h * 0.88, fs, GOLD);
          text(c, "Red fill · observed odd check", w / 2, h * 0.94, fs, RED);
          ui.read(`Tag at ${tag}, extra flip at ${flip}: ${observed.length} odd checks after the extra flip. A valid one-flip tag always gives three. ${tag === flip ? "The flips cancel." : "Shared checks cancel in pairs."} Error detected.`);
        },
      };
    },
  });
}
