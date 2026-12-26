/* The eight-wire code and its worst-switching witnesses. */
(() => {
  "use strict";
  const H = window.M0H;
  const modes = {
    raw: { title: "Unrestricted wires", allow: () => true, from: "00101000", to: "01010000" },
    bits: { title: "No 11 in the word", allow: (word) => !word.includes("11"), from: "00101000", to: "01010000" },
    xor: { title: "No 11 in the spatial XOR", allow: (word) => !/010|101/.test(word), from: "00001111", to: "00011111" },
  };
  const words = Array.from({ length: 256 }, (_, i) => i.toString(2).padStart(8, "0"));
  function transition(from, to) {
    const changes = [...to].map((bit, i) => Number(bit) - Number(from[i]));
    const loads = changes.map((change, i) => change === 0 ? 0 :
      [changes[i - 1], changes[i + 1]].reduce((sum, neighbour) =>
        neighbour === undefined ? sum : sum + 1 - change * neighbour, 0));
    return { changes, loads };
  }
  const alphabet = Object.fromEntries(Object.entries(modes).map(([key, mode]) => [key, words.filter(mode.allow)]));
  for (const mode of Object.values(modes)) {
    Object.assign(mode, transition(mode.from, mode.to));
    mode.worst = Math.max(...mode.loads);
  }

  M0H.figure("wire-crosstalk", {
    shape: [2.05, 1.12],
    controls: {
      code: { type: "choice", label: "Wire code", options: [["raw", "Unrestricted"], ["bits", "No 11 in word"], ["xor", "Spatial XOR"]], value: "bits" },
      coupling: { type: "range", label: "Coupling λc", min: 0, max: 6, step: 0.25, value: 4 },
    },
    data: { alphabet, transition, modes },
    make(ui) {
      return {
        frame(c, w, h) {
          const { code, coupling } = ui.v;
          const mode = modes[code], count = alphabet[code].length;
          const fs = H.clamp(w / 27, 12, 18);
          const label = Math.max(62, w * 0.15), step = (w - label - 16) / 8;
          H.text(c, mode.title, w / 2, h * 0.12, 1.15 * fs);
          const rows = [["Before", [...mode.from]], ["After", [...mode.to]],
            ["Switch", mode.changes.map((v) => ["−", "·", "+"][v + 1])], ["Load / Cc", mode.loads]];
          rows.forEach(([text, values], row) => {
            const y = h * (0.28 + row * 0.14);
            H.text(c, text, label - 6, y, fs * 0.84, H.INK, { align: "right" });
            values.forEach((value, i) => {
              const peak = mode.loads[i] === mode.worst;
              const colour = peak ? (code === "xor" ? H.CYAN : H.RED) : H.INK;
              const x = label + (i + 0.5) * step, r = Math.min(step * 0.4, 20);
              c.fillStyle = H.rgba(colour, peak ? 0.16 : 0.055);
              H.box(c, x - r, y - fs * 0.85, 2 * r, fs * 1.7);
              c.fill();
              H.text(c, value, x, y, fs, colour);
            });
          });
          const clock = (1 + 4 * coupling) / (1 + mode.worst * coupling);
          H.text(c, count + " wire words", w * 0.26, h * 0.88, fs, H.GOLD);
          H.text(c, "RC clock ×" + clock.toFixed(4), w * 0.72, h * 0.88, fs, H.CYAN);
          ui.read(mode.from + " → " + mode.to + ". Peak coupling load " + mode.worst +
            " Cc. The model clock is " + clock.toFixed(4) + " times the unrestricted clock.");
        },
      };
    },
  });
})();
