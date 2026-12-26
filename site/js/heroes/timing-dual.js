// One octave of pitch between stages, and one golden split per new point.
{
  const PHI = (1 + Math.sqrt(5)) / 2;
  const STEP = PHI ** -2;
  const HARMONICS = [11, 9, 12, 8];

  function rail(tile) {
    const fetch = 40 * HARMONICS[tile];
    return { fetch: [fetch, 2 * fetch], write: [fetch / 2, fetch] };
  }

  function wheel(n) {
    const angles = Array.from({ length: n + 1 }, (_, i) => ({ turn: (i * STEP) % 1, newest: i === n }));
    angles.sort((a, b) => a.turn - b.turn);
    const split = angles.findIndex((mark) => mark.newest);
    const previous = (split + angles.length - 1) % angles.length;
    return angles.map(({ turn, newest }, i) => {
      const next = angles[(i + 1) % angles.length].turn;
      return { turn, end: next <= turn ? next + 1 : next, newest, split: i === split || i === previous };
    });
  }

  M0H.figure("timing-dual", {
    shape: [1.64, 0.81],
    controls: {
      tile: { type: "range", label: "Copy tile", min: 0, max: 3, step: 1, value: 0 },
      n: { type: "range", label: "Points before the split", min: 13, max: 20, step: 1, value: 13 },
    },
    data: { rail, wheel, STEP },
    make(ui) {
      const { TAU, INK, GOLD, CYAN, VIOLET, rgba, line, dot, text, clamp } = M0H;
      return {
        frame(c, w, h) {
          const { tile, n } = ui.v;
          const wide = w > 620;
          const fs = clamp(w / 48, 13, 17);
          const left = w * (wide ? 0.08 : 0.15);
          const span = w * (wide ? 0.42 : 0.74);
          const Y = (beat) => h * (wide ? 0.22 + 0.13 * beat : 0.13 + 0.06 * beat);
          const X = (hz) => left + span * Math.log2(hz / 160) / 3;
          const [carrier] = rail(tile).fetch;

          text(c, "Near-channel octave rail", left + span / 2, h * 0.065, fs * 1.08, INK);
          for (let beat = 0; beat <= 4; beat++) {
            c.strokeStyle = rgba(INK, 0.16);
            c.lineWidth = 1;
            line(c, [left, Y(beat)], [left + span, Y(beat)]);
            text(c, String(beat), left - 12, Y(beat), fs, INK, { align: "right" });
            const pairs = [];
            if (beat < 4) pairs.push([beat, rail(beat).fetch]);
            if (beat > 0) pairs.push([beat - 1, rail(beat - 1).write]);
            pairs.forEach(([index, partials]) => {
              c.fillStyle = rgba(index === tile ? GOLD : CYAN, index === tile ? 1 : 0.47);
              partials.forEach((hz) => dot(c, X(hz), Y(beat), index === tile ? 4.5 : 3));
            });
          }
          c.strokeStyle = GOLD;
          c.lineWidth = 2.3;
          line(c, [X(carrier), Y(tile)], [X(carrier), Y(tile + 1)]);
          const axisY = h * (wide ? 0.82 : 0.41);
          [160, 320, 640, 1280].forEach((hz) => text(c, String(hz), X(hz), axisY, fs * 0.9, INK));
          text(c, "Frequency (Hz, log scale)", left + span / 2, axisY + fs * 1.4, fs, INK);

          const cx = w * (wide ? 0.765 : 0.5);
          const cy = h * (wide ? 0.515 : 0.75);
          const r = Math.min(w * (wide ? 0.15 : 0.33), h * (wide ? 0.30 : 0.19));
          text(c, "One more point on the wheel", cx, h * (wide ? 0.065 : 0.52), fs * 1.08, INK);
          const angle = (turn) => TAU * (turn - 0.25);
          const arcs = wheel(n);
          arcs.forEach(({ turn, end, split }) => {
            c.beginPath();
            c.lineWidth = split ? 6 : 2;
            c.strokeStyle = split ? GOLD : rgba(VIOLET, 0.56);
            c.arc(cx, cy, r, angle(turn), angle(end));
            c.stroke();
          });
          arcs.forEach(({ turn, newest }) => {
            c.fillStyle = newest ? CYAN : rgba(INK, 0.65);
            dot(c, cx + r * Math.cos(angle(turn)), cy + r * Math.sin(angle(turn)), newest ? 5.5 : 2.6);
          });
          text(c, `${n} → ${n + 1}`, cx, cy - fs * 0.45, fs * 1.25, INK);
          text(c, "one gap splits", cx, cy + fs, fs, GOLD);

          ui.read(`Tile ${tile}: ${carrier} Hz is present in fetch at beat ${tile} and write at beat ${tile + 1}. On the wheel, point ${n + 1} splits one gap of length φ⁻⁵ into φ⁻⁶ and φ⁻⁷.`);
        },
      };
    },
  });
}
