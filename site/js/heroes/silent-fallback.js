/* Post 4. One run of twenty turns, as an illustration, in which one turn is refused. Without the flag another
   model writes that turn and the run finishes. The upper row is who wrote each turn; the lower row is all the
   record shows. With --fail-on-fallback the run stops at the refusal and says why. */
{
  const TURNS = 20;
  /** What happened and what was recorded, for each turn. */
  const run = (turn, flag) => ({
    wrote: Array.from({ length: TURNS }, (_, i) => (i + 1 < turn ? "opus" : i + 1 === turn ? (flag ? "refused" : "other") : flag ? "none" : "opus")),
    last: flag ? turn : TURNS, authors: flag ? 1 : 2, exit: flag ? "non-zero exit" : "exit 0",
  });

  M0H.figure("silent-fallback", {
    shape: [2.05, 0.85],
    controls: {
      flag: { type: "toggle", label: "--fail-on-fallback", value: false },
      turn: { type: "range", label: "Refused turn", min: 2, max: TURNS, value: 14 },
    },
    data: { TURNS, run },
    make(ui) {
      "use strict";
      const { INK, GOLD, CYAN, VIOLET, RED, GREEN, rgba, box, line, text } = M0H, RATE = 5, HOLD = 3.5;
      const at = (t) => Math.min(TURNS, (t % (TURNS / RATE + HOLD)) * RATE);

      return {
        moves: true, still: TURNS / RATE + 0.5,
        step: (t) => (at(t) >= TURNS - 1e-6 ? 0 : (Math.floor(at(t) + 1e-6) + 1) / RATE),
        frame(c, w, h, t) {
          const { turn, flag } = ui.v, r = run(turn, flag), n = Math.min(r.last, Math.floor(at(t) + 1e-6)), wide = w > 620, over = n >= r.last;
          const fs = M0H.clamp(w / 50, 13, 16), cols = wide ? TURNS : 10, x0 = w * 0.05, u = (w * 0.9) / cols, d = Math.min(u - 5, wide ? 40 : 30), rows = TURNS / cols;
          const strip = (y, title, look) => {
            text(c, title, x0, y - fs * 0.95, fs, rgba(INK, 0.85), { align: "left", italic: true });
            for (let i = 0; i < TURNS; i++) {
              const x = x0 + (i % cols) * u + (u - d) / 2, z = y + Math.floor(i / cols) * (d + 6), s = i < n ? look(r.wrote[i]) : null;
              box(c, x, z, d, d, 5); c.fillStyle = s ? s[0] : "rgba(245,241,232,.04)"; c.fill();
              c.lineWidth = 1.2; c.strokeStyle = s ? s[1] : "rgba(245,241,232,.16)"; c.stroke();
              if (s && s[2]) text(c, s[2], x + d / 2, z + d / 2 + 1, d * 0.42, s[3] || INK);
              else text(c, String(i + 1), x + d / 2, z + d / 2 + 1, d * 0.34, rgba(INK, s ? 0.75 : 0.3));
            }
          };
          const y1 = h * (wide ? 0.17 : 0.11), y2 = h * (wide ? 0.5 : 0.45), look = { opus: [rgba(CYAN, 0.24), rgba(CYAN, 0.8)], other: [GOLD, GOLD, "B", "#07060f"], refused: [rgba(RED, 0.35), RED, "×"] };
          strip(y1, "who wrote each turn", (s) => look[s]);
          strip(y2, flag ? "what the log records" : "what the session output shows", (s) => (flag ? look[s] : ["rgba(245,241,232,.16)", "rgba(245,241,232,.5)"]));
          const y3 = h * (wide ? 0.85 : 0.84), good = over ? (flag ? [`stopped at turn ${turn}: non-zero exit`, "route, task hash, refusal category and models logged; nothing retried", RED] : ["finished: pass", `two authors, and nothing says turn ${turn} is the other one's`, GREEN]) : ["running", "", INK];
          text(c, good[0], w / 2, y3 - fs * 0.6, fs * 1.2, good[2] === INK ? rgba(INK, 0.7) : INK);
          const lines = wide || good[1].length < 48 ? [good[1]] : [good[1].slice(0, good[1].lastIndexOf(" ", 46)), good[1].slice(good[1].lastIndexOf(" ", 46) + 1)];
          lines.forEach((s, i) => text(c, s, w / 2, y3 + fs * (0.95 + i * 1.3), fs * 0.95, rgba(INK, 0.75)));
          ui.read(!over ? `Turn ${n} of ${TURNS}` : flag ? `The refusal at turn ${turn} ends the run, and the log says so` : `Turn ${turn} was written by another model, and the session still counts as finished`);
        },
      };
    },
  });
}
