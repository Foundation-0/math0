/* Post 7. The eight symmetries of a square board, and a rule that respects them. Fold the board both ways: a pattern
   splits into parts that are even or odd left to right and up and down. The turn and the diagonal mirror sort those
   into blocks of 10, 6, 6, 10 and one of 16 that occurs twice. The 10 × 10 block sees only the symmetric part. */
{
  const CELLS = Array.from({ length: 64 }, (_, k) => k), row = (k) => k >> 3, col = (k) => k & 7, fold = (i) => Math.min(i, 7 - i);
  const PAIRS = [0, 1, 2, 3].flatMap((a) => [0, 1, 2, 3].filter((b) => b >= a).map((b) => [a, b])), LABEL = CELLS.map((k) => { const [a, b] = [fold(row(k)), fold(col(k))].sort(); return PAIRS.findIndex(([x, y]) => x === a && y === b); });
  /** The unit pattern on the four mirror images of cell (a, b): sign p up and down, sign q left to right. */
  const quad = (p, q, a, b) => CELLS.map((k) => (fold(row(k)) === a && fold(col(k)) === b ? 0.5 * (row(k) > 3 ? p : 1) * (col(k) > 3 ? q : 1) : 0));
  const both = (p, sign) => PAIRS.filter(([a, b]) => sign > 0 || a < b).map(([a, b]) => { const u = quad(p, p, a, b); if (a === b) return u; const v = quad(p, p, b, a); return u.map((x, i) => (x + sign * v[i]) * Math.SQRT1_2); });
  const SQUARE = CELLS.filter((k) => row(k) < 4 && col(k) < 4);
  /** An orthonormal basis for each block. The two copies of E are mirror images in the diagonal. */
  const BASIS = { A1: both(1, 1), A2: both(-1, -1), B1: both(1, -1), B2: both(-1, 1), E: SQUARE.map((k) => quad(-1, 1, row(k), col(k))), F: SQUARE.map((k) => quad(1, -1, col(k), row(k))) };
  const inner = (u, v) => u.reduce((s, x, i) => s + x * v[i], 0), times = (M, v) => M.map((r) => inner(r, v));
  const OPS = {
    near: CELLS.map((i) => CELLS.map((j) => +(Math.abs(row(i) - row(j)) + Math.abs(col(i) - col(j)) === 1))),
    blind: CELLS.map((i) => CELLS.map((j) => BASIS.A2.reduce((s, v) => s + v[i] * v[j], 0))),
  };
  /** The five blocks of a rule. Both copies of E give the same one, so it is kept once. */
  const blocks = (M) => Object.fromEntries(["A1", "A2", "B1", "B2", "E"].map((k) => { const image = BASIS[k].map((v) => times(M, v)); return [k, BASIS[k].map((u) => image.map((v) => inner(u, v)))]; }));
  /** The rule applied to a pattern, from its blocks alone. */
  const rebuild = (B, f, only) => { const out = Array(64).fill(0); for (const k of only || Object.keys(BASIS)) { const x = times(B[k === "F" ? "E" : k], BASIS[k].map((v) => inner(v, f))); BASIS[k].forEach((v, i) => v.forEach((y, c) => { out[c] += x[i] * y; })); } return out; };
  const LETTER = [10, 11, 12, 13, 18, 26, 27, 28, 34, 42, 50], BLOCKS = { near: blocks(OPS.near), blind: blocks(OPS.blind) };

  M0H.figure("d4-isotypic-blocks", {
    shape: [2, 0.9],
    controls: {
      rule: { type: "choice", label: "Rule", options: [["near", "Add the neighbours"], ["blind", "A blind spot"]], value: "near" },
      keep: { type: "choice", label: "Kept", options: [["ten", "Only the 10 × 10"], ["all", "All five blocks"]], value: "ten" },
      brush: { type: "choice", label: "Brush", options: [["cell", "Paint a cell"], ["orbit", "Paint an orbit"]], value: "cell" },
      wipe: { type: "button", label: "Clear" },
    },
    data: { LABEL, BASIS, OPS, BLOCKS, rebuild, times, LETTER },
    make(ui) {
      "use strict";
      const { INK, GOLD, CYAN, RED, GREEN, VIOLET, rgba, clamp, near, line, dot, text } = M0H, SIZES = [["A1", 10, GOLD], ["A2", 6, RED], ["B1", 6, CYAN], ["B2", 10, GREEN], ["E", 16, VIOLET], ["F", 16, VIOLET]];
      let f = CELLS.map((k) => +LETTER.includes(k)), over = -1, board = null, shown = [];
      const paint = (k) => { const v = f[k] ? 0 : 1; if (ui.v.brush === "cell") f[k] = v; else CELLS.forEach((i) => { if (LABEL[i] === LABEL[k]) f[i] = v; }); ui.settle(); };
      const find = (x, y) => { if (!board) return -1; const s = board[2] / 8, i = Math.floor((y - board[1]) / s), j = Math.floor((x - board[0]) / s); return i >= 0 && i < 8 && j >= 0 && j < 8 ? 8 * i + j : -1; };
      return {
        change() { ui.settle(); },
        press() { f = Array(64).fill(0); ui.settle(); },
        hover(x, y) { over = x === null ? -1 : find(x, y); return over >= 0; },
        tap(x, y) { const k = find(x, y); if (k >= 0) paint(k); },
        key(k) {
          const by = { ArrowRight: 1, ArrowLeft: -1, ArrowDown: 8, ArrowUp: -8 }[k];
          if (by) over = over < 0 ? 0 : (over + by + 64) % 64; else if ((k === "Enter" || k === " ") && over >= 0) paint(over); else return false;
          return true;
        },
        frame(c, w, h, t, dt) {
          const wide = w > 620, fs = clamp(w / 50, 13, 16), all = ui.v.keep === "all", M = OPS[ui.v.rule], B = BLOCKS[ui.v.rule], want = times(M, f), got = rebuild(B, f, all ? null : ["A1"]), size = (v) => Math.sqrt(inner(v, v)), top = Math.max(1e-9, ...want.map(Math.abs), ...got.map(Math.abs));
          const s1 = wide ? Math.min(w * 0.3, h * 0.66) : Math.min(w * 0.42, h * 0.36), x1 = wide ? w * 0.045 : w * 0.05, y1 = wide ? h * 0.18 : h * 0.07; board = [x1, y1, s1];
          const grid = (x, y, s, draw) => { const q = s / 8; CELLS.forEach((k) => { c.fillStyle = (row(k) + col(k)) % 2 ? "rgba(170,165,255,.1)" : "rgba(170,165,255,.05)"; c.fillRect(x + col(k) * q, y + row(k) * q, q - 1, q - 1); draw(k, x + col(k) * q, y + row(k) * q, q); }); };
          text(c, "paint a pattern", x1 + s1 / 2, y1 - fs * 0.9, fs * 0.95, INK);
          grid(x1, y1, s1, (k, x, y, q) => {
            if (over >= 0 && LABEL[k] === LABEL[over]) { c.fillStyle = "rgba(255,209,102,.24)"; c.fillRect(x, y, q - 1, q - 1); }
            if (f[k]) { c.fillStyle = INK; c.fillRect(x + 1.5, y + 1.5, q - 4, q - 4); }
            text(c, String(LABEL[k] + 1), x + q / 2, y + q / 2, Math.min(fs * 0.85, q * 0.52), f[k] ? "#07060f" : rgba(INK, 0.5));
            if (k === over) { c.lineWidth = 2; c.strokeStyle = GOLD; c.strokeRect(x, y, q - 1, q - 1); }
          });
          text(c, "numbers 1 to 10 name the orbits", x1 + s1 / 2, y1 + s1 + fs * 0.9, fs * (wide ? 0.88 : 0.8), rgba(INK, 0.75));

          // the 64 × 64 rule after the change of basis: its real entries, block by block
          const s2 = s1, x2 = wide ? w * 0.375 : w * 0.53, y2 = y1, u = s2 / 64; c.fillStyle = "rgba(245,241,232,.03)"; c.fillRect(x2, y2, s2, s2); c.lineWidth = 1; c.strokeStyle = "rgba(245,241,232,.25)"; c.strokeRect(x2, y2, s2, s2);
          text(c, "the rule, in blocks", x2 + s2 / 2, y2 - fs * 0.9, fs * 0.95, INK);
          let p = 0;
          SIZES.forEach(([k, n, hue], i) => {
            const on = (shown[i] = near(shown[i], all || k === "A1" ? 1 : 0, dt)), E = B[k === "F" ? "E" : k], x = x2 + p * u, y = y2 + p * u;
            c.fillStyle = rgba(hue, 0.05 + 0.13 * on); c.fillRect(x, y, n * u, n * u); if (on > 0.02) E.forEach((r, a) => r.forEach((v, b) => { if (Math.abs(v) > 1e-9) { c.fillStyle = rgba(hue, on * clamp(0.3 + 0.35 * Math.abs(v), 0, 1)); c.fillRect(x + b * u, y + a * u, Math.max(1, u - 0.4), Math.max(1, u - 0.4)); } }));
            c.lineWidth = 1.4; c.strokeStyle = rgba(hue, 0.35 + 0.65 * on); if (on < 0.5) c.setLineDash([3, 4]); c.strokeRect(x, y, n * u, n * u); c.setLineDash([]);
            const right = p < 32; text(c, k === "F" ? "16, again" : String(n), right ? x + n * u + 6 : x - 6, y + (n * u) / 2, fs * 0.88, on > 0.5 ? INK : rgba(INK, 0.55), { align: right ? "left" : "right" }); p += n;
          });
          text(c, all ? "528 numbers kept" : "100 numbers kept", x2 + s2 / 2, y2 + s2 + fs * 0.9, fs * (wide ? 0.95 : 0.8), INK);

          // what the rule does to the pattern, and what the kept blocks say it does
          const s3 = wide ? Math.min(w * 0.17, h * 0.355) : Math.min(w * 0.42, h * 0.36), x3 = wide ? w * 0.755 : x1, y3 = wide ? h * 0.1 : y1 + s1 + fs * 4.1, x4 = wide ? x3 : w * 0.53, y4 = wide ? h * 0.575 : y3;
          const out = (v) => (k, x, y, q) => { const a = v[k] / top; if (Math.abs(a) < 1e-9) return; c.fillStyle = rgba(a > 0 ? CYAN : RED, 0.12 + 0.88 * Math.abs(a)); c.fillRect(x + 0.5, y + 0.5, q - 2, q - 2); };
          text(c, "the rule applied", x3 + s3 / 2, y3 - fs * 0.85, fs * 0.92, INK); grid(x3, y3, s3, out(want)); text(c, "from the kept blocks", x4 + s3 / 2, y4 - fs * 0.85, fs * 0.92, INK); grid(x4, y4, s3, out(got));
          const miss = size(want.map((v, i) => v - got[i])), whole = size(want), blank = !f.some(Boolean), even = CELLS.every((k) => f[k] === f[LABEL.indexOf(LABEL[k])]);
          ui.read(blank ? "An empty board. Tap a cell to paint it" : all ? "528 numbers rebuild all 4,096 entries of the rule. The two results are the same" : whole < 1e-9 ? "The rule sends this pattern to zero, and so does the 10 × 10 block"
            : miss < 1e-9 ? `${even ? "Every orbit is all painted or all empty, so" : "Here"} the 10 × 10 block gives the right answer` : ui.v.rule === "blind" ? "This rule isn't zero, but its 10 × 10 block is. Nothing of the answer is left" : `The 10 × 10 block misses ${Math.round((100 * miss * miss) / (whole * whole))}% of the answer, measured in squares`);
        },
      };
    },
  });
}
