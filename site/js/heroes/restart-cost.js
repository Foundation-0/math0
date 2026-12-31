/* Post 3. The theory behind the two restarts, for G(K, 8) and a search that flips one bit at a time. Discarding the
   whole site: every block of one scout has to start with at least five of its eight bits right, which has chance
   B = 93/256 a block, so the mean is at least (B^-K - 1)/2. Keeping solved blocks: the blocks are paid for one
   after another, so the mean is K(E - 1) + 1, where E is the exact mean for a single block. A site there is given
   up after sixteen evaluations without improvement. E is worked out below from that rule, not typed in. */
{
  const S = 8, LIMIT = 2 * S, B = 93 / 256, defect = (n) => (n === S ? 0 : n >= 6 ? S + 1 - n : 2 + n);
  const choose = (n, k) => { let r = 1; for (let i = 0; i < k; i++) r = (r * (n - i)) / (i + 1); return r; };
  /** Mean evaluations to solve one block: a scout costs one, a flip costs one, a random bit is tried each time. */
  function single() {
    // cost from (matching bits n, evaluations since the last improvement k) is a + b·E, because giving up costs one fresh start
    const T = Array.from({ length: S + 1 }, () => []), by = [...Array(S).keys()].sort((x, y) => defect(x) - defect(y));
    for (const n of by) for (let k = LIMIT - 1; k >= 0; k--) {
      let a = 1, b = 0;
      for (const [p, to] of [[(S - n) / S, n + 1], [n / S, n - 1]]) {
        if (!p) continue;
        const next = defect(to) < defect(n) ? (to === S ? [0, 0] : T[to][0]) : k + 1 === LIMIT ? [0, 1] : T[n][k + 1];
        a += p * next[0]; b += p * next[1];
      }
      T[n][k] = [a, b];
    }
    let a = 1, b = 0;
    for (let n = 0; n < S; n++) { const p = choose(S, n) / 2 ** S; a += p * T[n][0][0]; b += p * T[n][0][1]; }
    return a / (1 - b);
  }
  const E = single(), kept = (K) => K * (E - 1) + 1, thrown = (K) => (B ** -K - 1) / 2;

  M0H.figure("restart-cost", {
    shape: [1.85, 0.95],
    controls: { K: { type: "range", label: "Blocks K", min: 1, max: 32, value: 32 } },
    data: { E, B, kept, thrown },
    make(ui) {
      "use strict";
      const { INK, GOLD, RED, rgba, line, dot, ring, text, num } = M0H, LAST = 32;
      let over = null, area = null;
      const sup = (n) => String(n).replace(/\d/g, (d) => "⁰¹²³⁴⁵⁶⁷⁸⁹"[d]);
      const say = (v) => { if (v < 1e6) return num(v < 10 ? +v.toFixed(1) : Math.floor(v)); const e = Math.floor(Math.log10(v)); return `${(v / 10 ** e).toFixed(1)} × 10${sup(e)}`; };

      return {
        change() {},
        hover(x) { over = x === null || !area ? null : M0H.clamp(Math.round(1 + ((x - area[0]) / area[1]) * (LAST - 1)), 1, LAST); return over !== null; },
        tap() { if (over) ui.set("K", over); },
        frame(c, w, h) {
          const K = over || ui.v.K, wide = w > 620, fs = M0H.clamp(w / 50, 12.5, 16), x0 = w * (wide ? 0.1 : 0.15), x1 = w * (wide ? 0.78 : 0.93), y0 = h * 0.86, y1 = h * 0.07, X = (k) => x0 + ((x1 - x0) * (k - 1)) / (LAST - 1), Y = (v) => y0 - ((y0 - y1) * Math.log10(Math.max(1, v))) / 14;
          area = [x0, x1 - x0];
          for (let e = 0; e <= 14; e += 2) { c.lineWidth = 1; c.strokeStyle = "rgba(245,241,232,.09)"; line(c, [x0, Y(10 ** e)], [x1, Y(10 ** e)]); text(c, e ? `10${sup(e)}` : "1", x0 - 8, Y(10 ** e), fs * 0.85, rgba(INK, 0.6), { align: "right" }); }
          for (const k of [1, 8, 16, 24, 32]) text(c, k === 1 ? "K = 1" : String(k), X(k), y0 + fs * 1.2, fs * 0.85, rgba(INK, 0.6));
          text(c, "evaluations, each line a hundred times the one below", x0 + 4, y1 - fs * 0.6, fs * 0.85, rgba(INK, 0.65), { align: "left", italic: true });
          for (const [f, col] of [[thrown, RED], [kept, GOLD]]) { c.lineWidth = 2.2; c.strokeStyle = col; c.beginPath(); for (let k = 1; k <= LAST; k += 0.25) c.lineTo(X(k), Y(f(k))); c.stroke(); }
          c.setLineDash([4, 5]); c.lineWidth = 1.2; c.strokeStyle = rgba(INK, 0.6); line(c, [X(K), y0], [X(K), Math.min(Y(thrown(K)), Y(kept(K)))]); c.setLineDash([]);
          for (const [f, col] of [[thrown, RED], [kept, GOLD]]) { c.fillStyle = col; dot(c, X(K), Y(f(K)), 5); c.lineWidth = 1.8; c.strokeStyle = INK; ring(c, X(K), Y(f(K)), 8); }
          if (wide) { text(c, "discard every block", x1 + 14, Y(thrown(32)), fs * 0.95, INK, { align: "left" }); text(c, "(a lower bound)", x1 + 14, Y(thrown(32)) + fs * 1.3, fs * 0.85, rgba(INK, 0.65), { align: "left" }); text(c, "keep solved blocks", x1 + 14, Y(kept(32)), fs * 0.95, INK, { align: "left" }); text(c, "(the exact mean)", x1 + 14, Y(kept(32)) + fs * 1.3, fs * 0.85, rgba(INK, 0.65), { align: "left" }); }
          else { text(c, "discard every block (at least)", X(17), Y(thrown(23)), fs, "#ffb3c2", { align: "right" }); text(c, "keep solved blocks (mean)", X(31), Y(kept(32)) + fs * 1.6, fs, GOLD, { align: "right" }); }
          ui.read(`K = ${K}: ${say(kept(K))} evaluations on average if solved blocks are kept, at least ${say(thrown(K))} if every block is discarded`);
        },
      };
    },
  });
}
