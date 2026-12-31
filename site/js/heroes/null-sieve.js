/* Post 5. Nine readings of the archive, each against what chance would give. Left, the chance of doing as well by
   luck, on a scale where each line is ten times the one before; a hollow mark is a match judged by itself, before
   counting the others we could have noticed instead. Right, the null distribution of the reading chosen and what was
   seen. The binomial ones are worked out here. The others come from refits, shuffles and pairings that
   studies/eim1-pisano-clocks-and-waiting-duality recomputes, and scripts/test_heroes.js does so again. */
{
  /** The number of successes when trial i succeeds with chance ps[i]: [count, chance]. */
  const trials = (ps) => { let d = [1]; for (const p of ps) d = Array.from({ length: d.length + 1 }, (_, i) => (d[i] || 0) * (1 - p) + (i ? d[i - 1] * p : 0)); return d.map((v, i) => [i, v]); };
  // numbers from 4 to 200 are drawn with weight 1/x, so that no size is favoured
  const WEIGHT = Array.from({ length: 201 }, (_, x) => (x < 4 ? 0 : Math.floor(1e6 / x))), TOTAL = WEIGHT.reduce((a, b) => a + b, 0), NUMBERS = 167;
  const among = (list) => list.reduce((s, x) => s + WEIGHT[x], 0) / TOTAL, draws = (list) => trials(Array(NUMBERS).fill(among(list)));
  const LISTS = { fibonacci: [5, 8, 13, 21, 34, 55, 89, 144], lucas: [4, 7, 11, 18, 29, 47, 76, 123, 199], four: [44] };
  const QUOTED = [2, 2, 70, 45, 28, 64, 32, 41, 64, 45, 64, 29, 27, 43, 70, 45, 45, 30].map((v) => v / 129), LOCAL = [16 / 145, 23 / 290, 41 / 290, 5 / 58, 2 / 29, 7 / 145];
  const CLAIMS = [
    { id: "posts", tab: "Posts", name: "Dated posts fall on the dots", keep: true, p: 1 / 99, says: "≤ 1/99", seen: 22, bars: [[3, 2], [4, 8], [5, 24], [6, 35], [7, 13], [8, 9], [9, 5], [10, 2]], what: "posts on a dot, for 98 moved clocks", read: "22 of 39 posts land on a dot at the true times. Moved clocks, fitted again with the same freedom, never pass 10" },
    { id: "held", tab: "Left out", name: "Posts left out of that fit", keep: true, p: 0.0007, says: "0.0007", seen: 4, bars: trials(LOCAL), what: "of the six posts that were left out", read: "Of six posts kept out of the fit, four land where it says they should. Chance manages that about 7 times in 10,000" },
    { id: "quotes", tab: "Quotes", name: "Quoted lines sit on their dots", keep: true, p: 7.99e-12, says: "8 × 10⁻¹²", seen: 18, bars: trials(QUOTED), what: "of the 18 quoted lines", read: "All 18 lines quoted in the poem stand beside a character that has a dot in their own column" },
    { id: "replies", tab: "Replies", name: "Voices answer one another", keep: true, p: 1 / 2001, says: "0.0005", seen: 2289, wide: 25, bars: [[1825, 1], [1850, 10], [1875, 39], [1900, 83], [1925, 160], [1950, 276], [1975, 344], [2000, 316], [2025, 278], [2050, 214], [2075, 153], [2100, 75], [2125, 33], [2150, 13], [2175, 3], [2200, 1], [2225, 1]], what: "pairs of dots within 32 s, in 2,000 jitters", read: "2,289 close pairs against about 2,009 when each voice is moved by up to four minutes: they reply quickly, and that is all it shows" },
    { id: "fibonacci", tab: "Fibonacci", name: "The text is full of Fibonacci", keep: false, p: 0.56, says: "0.56", seen: 21, bars: draws(LISTS.fibonacci).slice(0, 46), what: "Fibonacci numbers among 167", read: "21 of the 167 numbers in the text are Fibonacci numbers, where chance gives 21.3 on average" },
    { id: "lucas", tab: "Lucas", name: "… or of Lucas numbers", keep: false, p: 0.107, says: "0.11", seen: 32, bars: draws(LISTS.lucas).slice(0, 51), what: "Lucas numbers among 167", read: "32 Lucas numbers, against 25.7 on average: one text in nine or so does as well by chance" },
    { id: "four", tab: "“44”", name: "The number 44 is a signature", keep: false, p: 0.22, alone: 0.0027, says: "0.22", seen: 5, bars: draws(LISTS.four).slice(0, 9), what: "times 44 appears among 167", read: "44 appears five times. By itself that has chance 0.0027, but some number stands out as much in 22 texts of 100" },
    { id: "kisses", tab: "Pairs", name: "Paired names predict the kisses", keep: false, p: 0.24, says: "0.24", seen: 3, bars: [[1, 741720], [2, 803760], [3, 372300], [4, 94455], [5, 13800], [6, 975], [7, 15]], what: "of eight pairs, over all 2,027,025 pairings", read: "Three of the eight pairs in a poem of names also kissed in the wedding game. A random pairing does as well about once in four, and this is the best of our four tests" },
    { id: "pair", tab: "In step", name: "One pair writes in secret step", keep: false, p: 0.47, alone: 1 / 502, says: "0.47", seen: 1, low: true, bars: [[1, 947], [2, 373], [3, 237], [4, 280], [5, 40], [6, 67], [7, 27], [8, 21], [9, 1], [10, 2], [11, 4], [12, 1]], what: "rank of the best of 136 pairs, in 2,000 jitters", read: "The closest pair is the best of its 502 possible alignments. With 136 pairs to choose from, 47 jitters in 100 have one as good" },
  ];

  M0H.figure("null-sieve", {
    shape: [1.55, 0.68],
    controls: { claim: { type: "choice", label: "Reading", options: CLAIMS.map((q) => [q.id, q.tab]), value: "posts" } },
    data: { CLAIMS, LISTS, WEIGHT, TOTAL, NUMBERS, QUOTED, LOCAL, trials },
    make(ui) {
      "use strict";
      const { INK, GOLD, CYAN, RED, rgba, line, dot, ring, text, clamp, near, ease } = M0H, LOW = -4;
      let rows = [], over = -1, grow = 1;
      const at = () => CLAIMS.findIndex((q) => q.id === ui.v.claim), row = (x, y) => (x === null ? -1 : rows.findIndex((r) => x >= r[0] && x <= r[2] && y >= r[1] && y < r[3]));
      const show = (i) => { ui.set("claim", CLAIMS[i].id); grow = M0H.reduced ? 1 : 0; ui.settle(0.6); };
      const cross = (c, x, y, r) => { line(c, [x - r, y - r], [x + r, y + r]); line(c, [x - r, y + r], [x + r, y - r]); };

      return {
        change() { grow = M0H.reduced ? 1 : 0; ui.settle(0.6); },
        hover(x, y) { over = row(x, y); return over >= 0; },
        tap(x, y) { const i = row(x, y); if (i >= 0) show(i); },
        key(name) { const by = { ArrowUp: -1, ArrowDown: 1, ArrowLeft: -1, ArrowRight: 1 }[name]; if (!by) return false; show(clamp(at() + by, 0, CLAIMS.length - 1)); return true; },
        frame(c, w, h, t, dt) {
          const wide = w > 620, fs = clamp(w / 54, 12, 15.5), i = at(), q = CLAIMS[i], pw = wide ? w * 0.56 : w, ph = wide ? h : h * 0.56, col = q.keep ? CYAN : RED;
          grow = near(grow, 1, dt, 6);

          // the readings, on a scale of chances
          const top = fs * 3.2, rh = (ph - top - fs * 1.6) / CLAIMS.length, x0 = pw * (wide ? 0.5 : 0.53), x1 = pw * 0.85, X = (p) => x0 + (x1 - x0) * clamp((Math.log10(p) - LOW) / -LOW, 0, 1);
          text(c, "chance of doing as well by luck", (x0 + x1) / 2, fs * 1.1, fs * 0.9, rgba(INK, 0.75), { italic: true });
          for (let e = LOW; e <= 0; e++) { c.lineWidth = 1; c.strokeStyle = "rgba(245,241,232,.13)"; line(c, [X(10 ** e), top - 4], [X(10 ** e), ph - fs * 1.6]); text(c, String(10 ** e), X(10 ** e), fs * 2.4, fs * 0.8, rgba(INK, 0.6)); }
          rows = CLAIMS.map((r, k) => {
            const y = top + (k + 0.5) * rh, on = k === i;
            if (on || k === over) { c.fillStyle = rgba(INK, on ? 0.12 : 0.06); M0H.box(c, 4, y - rh * 0.46, pw - 8, rh * 0.92, 6); c.fill(); }
            text(c, r.name, x0 - (wide ? 18 : 12), y, Math.min(fs, wide ? 99 : w / 29), rgba(INK, on ? 1 : 0.8), { align: "right" });
            const x = X(r.p);
            if (r.alone) { c.lineWidth = 1.4; c.strokeStyle = rgba(RED, 0.7); ring(c, X(r.alone), y, 4.6); c.setLineDash([3, 4]); line(c, [X(r.alone) + 7, y], [x - 8, y]); c.setLineDash([]); }
            if (r.keep) { c.fillStyle = CYAN; if (Math.log10(r.p) < LOW) beyond(c, x0 + 4, y); else dot(c, x, y, 5.4); } else { c.lineWidth = 2.4; c.strokeStyle = RED; cross(c, x, y, 4.4); }
            text(c, r.says, x1 + (wide ? 12 : 8), y, fs * 0.88, rgba(INK, on ? 1 : 0.75), { align: "left" });
            return [4, y - rh / 2, pw - 4, y + rh / 2];
          });
          // the key
          const ky = ph - fs * 0.55, kx = wide ? pw * 0.12 : w * 0.05;
          c.fillStyle = CYAN; dot(c, kx, ky, 4.6); text(c, "holds", kx + 10, ky, fs * 0.88, rgba(INK, 0.8), { align: "left" }); c.lineWidth = 2.2; c.strokeStyle = RED; cross(c, kx + fs * 5, ky, 4); text(c, "rejected", kx + fs * 5 + 10, ky, fs * 0.88, rgba(INK, 0.8), { align: "left" }); c.lineWidth = 1.4; ring(c, kx + fs * 11, ky, 4.2); text(c, "judged by itself", kx + fs * 11 + 10, ky, fs * 0.88, rgba(INK, 0.8), { align: "left" });

          // the null of the one chosen, and what was seen
          const ox = wide ? pw + w * 0.02 : w * 0.06, qw = (wide ? w * 0.97 : w * 0.94) - ox, y0 = h - fs * (wide ? 4.4 : 3.3), y1 = (wide ? 0 : ph) + fs * (wide ? 4.2 : 3), unit = q.wide || 1, xs = q.bars.map(([x]) => x), lo = Math.min(...xs, q.seen) - unit * 0.8, hi = Math.max(...xs, q.seen) + unit * 1.8, Q = (x) => ox + ((x - lo) / (hi - lo)) * qw, most = Math.max(...q.bars.map(([, v]) => v)), bw = Math.max(1.5, (qw * unit) / (hi - lo) - 2);
          c.lineWidth = 1; c.strokeStyle = rgba(INK, 0.45); line(c, [ox, y0], [ox + qw, y0]);
          q.bars.forEach(([x, v]) => { const tail = q.low ? x <= q.seen : x >= q.seen, bh = Math.max(v / most > 1e-4 ? 1.2 : 0, ((y0 - y1) * v * ease(grow)) / most); c.fillStyle = tail ? col : rgba(INK, 0.42); c.fillRect(Q(x + (q.wide ? unit / 2 : 0)) - bw / 2, y0 - bh, bw, bh); });
          const sx = Q(q.seen); c.lineWidth = 2; c.strokeStyle = GOLD; c.setLineDash([5, 4]); line(c, [sx, y0], [sx, y1 - fs * 0.6]); c.setLineDash([]);
          const s = `seen: ${M0H.num(q.seen)}`; c.font = `${fs * 1.05}px KaTeX_Main, "Times New Roman", serif`; const half = c.measureText(s).width / 2; text(c, s, clamp(sx, ox + half, ox + qw - half), y1 - fs * 1.5, fs * 1.05, GOLD);
          const marks = q.wide ? [1850, 2000, 2150, 2289] : [...new Set([Math.min(...xs), q.seen, ...xs.filter((x) => x % (hi - lo > 60 ? 20 : hi - lo > 14 ? 5 : hi - lo > 9 ? 2 : 1) === 0)])]; let end = -1e9;
          marks.sort((a, b) => a - b).forEach((x) => { const px = Q(x); if (px - end < fs * (q.wide ? 3 : 1.5) || (x !== q.seen && Math.abs(px - sx) < fs * (q.wide ? 3 : 1.5))) return; end = px; text(c, M0H.num(x), px, y0 + fs * 0.95, fs * 0.85, x === q.seen ? GOLD : rgba(INK, 0.65)); });
          text(c, q.what, ox + qw / 2, y0 + fs * 2.4, Math.min(fs * 0.92, qw / 21), rgba(INK, 0.75), { italic: true });
          ui.read(q.read);
        },
      };
      /** A chance too small for the scale: an arrow off its left end. */
      function beyond(c, x, y) { c.lineWidth = 2.4; c.strokeStyle = CYAN; line(c, [x - 4, y], [x + 12, y]); line(c, [x - 4, y], [x + 1, y - 5]); line(c, [x - 4, y], [x + 1, y + 5]); }
    },
  });
}
