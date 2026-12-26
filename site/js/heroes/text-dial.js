/* Post 5. The dial in text. A point of the spiral is pushed straight out from the centre until it lies on a square, then
   rounded to a row and a column. The page rounds first and adds the centre afterwards. The other order gives a different
   picture for 23 of the 108 rhythms: next to 38 the numbers a computer can hold lie four times as far apart as next to
   14, so a value just past a half falls back on the half, and halves go to the even side. */
{
  const DIR = [[0, -1], [1, -1], [1, 0], [1, 1], [0, 1], [-1, 1], [-1, 0], [-1, -1]], ROWS = 25, COLS = 49, STEPS = 64;
  const even = (v) => { const f = Math.floor(v), d = v - f; return d < 0.5 ? f : d > 0.5 ? f + 1 : f + (f % 2 ? 1 : 0); };
  /** The dial with no rhythm on it. */
  const BLANK = Array.from({ length: ROWS }, (_, r) => Array.from({ length: COLS }, (_, k) => {
    if (r % 24 === 0 && k % 48 === 0) return r ? (k ? "╯" : "╰") : k ? "╮" : "╭"; if (r % 24 === 0) return "─"; if (k % 48 === 0) return "│";
    for (let b = 0; b < 8; b++) for (let j = 2; j <= 11; j++) if (r === 12 + j * DIR[b][1] && k === 24 + 2 * j * DIR[b][0]) return j === 11 ? String(b) : "·";
    if (r === 12 && k === 24) return "✧"; if ((r === 10 || r === 14) && k > 20 && k < 28) return "─"; return (k === 20 || k === 28) && (r === 11 || r === 13) ? "│" : " ";
  }));
  /** Row and column of one point, before any rounding: 10 less the transfers so far is its distance from the centre. */
  const place = (b, n, j, i) => { const u = i / STEPS, th = ((b + u) * Math.PI) / 4, R = 10 - (n + j * u), x = R * Math.sin(th), y = -R * Math.cos(th), s = R / Math.max(Math.abs(x), Math.abs(y)); return { x, y, R, row: y * s, col: 2 * x * s }; };
  const cell = (v, mid, first) => (first ? mid + even(v) : even(mid + v));
  const arcs = (l) => { let n = 0; return l.map((j, b) => { const a = [b, n, j]; n += j; return a; }); };
  const draw = (l, first = true) => {
    const g = BLANK.map((r) => r.slice()); for (const [b, n, j] of arcs(l)) for (let i = 0; i <= STEPS; i++) { const p = place(b, n, j, i), r = cell(p.row, 12, first), k = cell(p.col, 24, first); if (g[r][k] === " " || g[r][k] === "─") g[r][k] = "░"; }
    let n = 0; [...l, 0].forEach((j, b) => { g[12 + DIR[b % 8][1] * (10 - n)][24 + 2 * DIR[b % 8][0] * (10 - n)] = "●"; n += j; }); return g;
  };
  /** The points that the two orders send to different cells, if the page shows it: some land where a character already stands. */
  const ties = (l) => { const g = draw(l), f = draw(l, false), at = (p, first) => [cell(p.row, 12, first), cell(p.col, 24, first)]; return arcs(l).flatMap(([b, n, j]) => Array.from({ length: STEPS + 1 }, (_, i) => ({ b, n, j, i, ...place(b, n, j, i) }))).filter((p) => { const u = at(p, true), v = at(p, false); return u.join() !== v.join() && [u, v].some(([r, k]) => g[r][k] !== f[r][k]); }); };
  const spacing = (v) => 2 ** (Math.floor(Math.log2(v)) - 52);

  M0H.figure("text-dial", {
    shape: [1.75, 0.66],
    controls: {
      rhythm: { type: "choice", label: "Rhythm", options: [["1421", "1421"], ["1133", "1133"], ["2132", "2132"], ["2222", "2222"], ["11111111", "11111111"]], value: "1133" },
      order: { type: "choice", label: "Order", options: [["first", "Round, then add 24"], ["last", "Add 24, then round"]], value: "last" },
      out: { type: "range", label: "Circle to square", min: 0, max: 100, step: 5, value: 100, show: (v) => `${v}%` },
    },
    data: { BLANK, draw, ties, spacing, even },
    make(ui) {
      "use strict";
      const { INK, GOLD, CYAN, VIOLET, RED, GREEN, rgba, line, dot, ring, text, clamp, path } = M0H;
      return {
        change() {},
        frame(c, w, h) {
          const { rhythm, order, out } = ui.v, l = [...rhythm].map(Number), first = order === "first", g = draw(l, first), right = draw(l), T = ties(l), big = w > 620, fs = clamp(w / 48, 12.5, 16);
          const gh = big ? h * 0.92 : Math.min(h * 0.59, w * 0.92), ch = gh / ROWS, cw = ch / 2, gx = big ? w * 0.03 : (w - COLS * cw) / 2, gy = h * (big ? 0.04 : 0.02), mid = [gx + 24.5 * cw, gy + 12.5 * ch];
          let wrong = 0;
          for (let r = 0; r < ROWS; r++) for (let k = 0; k < COLS; k++) { const s = g[r][k], x = gx + k * cw, y = gy + r * ch, bad = s !== right[r][k]; if (bad) { wrong++; c.fillStyle = rgba(RED, s === "░" ? 0.95 : 0.28); c.fillRect(x, y, cw, ch); c.lineWidth = 1.2; c.strokeStyle = RED; c.strokeRect(x, y, cw, ch); } else if (s === "░") { c.fillStyle = rgba(GOLD, 0.42); c.fillRect(x + 0.4, y + 0.4, cw - 0.8, ch - 0.8); } if (s === "●") { c.fillStyle = GOLD; dot(c, x + cw / 2, y + ch / 2, cw * 0.95); } else if (s !== " " && s !== "░") text(c, s, x + cw / 2, y + ch / 2, ch * (/\d/.test(s) ? 1 : 0.85), rgba(INK, /\d/.test(s) ? 0.95 : 0.4)); }
          // the curve itself, part of the way from its circle to the square
          const e = out / 100, pts = arcs(l).flatMap(([b, n, j]) => Array.from({ length: 33 }, (_, i) => { const p = place(b, n, j, i * 2), px = 2 * p.x * (1 - e) + p.col * e, py = p.y * (1 - e) + p.row * e; return [mid[0] + px * cw, mid[1] + py * ch]; })); c.lineWidth = 1.8; c.strokeStyle = rgba(CYAN, 0.85); path(c, pts); c.stroke();
          const px = big ? gx + COLS * cw + w * 0.05 : w * 0.05, pw = w * 0.96 - px, py = big ? h * 0.1 : gy + gh + fs * 1.6, p = T[0];
          if (p) {
            const v = p.col, a = spacing(v < 0 ? -v : v), W = 24 + v, half = Math.floor(v) + 0.5, over = Math.round((v - half) / a), good = cell(v, 24, true), poor = cell(v, 24, false), y1 = py + fs * (big ? 5 : 4.4), y2 = y1 + (big ? h * 0.27 : h * 0.11), X = (k) => px + pw / 2 + k * pw * 0.082;
            c.lineWidth = 1.6; c.strokeStyle = RED; const q = [mid[0] + p.col * cw, mid[1] + p.row * ch]; if (e === 1) ring(c, q[0], q[1], ch * 1.2);
            text(c, "one point, seen very close", px, py, fs * 0.95, rgba(INK, 0.8), { align: "left", italic: true }); text(c, `column before adding: ${v}`, px, py + fs * 1.5, fs * 0.92, INK, { align: "left" });
            [[y1, 1, `numbers near ${half}`, over], [y2, 4, `numbers near ${24 + half}`, 0]].forEach(([y, step, s, at], n) => { c.lineWidth = 1; c.strokeStyle = rgba(INK, 0.45); line(c, [px, y], [px + pw, y]); for (let k = -5; k <= 5; k++) if (k % step === 0) line(c, [X(k), y - 5], [X(k), y + 5]); c.lineWidth = 1.6; c.strokeStyle = VIOLET; line(c, [X(0), y - 11], [X(0), y + 11]); c.fillStyle = n ? RED : GREEN; dot(c, X(at), y, 5); text(c, s, px, y - fs * 1.35, fs * 0.88, rgba(INK, 0.75), { align: "left" }); });
            c.setLineDash([3, 4]); c.lineWidth = 1.2; c.strokeStyle = rgba(INK, 0.6); line(c, [X(over), y1 + 7], [X(0), y2 - 7]); c.setLineDash([]); text(c, "the half", X(0) + (over > 0 ? -8 : 8), y1 + fs, fs * 0.85, VIOLET, { align: over > 0 ? "right" : "left" });
            const y3 = y2 + fs * (big ? 2.4 : 1.7); text(c, `round first: ${v > half ? "above" : "below"} the half, column ${good}`, px, y3, fs * 0.92, GREEN, { align: "left" }); text(c, `add first: ${W} exactly, column ${poor}`, px, y3 + fs * 1.45, fs * 0.92, RED, { align: "left" });
          } else { text(c, "no point of this rhythm", px, py, fs, INK, { align: "left" }); text(c, "comes that close to a half", px, py + fs * 1.4, fs, INK, { align: "left" }); }
          ui.read(wrong ? `${rhythm}: ${wrong} character${wrong > 1 ? "s" : ""} of 1,225 ${wrong > 1 ? "are" : "is"} wrong when 24 is added before rounding` : first ? `${rhythm}: all 1,225 characters as on the page` : `${rhythm}: the order makes no difference here`);
        },
      };
    },
  });
}
