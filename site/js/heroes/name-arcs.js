/* Post 5. Names that survive. A name is a stretch of a year. The coin may be cut down to any piece of its stretch, and
   moved by any whole number of years (or half years, or by any amount). The names stay apart exactly when their
   stretches do not meet once the year is wound round a circle as long as the smallest move. */
{
  const WIDTHS = { "1/3": 1 / 3, "1/4": 1 / 4, "1/5": 1 / 5, "1/8": 1 / 8 }, TURNS = { year: 1, half: 2, any: 0 };
  /** How many names of width 1/k fit when moves are the multiples of 1/h years; h = 0 stands for every move. */
  const room = (k, h) => (h ? Math.max(1, Math.floor(k / h)) : 1);

  M0H.figure("name-arcs", {
    shape: [1.75, 0.9],
    controls: {
      wide: { type: "choice", label: "Width of a name", options: Object.keys(WIDTHS).map((k) => [k, `${k} year`]), value: "1/4" },
      move: { type: "choice", label: "Moves allowed", options: [["year", "Whole years"], ["half", "Half years"], ["any", "Any amount"]], value: "year" },
      by: { type: "range", label: "Moved by", min: 0, max: 5, step: 1, value: 2, show: (v) => `${v}×` },
      cut: { type: "range", label: "Left of the coin", min: 10, max: 100, step: 5, value: 35, show: (v) => `${v}%` },
    },
    data: { room },
    make(ui) {
      "use strict";
      const { TAU, INK, GOLD, CYAN, VIOLET, GREEN, RED, rgba, line, dot, text, clamp } = M0H, HUES = [GOLD, CYAN, VIOLET, GREEN, "#f4a27a", "#8fb8ff", "#ff9ecb", "#d9d27a"], NAMES = "ABCDEFGH";
      return {
        frame(c, w, h) {
          const k = +ui.v.wide.slice(2), W = 1 / k, H = TURNS[ui.v.move], n = room(k, H), shift = ui.v.by * (H ? 1 / H : 0.17), fs = clamp(w / 48, 12.5, 16), big = w > 620, who = n > 1 ? 1 : 0, last = 3.2;
          const cutW = (W * ui.v.cut) / 100, a = who * W + (W - cutW) * 0.6, b = a + cutW, from = a + shift, turn = H ? 1 / H : 1, R = Math.min(big ? w * 0.17 : w * 0.26, h * (big ? 0.34 : 0.2)), cx = big ? w * 0.8 : w / 2, cy = big ? h * 0.52 : h * 0.76;
          const L = w * 0.05, S = big ? w * 0.52 : w * 0.9, X = (v) => L + (v / last) * S, y1 = h * (big ? 0.27 : 0.13), y2 = h * (big ? 0.64 : 0.35), t = Math.max(18, h * 0.06);
          text(c, "the coins as they were given", L, y1 - t, fs, rgba(INK, 0.8), { align: "left", italic: true }); text(c, "the coin that came back", L, y2 - t, fs, rgba(INK, 0.8), { align: "left", italic: true });
          for (const y of [y1, y2]) { c.lineWidth = 1; c.strokeStyle = rgba(INK, 0.35); line(c, [X(0), y + t], [X(last), y + t]); for (let i = 0; i <= 3; i++) { line(c, [X(i), y + t], [X(i), y + t + 6]); text(c, `year ${i}`, X(i), y + t + fs * 1.2, fs * 0.8, rgba(INK, 0.6), { align: i ? "center" : "left" }); } }
          for (let i = 0; i < n; i++) { c.fillStyle = rgba(HUES[i], 0.75); c.fillRect(X(i * W) + 1, y1, X(W) - X(0) - 2, t); if (X(W) - X(0) > fs) text(c, NAMES[i], X((i + 0.5) * W), y1 + t / 2 + 1, fs, "#07060f"); }
          c.setLineDash([3, 4]); c.lineWidth = 1.4; c.strokeStyle = rgba(HUES[who], 0.8); for (let i = 0; i * turn + shift - turn * 9 < last && i < 30; i++) { const s = who * W + (H ? i * turn : shift); if (s + W < last) c.strokeRect(X(s), y2, X(W) - X(0), t); if (!H) break; } c.setLineDash([]);
          const show = from % 3; c.fillStyle = INK; c.fillRect(X(show), y2 + t * 0.18, Math.max(3, X(cutW) - X(0)), t * 0.64);
          // the year wound round the smallest move
          text(c, H ? (H === 1 ? "the year, wound up" : "half a year, wound up") : "no circle is left", cx, cy - R - fs * 1.7, fs, rgba(INK, 0.8), { italic: true });
          const arc = (s, e, r, col, lw) => { c.lineCap = "butt"; c.lineWidth = lw; c.strokeStyle = col; c.beginPath(); c.arc(cx, cy, r, (s / turn) * TAU - TAU / 4, (e / turn) * TAU - TAU / 4); c.stroke(); c.lineCap = "round"; };
          arc(0, turn, R, rgba(INK, 0.12), 18);
          if (H) { for (let i = 0; i < n; i++) { arc(i * W + 0.004, (i + 1) * W - 0.004, R, rgba(HUES[i], 0.8), 18); const q = (((i + 0.5) * W) / turn) * TAU - TAU / 4; text(c, NAMES[i], cx + Math.cos(q) * (R + 21), cy + Math.sin(q) * (R + 21), fs, HUES[i]); } const s = from % turn; arc(s, s + cutW, R * 0.74, INK, 8); } else { arc(0, turn, R, rgba(RED, 0.4), 18); text(c, "a move can", cx, cy - fs * 0.7, fs * 0.92, INK); text(c, "lay any two together", cx, cy + fs * 0.7, fs * 0.92, INK); }
          c.fillStyle = INK; dot(c, X(show) + Math.max(3, X(cutW) - X(0)) / 2, y2 - 7, 2.6);
          const names = `${n} name${n === 1 ? "" : "s"} fit${n === 1 ? "s" : ""}`;
          ui.read(H ? `Width 1/${k}, moves of ${H === 1 ? "whole" : "half"} years: ${names}. The piece that came back still lies inside ${NAMES[who]}` : `If every move is allowed, one name is all that fits, whatever its width`);
        },
      };
    },
  });
}
