/* Post 5. A wait followed by a wait. One job turns the hour x into max(a, x + b). Two in a row, or two side by side with
   the later one counting, give a map of the same form. Where it is flat, the hour that went in is lost. */
{
  const join = (a1, b1, a2, b2, how) => (how === "row" ? [Math.max(a2, a1 + b2), b1 + b2] : [Math.max(a1, a2), Math.max(b1, b2)]);
  const slow = (x, a1, b1, a2, b2, how) => { const y = Math.max(a1, x + b1); return how === "row" ? Math.max(a2, y + b2) : Math.max(y, Math.max(a2, x + b2)); };

  M0H.figure("relay-map", {
    shape: [1.8, 0.95],
    controls: {
      how: { type: "choice", label: "Two waits", options: [["row", "One after the other"], ["side", "Side by side"]], value: "row" },
      x: { type: "range", label: "Hour in, x", min: 0, max: 10, step: 1, value: 2 },
      a1: { type: "range", label: "First: not before", min: 0, max: 8, step: 1, value: 4 },
      b1: { type: "range", label: "First takes", min: 0, max: 4, step: 1, value: 1 },
      a2: { type: "range", label: "Second: not before", min: 0, max: 12, step: 1, value: 7 },
      b2: { type: "range", label: "Second takes", min: 0, max: 4, step: 1, value: 2 },
    },
    data: { join, slow },
    make(ui) {
      "use strict";
      const { INK, GOLD, CYAN, VIOLET, RED, rgba, line, dot, text, clamp, plot, path } = M0H;
      return {
        frame(c, w, h) {
          const { how, x, a1, b1, a2, b2 } = ui.v, [a, b] = join(a1, b1, a2, b2, how), y = slow(x, a1, b1, a2, b2, how), knee = a - b, fs = clamp(w / 48, 12.5, 16);
          const [X, Y] = plot(c, { x: w * 0.09, y: h * 0.1, w: w * 0.86, h: h * 0.72, xs: [0, 10], ys: [0, 18], xt: [0, 2, 4, 6, 8, 10].map((v) => [v, String(v)]), yt: [0, 6, 12, 18].map((v) => [v, String(v)]), xl: "hour in", yl: "hour out", fs });
          if (knee > 0) { c.fillStyle = rgba(RED, 0.1); c.fillRect(X(0), Y(18), X(Math.min(knee, 10)) - X(0), Y(0) - Y(18)); text(c, "all of these come out the same", X(Math.min(knee, 10) / 2), Y(17), fs * 0.9, "#ffb3c2", { italic: true }); }
          const draw = (p, q, col, lw, dash = []) => { const k = clamp(p - q, 0, 10); c.setLineDash(dash); c.lineWidth = lw; c.strokeStyle = col; path(c, [[X(0), Y(Math.max(p, q))], [X(k), Y(Math.max(p, k + q))], [X(10), Y(Math.max(p, 10 + q))]]); c.stroke(); c.setLineDash([]); };
          draw(a1, b1, rgba(CYAN, 0.75), 1.6, [6, 5]); draw(a2, b2, rgba(VIOLET, 0.75), 1.6, [2, 4]); draw(a, b, GOLD, 3.2);
          c.lineWidth = 1.2; c.strokeStyle = rgba(INK, 0.5); line(c, [X(x), Y(0)], [X(x), Y(y)]); line(c, [X(0), Y(y)], [X(x), Y(y)]); c.fillStyle = INK; dot(c, X(x), Y(y), 6.5);
          const k = [["first", CYAN], ["second", VIOLET], ["both", GOLD]]; k.forEach(([s, col], i) => { const u = X(10) - (3 - i) * fs * 4.4; c.lineWidth = 3; c.strokeStyle = col; line(c, [u, h * 0.045], [u + fs * 1.1, h * 0.045]); text(c, s, u + fs * 1.4, h * 0.045, fs * 0.9, rgba(INK, 0.85), { align: "left" }); });
          ui.read(`Together: max(${a}, x + ${b}). ${x} goes in and ${y} comes out. ${knee > 0 ? `Every hour up to ${knee} comes out as ${a}` : "No two hours are confused"}`);
        },
      };
    },
  });
}
