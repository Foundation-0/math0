/* Post 5. A shifted copy head aligns the query with the previous step's key.
   With self-match margin gamma and an additive lag penalty g(Delta), two-hop copying beats a lag-1
   distractor while g(Delta) - g(1) < gamma. A linear slope m fails deterministically from 1 + ceil(gamma/m);
   removing the slope keeps the margin +gamma at every lag. */
{
  const SLOPES = { "1/8": [1, 8], "1/5": [1, 5], "1/4": [1, 4], "1/3": [1, 3] };
  /** First integer lag where retrieval fails deterministically (exact ceiling for linear slopes). */
  const critLag = (gamma, slope) => {
    if (SLOPES[slope]) {
      const [num, den] = SLOPES[slope];
      return 1 + Math.ceil((gamma * den) / num);
    }
    return Math.ceil(Math.exp(gamma / 0.45));
  };
  /** Score advantage S(target, delta) - S(distractor, 1) under clean shift (B = 0). */
  const advantage = (delta, gamma, slope) => {
    if (SLOPES[slope]) {
      const [num, den] = SLOPES[slope];
      const diff = gamma * den - num * (delta - 1);
      return { val: diff / den, pass: diff > 0 };
    }
    const val = gamma - 0.45 * Math.log(delta);
    return { val, pass: val > 0 };
  };
  /** 16-symbol Walsh-Hadamard +/-1 codewords (self-dot 16, distinct-dot 0 -> margin 4 at scale 1/4). */
  const parity4 = (n) => ((((n & 1) + ((n >> 1) & 1) + ((n >> 2) & 1) + ((n >> 3) & 1)) & 1) === 0 ? 1 : -1);
  const walsh16 = (a, j) => parity4(a & j);
  const dot16 = (a, b) => { let s = 0; for (let j = 0; j < 16; j++) s += walsh16(a, j) * walsh16(b, j); return s; };
  /** Exact 16-symbol witness check at gamma = 4 (margin = dot16 / 4). */
  const walshPass = (delta, slope) => {
    const selfScore = dot16(0, 0) / 4, offScore = dot16(0, 1) / 4;
    if (SLOPES[slope]) {
      const [num, den] = SLOPES[slope];
      return (selfScore - offScore) * den > num * (delta - 1);
    }
    return selfScore - offScore > 0.45 * Math.log(delta);
  };

  M0H.figure("induction-horizon", {
    shape: [1.8, 0.8],
    controls: {
      delta: { type: "range", label: "Lag Δ", min: 2, max: 40, step: 1, value: 21 },
      gamma: { type: "range", label: "Margin γ", min: 2, max: 8, step: 1, value: 4 },
      slope: { type: "choice", label: "Penalty", options: [["1/8", "Δ/8"], ["1/5", "Δ/5"], ["1/4", "Δ/4"], ["1/3", "Δ/3"], ["log", "0.45 ln Δ"]], value: "1/5" },
    },
    data: { SLOPES, critLag, advantage, walsh16, dot16, walshPass },
    make(ui) {
      "use strict";
      const { INK, GOLD, CYAN, RED, GREEN, rgba, line, dot, box, text, clamp, num, plot, path } = M0H;
      return {
        change() {},
        frame(c, w, h) {
          const { delta, gamma, slope } = ui.v, big = w > 620, fs = clamp(w / 50, 11, 14.5);
          const crit = critLag(gamma, slope), cur = advantage(delta, gamma, slope);

          // main plot: score advantage against lag Delta (1 to 40)
          const px = w * (big ? 0.08 : 0.14), py = h * (big ? 0.13 : 0.09);
          const pw = w * (big ? 0.59 : 0.81), ph = h * (big ? 0.65 : 0.45);
          const [X, Y] = plot(c, {
            x: px, y: py, w: pw, h: ph, xs: [1, 40], ys: [-4, 9],
            xt: [1, 10, 20, 30, 40].map((v) => [v, String(v)]),
            yt: [-4, -2, 0, 2, 4, 6, 8].map((v) => [v, String(v)]),
            xl: "lag Δ (tokens between the two copies of A)", yl: "score advantage", fs,
          });

          // shaded pass / fail bands across y = 0
          const y0 = Y(0);
          c.fillStyle = rgba(GREEN, 0.06); c.fillRect(px, py, pw, Math.max(0, y0 - py));
          c.fillStyle = rgba(RED, 0.07); c.fillRect(px, y0, pw, Math.max(0, py + ph - y0));
          c.lineWidth = 1.2; c.strokeStyle = rgba(INK, 0.55); line(c, [px, y0], [px + pw, y0]);
          text(c, "copy succeeds", px + pw - 6, y0 - fs * 0.7, fs * 0.72, rgba(GREEN, 0.82), { align: "right", italic: true });
          text(c, "copy fails", px + pw - 6, y0 + fs * 0.75, fs * 0.72, rgba(RED, 0.82), { align: "right", italic: true });

          // zero-slope curve (constant +gamma)
          c.lineWidth = 2.2; c.strokeStyle = CYAN;
          line(c, [X(1), Y(gamma)], [X(40), Y(gamma)]);
          text(c, "zero slope (g = 0)", X(39), Y(gamma) - fs * 0.68, fs * 0.74, CYAN, { align: "right" });

          // penalized curve, clipped cleanly to the vertical range [-4, 9]
          const pts = [];
          for (let d = 1; d <= 40; d++) {
            const v = advantage(d, gamma, slope).val;
            if (v >= -4) pts.push([X(d), Y(clamp(v, -4, 9))]);
            else {
              const prev = advantage(d - 1, gamma, slope).val;
              if (d > 1 && prev > -4) {
                const f = (prev - (-4)) / (prev - v);
                pts.push([X(d - 1 + f), Y(-4)]);
              }
              break;
            }
          }
          if (pts.length > 1) {
            c.lineWidth = 2.4; c.strokeStyle = GOLD; path(c, pts); c.stroke();
          }

          // vertical cliff line when within [2, 40]
          if (crit >= 2 && crit <= 40) {
            c.lineWidth = 1.4; c.strokeStyle = rgba(RED, 0.85); c.setLineDash([4, 4]);
            line(c, [X(crit), py], [X(crit), py + ph]); c.setLineDash([]);
            text(c, `cliff Δ = ${crit}`, clamp(X(crit), px + 36, px + pw - 36), py + fs * 0.75, fs * 0.74, RED);
          }

          // active lag marker
          c.lineWidth = 1; c.strokeStyle = rgba(INK, 0.3); c.setLineDash([2, 3]);
          line(c, [X(delta), py], [X(delta), py + ph]); c.setLineDash([]);
          c.fillStyle = CYAN; dot(c, X(delta), Y(gamma), 4.5);
          c.fillStyle = cur.pass ? GREEN : RED; dot(c, X(delta), Y(clamp(cur.val, -4, 9)), 5);

          // right (or bottom): two-hop schematic and margin readout
          const rx = big ? w * 0.71 : w * 0.08, ry = big ? h * 0.14 : h * 0.66;
          const rw = big ? w * 0.26 : w * 0.84, rh = big ? h * 0.68 : h * 0.28;
          box(c, rx, ry, rw, rh, 6);
          c.fillStyle = rgba(INK, 0.04); c.fill();
          c.lineWidth = 1; c.strokeStyle = rgba(INK, 0.16); c.stroke();

          text(c, "two-hop copy circuit", rx + rw * 0.5, ry + fs * 1.1, fs * 0.86, rgba(INK, 0.82), { italic: true });
          text(c, `A  B  … (${delta - 1}) …  A  →  ${cur.pass ? "B" : "×"}`, rx + rw * 0.5, ry + fs * 2.5, fs * 0.9, cur.pass ? GREEN : RED);
          text(c, "k_t[:64] ← k_{t-1}[:64]", rx + rw * 0.5, ry + fs * 3.7, fs * 0.74, rgba(INK, 0.65));

          const by0 = ry + fs * 5.0, gap = big ? fs * 2.7 : fs * 1.9;
          const rows = [
            ["zero slope", gamma, CYAN, true],
            [slope === "log" ? "0.45 ln Δ" : `slope ${slope}`, cur.val, cur.pass ? GREEN : RED, cur.pass],
          ];
          rows.forEach(([lbl, val, col, ok], i) => {
            const y = by0 + i * gap, barW = rw * 0.84, bx = rx + rw * 0.08;
            text(c, lbl, bx, y, fs * 0.78, rgba(INK, 0.78), { align: "left" });
            text(c, `${val >= 0 ? "+" : "−"}${Math.abs(val).toFixed(2)} (${ok ? "pass" : "fail"})`, bx + barW, y, fs * 0.78, col, { align: "right" });
            const barY = y + fs * 0.65, zeroX = bx + barW * 0.35;
            box(c, bx, barY, barW, 7, 3); c.fillStyle = rgba(INK, 0.09); c.fill();
            c.fillStyle = rgba(col, 0.82);
            if (val >= 0) c.fillRect(zeroX, barY, Math.min(barW * 0.65, (val / 9) * barW * 0.65), 7);
            else {
              const len = Math.min(barW * 0.35, (Math.abs(val) / 5) * barW * 0.35);
              c.fillRect(zeroX - len, barY, len, 7);
            }
            c.strokeStyle = rgba(INK, 0.45); line(c, [zeroX, barY - 2], [zeroX, barY + 9]);
          });
          text(c, `cliff: Δ = ${num(crit)}`, rx + rw * 0.5, ry + rh - fs * 0.9, fs * 0.8, rgba(INK, 0.75));

          const kind = slope === "log" ? "0.45 ln Δ" : `linear slope ${slope}`;
          ui.read(
            cur.pass
              ? `Lag ${delta} with margin ${gamma} and ${kind}: advantage is +${cur.val.toFixed(2)} and copying succeeds (cliff at lag ${num(crit)}). Zero slope keeps +${gamma} at every lag`
              : `Lag ${delta} with margin ${gamma} and ${kind}: advantage drops to ${cur.val.toFixed(2).replace("-", "−")} and copying fails (cliff at lag ${num(crit)}). Zero slope keeps +${gamma} at every lag`
          );
        },
      };
    },
  });
}
