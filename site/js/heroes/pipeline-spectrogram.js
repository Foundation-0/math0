/* Post 5. A four-tile, double-buffered copy pipeline written as a five-row spectrogram.
   Beat 0 fetches tile 0; beats 1, 2 and 3 overlap one write with the next fetch; beat 4 writes tile 3.
   Each tile k takes harmonic h_k from (11, 9, 12, 8), playing at 40 h_k Hz during fetch and 20 h_k Hz
   during write, with four partials [1, 2, 151/50, 51/10] split across warm gold (L) and cool cyan (R). */
{
  const H = [11, 9, 12, 8];
  const STAGES = [
    [{ tile: 0, stage: "fetch" }],
    [{ tile: 0, stage: "write" }, { tile: 1, stage: "fetch" }],
    [{ tile: 1, stage: "write" }, { tile: 2, stage: "fetch" }],
    [{ tile: 2, stage: "write" }, { tile: 3, stage: "fetch" }],
    [{ tile: 3, stage: "write" }],
  ];
  const MULT5 = [[100, "L", 1], [200, "L", 2], [302, "R", 3], [510, "R", 4]];
  const gcd = (a, b) => { while (b) [a, b] = [b, a % b]; return a; };
  /** Exact 1/5 Hz partials for one tile and stage. */
  const partials5 = (tile, stage) => {
    const h = H[tile], k = stage === "fetch" ? 2 : 1;
    return MULT5.map(([m, ch, p]) => ({ f5: k * m * h, tile, stage, ch, p }));
  };
  /** Sorted 1/5 Hz partials active on beat b (0 to 4). */
  const beatPartials5 = (b) => STAGES[b].flatMap(({ tile, stage }) => partials5(tile, stage)).sort((x, y) => x.f5 - y.f5);
  /** Tightest concurrent ratio on beat b, chosen by exact cross-multiplication. */
  const minGap = (b) => {
    const xs = beatPartials5(b);
    let best = null;
    for (let i = 0; i + 1 < xs.length; i++) {
      const a = xs[i], c = xs[i + 1];
      if (!best || c.f5 * best.a.f5 < best.b.f5 * a.f5) best = { a, b: c };
    }
    const g = gcd(best.b.f5, best.a.f5);
    return { a: best.a, b: best.b, num: best.b.f5 / g, den: best.a.f5 / g, cents: 1200 * Math.log2(best.b.f5 / best.a.f5) };
  };
  /** Exact concurrent fundamental ratio fetch / write on overlapping beats 1, 2, 3. */
  const beatRatio = (b) => {
    if (STAGES[b].length < 2) return null;
    const wf = 20 * H[STAGES[b][0].tile], ff = 40 * H[STAGES[b][1].tile], g = gcd(ff, wf);
    return [ff / g, wf / g];
  };
  /** Stiff-string n = 2 ratio forced by matching p3 = 3 sqrt(1 + 9B) = 151/50. */
  const STIFF_B = ((151 / 150) ** 2 - 1) / 9;
  const STIFF_P2 = 2 * Math.sqrt(1 + 4 * STIFF_B);

  M0H.figure("pipeline-spectrogram", {
    shape: [1.8, 0.78],
    controls: {
      beat: { type: "range", label: "Beat", min: 0, max: 4, step: 1, value: 1 },
      show: { type: "choice", label: "Rows", options: [["all", "All 5"], ["one", "Selected"]], value: "all" },
      stiff: { type: "toggle", label: "Stiff-string n = 2", value: false },
    },
    data: { H, STAGES, partials5, beatPartials5, minGap, beatRatio, STIFF_B, STIFF_P2 },
    make(ui) {
      "use strict";
      const { INK, GOLD, CYAN, VIOLET, RED, rgba, line, dot, box, text, clamp } = M0H;
      return {
        change() {},
        frame(c, w, h) {
          const { beat, show, stiff } = ui.v, big = w > 620, fs = clamp(w / 52, 11, 14.5);
          // left (or top): 1, 2, 2, 2, 1 double-buffered fetch/write schedule
          const lx = w * (big ? 0.03 : 0.05), ly = h * (big ? 0.14 : 0.08);
          const lw = w * (big ? 0.27 : 0.9), lh = h * (big ? 0.68 : 0.27);
          const rh = lh / 5, c1 = lx + lw * 0.22, cw = lw * 0.31, c2 = c1 + cw + lw * 0.05;
          text(c, "schedule (1, 2, 2, 2, 1)", lx + lw * 0.5, ly - fs * 0.9, fs * 0.88, rgba(INK, 0.78), { italic: true });
          text(c, "fetch", c1 + cw * 0.5, ly - fs * 0.15, fs * 0.76, rgba(GOLD, 0.85));
          text(c, "write", c2 + cw * 0.5, ly - fs * 0.15, fs * 0.76, rgba(CYAN, 0.85));
          for (let b = 0; b < 5; b++) {
            const ry = ly + b * rh, active = b === beat;
            if (active) {
              box(c, lx, ry + 2, lw, Math.max(4, rh - 4), 4);
              c.fillStyle = rgba(INK, 0.09); c.fill();
            }
            text(c, `b${b}`, lx + lw * 0.09, ry + rh * 0.5, fs * 0.82, rgba(INK, active ? 1 : 0.55));
            for (const { tile, stage } of STAGES[b]) {
              const bx = stage === "fetch" ? c1 : c2, col = stage === "fetch" ? GOLD : CYAN;
              const f0 = (stage === "fetch" ? 40 : 20) * H[tile];
              box(c, bx, ry + rh * 0.16, Math.max(8, cw), Math.max(6, rh * 0.68), 4);
              c.fillStyle = rgba(col, active ? 0.3 : 0.12); c.fill();
              c.lineWidth = active ? 1.5 : 0.8; c.strokeStyle = rgba(col, active ? 0.95 : 0.45); c.stroke();
              text(c, `T${tile} · ${f0}`, bx + cw * 0.5, ry + rh * 0.5, fs * 0.72, active ? INK : rgba(INK, 0.65));
            }
            text(c, String(STAGES[b].length), lx + lw * 0.95, ry + rh * 0.5, fs * 0.78, rgba(INK, active ? 0.95 : 0.45));
          }
          // handoff arcs linking fetch of tile k on beat k to write of tile k on beat k + 1
          c.lineWidth = 1.1; c.strokeStyle = rgba(INK, 0.28);
          for (let k = 0; k < 4; k++) {
            const y0 = ly + (k + 0.5) * rh, y1 = ly + (k + 1.5) * rh;
            line(c, [c1 + cw, y0], [c2, y1]);
          }

          // right (or bottom): log2 spectrogram from 160 to 2560 Hz
          const sx = w * (big ? 0.36 : 0.1), sy = h * (big ? 0.14 : 0.45);
          const sw = w * (big ? 0.61 : 0.85), sh = h * (big ? 0.68 : 0.4);
          const lo = Math.log2(140), hi = Math.log2(2800);
          const X = (hz) => sx + ((Math.log2(hz) - lo) / (hi - lo)) * sw;
          text(c, "spectrogram (160 to 2560 Hz, log scale)", sx + sw * 0.5, sy - fs * 0.9, fs * 0.88, rgba(INK, 0.78), { italic: true });
          // octave grid
          for (const hz of [160, 320, 640, 1280, 2560]) {
            const gx = X(hz);
            c.lineWidth = 1; c.strokeStyle = rgba(INK, 0.14);
            line(c, [gx, sy], [gx, sy + sh]);
            text(c, String(hz), gx, sy + sh + fs * 0.9, fs * 0.76, rgba(INK, 0.68));
          }
          c.strokeStyle = rgba(INK, 0.4); line(c, [sx, sy + sh], [sx + sw, sy + sh]);
          text(c, "frequency (Hz)  ·  gold L: 1, 2  ·  cyan R: 3.02, 5.10", sx + sw * 0.5, sy + sh + fs * 2.05, fs * 0.76, rgba(INK, 0.65), { italic: true });

          const rows = show === "all" ? [0, 1, 2, 3, 4] : [beat];
          const rowH = sh / rows.length;
          rows.forEach((b, idx) => {
            const y0 = sy + idx * rowH, active = b === beat, xs = beatPartials5(b);
            if (active && show === "all") {
              c.fillStyle = rgba(INK, 0.06); c.fillRect(sx, y0 + 1, sw, Math.max(4, rowH - 2));
            }
            c.lineWidth = 1; c.strokeStyle = rgba(INK, 0.1); line(c, [sx, y0 + rowH], [sx + sw, y0 + rowH]);
            for (const item of xs) {
              const hz = item.f5 / 5, px = X(hz), col = item.ch === "L" ? GOLD : CYAN;
              const pad = rowH * 0.16;
              c.lineWidth = active ? (show === "one" ? 3.2 : 2.4) : 1.3;
              c.strokeStyle = rgba(col, active ? 0.95 : 0.35);
              line(c, [px, y0 + pad], [px, y0 + rowH - pad]);
              if (show === "one") {
                c.fillStyle = col; dot(c, px, y0 + pad, 3);
                text(c, `${hz % 1 ? hz.toFixed(1) : hz}`, px, y0 + (item.p % 2 ? pad * 0.5 : rowH - pad * 0.45), fs * 0.68, rgba(col, 0.92));
              }
            }
            if (stiff) {
              for (const { tile, stage } of STAGES[b]) {
                const f0 = (stage === "fetch" ? 40 : 20) * H[tile];
                const gx = X(f0 * STIFF_P2), pad = rowH * 0.12;
                c.lineWidth = active ? 1.8 : 1; c.strokeStyle = rgba(RED, active ? 0.95 : 0.4);
                c.setLineDash([3, 3]); line(c, [gx, y0 + pad], [gx, y0 + rowH - pad]); c.setLineDash([]);
              }
            }
            if (active) {
              const g = minGap(b), xA = X(g.a.f5 / 5), xB = X(g.b.f5 / 5), ym = y0 + rowH * 0.22;
              c.lineWidth = 1.6; c.strokeStyle = VIOLET;
              line(c, [xA, ym], [xB, ym]);
              line(c, [xA, ym - 4], [xA, ym + 4]);
              line(c, [xB, ym - 4], [xB, ym + 4]);
              const lxMid = clamp((xA + xB) / 2, sx + 48, sx + sw - 48);
              text(c, `${g.num}/${g.den} (${g.cents.toFixed(2)} c)`, lxMid, ym - fs * 0.72, fs * 0.72, VIOLET);
            }
          });

          const g = minGap(beat), ratio = beatRatio(beat);
          const tones = STAGES[beat].map(({ tile, stage }) => `${stage} T${tile} at ${(stage === "fetch" ? 40 : 20) * H[tile]} Hz`).join(" and ");
          const extra = stiff ? ` Stiff-string n = 2 predicts ${STIFF_P2.toFixed(4)} (+5.13 cents, 21.6 standard errors off).` : "";
          ui.read(
            ratio
              ? `Beat ${beat}: ${tones} (ratio ${ratio[0]}/${ratio[1]}). Closest partials: ${g.num}/${g.den} (${g.cents.toFixed(2)} cents), zero collisions.${extra}`
              : `Beat ${beat}: ${tones}. Closest partials: ${g.num}/${g.den} (${g.cents.toFixed(2)} cents), zero collisions.${extra}`
          );
        },
      };
    },
  });
}
