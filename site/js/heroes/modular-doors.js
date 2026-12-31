/* Post 5. One rule for three pieces. A letter that lasts g places is drawn as g - 1 silent places and a dot. A door
   shuts after k silent places in a row, so it stays open to the end exactly when no letter lasts longer than k.
   The dial has eight transfers, and a rhythm cuts them into beats: all 128 ways are on the chart, by number of
   beats. The clock letter is Russell's 19:30, one place a year. Log entry 31 is drawn with its five I's as dots. */
{
  const N = 8;
  /** Every way to cut n into beats, the longest beats first. */
  const cuts = (n) => (n ? Array.from({ length: n }, (_, i) => n - i).flatMap((g) => cuts(n - g).map((r) => [g, ...r])) : [[]]);
  const ALL = cuts(N).sort((a, b) => a.length - b.length);
  const raster = (word) => word.flatMap((g) => [...Array(g - 1).fill(0), 1]);
  /** The place at which the door shuts, or -1. */
  const shuts = (dots, k) => { let c = 0; for (let i = 0; i < dots.length; i++) { c = dots[i] ? 0 : c + 1; if (c >= k) return i; } return -1; };
  /** The number of words of n places whose letters last at most k. */
  const count = (n, k) => { const w = [1]; for (let i = 1; i <= n; i++) w.push(w.slice(Math.max(0, i - k)).reduce((a, b) => a + b, 0)); return w[n]; };
  const fits = (k) => ALL.filter((w) => shuts(raster(w), k) < 0), fastest = (k) => { const f = fits(k); return f.filter((w) => w.length === f[0].length); };
  const WORDS = { clock: [2, 1, 2, 1, 2, 2, 1, 1, 1, 1, 2, 1, 2, 1, 2, 2], entry: [2, 3, 2, 3, 3] };

  M0H.figure("modular-doors", {
    shape: [1.55, 0.66],
    controls: {
      word: { type: "choice", label: "Piece", options: [["dial", "Bronze dial"], ["clock", "Clock letter"], ["entry", "Log entry 31"]], value: "dial" },
      k: { type: "choice", label: "Silent places that shut the door", options: [["1", "k = 1"], ["2", "k = 2"], ["3", "k = 3"], ["4", "k = 4"]], value: "3" },
      next: { type: "button", label: "Next fastest" },
    },
    data: { ALL, WORDS, raster, shuts, count, fits, fastest },
    make(ui) {
      "use strict";
      const { TAU, INK, GOLD, CYAN, VIOLET, RED, GREEN, rgba, line, dot, ring, text, clamp, near, num } = M0H, HUES = ["", GOLD, VIOLET, CYAN, GREEN, "#f4a27a", "#f4a27a", "#f4a27a", "#f4a27a"], LAP = 5.6, HOLD = 3.4;
      let rhythm = fastest(+ui.v.k)[0], spots = [], over = -1, gap = 1, area = null;
      const key = (w) => w.join(""), word = () => (ui.v.word === "dial" ? rhythm : WORDS[ui.v.word]);
      const choose = (w) => { rhythm = w; ui.set("word", "dial"); ui.restart(); };
      const find = (x, y) => { if (!area || x === null || ui.v.word !== "dial") return -1; let best = -1, far = 16; spots.forEach((s, i) => { const d = Math.hypot(Math.max(0, Math.abs(x - s[0]) - s[2] / 2), y - s[1]); if (d < far) { far = d; best = i; } }); return best; };
      const cycle = () => { const f = fastest(+ui.v.k), i = f.findIndex((w) => key(w) === key(rhythm)); choose(f[(i + 1) % f.length]); };

      return {
        moves: true, still: LAP + 0.5,
        change(name) { if (name === "k" && ui.v.word === "dial") rhythm = fastest(+ui.v.k)[0]; over = -1; ui.restart(); },
        press: cycle,
        step(t) { const n = word().reduce((a, b) => a + b, 0), u = LAP / n, lap = LAP + HOLD, s = t % lap; return s >= LAP - 1e-6 ? Math.floor(t / lap) * lap + lap + u + 1e-6 : Math.floor(t / lap) * lap + (Math.floor(s / u + 1e-6) + 1) * u + 1e-6; },
        hover(x, y) { over = find(x, y); return over >= 0; },
        tap(x, y) { const i = find(x, y); if (i >= 0) choose(ALL[i]); },
        key(name) {
          const by = { ArrowLeft: -1, ArrowRight: 1, ArrowUp: -1, ArrowDown: 1 }[name];
          if (name === "Enter") { cycle(); return true; }
          if (!by || ui.v.word !== "dial") return false;
          choose(ALL[clamp(ALL.findIndex((w) => key(w) === key(rhythm)) + by, 0, ALL.length - 1)]); return true;
        },
        frame(c, w, h, t, dt) {
          const mode = ui.v.word, k = +ui.v.k, W = word(), dots = raster(W), n = dots.length, shut = shuts(dots, k), wide = w > 620, fs = clamp(w / 50, 12.5, 16);
          const s = t % (LAP + HOLD), pos = Math.min(n, s / (LAP / n)), last = shut < 0 ? n : shut + 1, went = Math.min(Math.floor(pos + 1e-6), last), closed = shut >= 0 && went > shut;
          const pw = wide ? w * 0.47 : w, ph = wide ? h : h * 0.5, cx = pw * 0.5, cy = ph * 0.46, R = Math.min(pw * 0.36, ph * 0.33), on = (i, r) => { const a = (i / n) * TAU - TAU / 4; return [cx + Math.cos(a) * r, cy + Math.sin(a) * r]; };

          // the letters as arcs, each with its dot in its last place
          const thick = R * 0.17, pad = Math.min(0.12, 0.9 / n);
          let from = 0;
          W.forEach((g) => {
            const a0 = ((from + pad) / n) * TAU - TAU / 4, a1 = ((from + g - pad) / n) * TAU - TAU / 4, late = from >= last && closed;
            c.lineCap = "butt"; c.lineWidth = thick; c.strokeStyle = rgba(HUES[g], late ? 0.1 : 0.3); c.beginPath(); c.arc(cx, cy, R, a0, a1); c.stroke(); c.lineCap = "round";
            const [x, y] = on(from + g / 2, R * 1.24); text(c, mode === "clock" ? (g === 1 ? "早" : "晚") : String(g), x, y, mode === "clock" ? fs * 0.85 : fs * 1.15, late ? rgba(HUES[g], 0.4) : HUES[g]);
            from += g;
          });
          dots.forEach((d, i) => {
            const [x, y] = on(i + 0.5, R), done = i < went, q = Math.min(thick * 0.3, (R * TAU) / n / 3);
            if (d) { c.fillStyle = done ? INK : rgba(INK, 0.4); dot(c, x, y, q); } else { c.lineWidth = 1.3; c.strokeStyle = closed && i <= shut && i > shut - k ? RED : rgba(INK, done ? 0.75 : 0.32); ring(c, x, y, q * 0.8); }
          });
          if (went < last || (shut < 0 && pos < n)) { const [x, y] = on(Math.min(pos, last), R); c.fillStyle = rgba(INK, 0.2); dot(c, x, y, thick * 0.75); c.fillStyle = "#fff"; dot(c, x, y, thick * 0.22); }

          // the door: two leaves that close by one k-th for every silent place
          let quiet = 0; for (let i = 0; i < went; i++) quiet = dots[i] ? 0 : quiet + 1;
          const aim = closed ? 0 : 1 - quiet / k; gap = dt ? near(gap, aim, dt, 14) : aim;   // Step draws one frame, so nothing slides
          const dw = R * 0.42, dh = R * 0.72, dy = cy - dh * 0.6, col = closed ? RED : CYAN;
          if (gap > 0.02) { c.fillStyle = rgba(GOLD, 0.24); c.fillRect(cx - dw * gap, dy, 2 * dw * gap, dh); }
          for (const z of [-1, 1]) { c.fillStyle = rgba(col, 0.22); c.fillRect(z < 0 ? cx - dw : cx + dw * gap, dy, dw * (1 - gap), dh); c.lineWidth = 1.8; c.strokeStyle = col; line(c, [cx + z * dw * gap, dy], [cx + z * dw * gap, dy + dh]); }
          c.lineWidth = 1.8; c.strokeStyle = rgba(INK, 0.6); c.strokeRect(cx - dw, dy, 2 * dw, dh);
          text(c, closed ? "shut" : `silent: ${quiet} of ${k}`, cx, dy + dh + fs * 1.05, fs * 0.92, closed ? "#ffb3c2" : rgba(INK, 0.85));

          // the same word in one line
          const u = Math.min((pw * 0.86) / n, 30), lx = cx - (u * n) / 2, ly = ph * 0.925; let x = lx;
          W.forEach((g) => { c.lineWidth = 1.2; c.strokeStyle = rgba(HUES[g], 0.75); M0H.box(c, x + 1.5, ly - Math.min(11, u * 0.6), g * u - 3, Math.min(22, u * 1.2), 4); c.stroke(); x += g * u; });
          dots.forEach((d, i) => { const px = lx + (i + 0.5) * u; if (d) { c.fillStyle = i < went ? INK : rgba(INK, 0.45); dot(c, px, ly, Math.min(4.6, u * 0.26)); } else { c.fillStyle = rgba(INK, 0.4); dot(c, px, ly, 1.3); } });

          const ox = wide ? pw : 0, oy = wide ? 0 : ph, qw = wide ? w - pw : w, qh = h - oy, best = fastest(k), good = new Set(fits(k).map(key)), gold = new Set(best.map(key));
          spots = []; area = mode === "dial" ? [ox, oy, qw, qh] : null;
          if (mode === "dial") {   // all 128 rhythms, a column for each number of beats
            const colw = (qw * 0.95) / N, gx = ox + qw * 0.02, top = oy + fs * (wide ? 4.2 : 2.9), rh = (qh - (top - oy) - fs * 2.2) / 35, bw = colw * 0.8, cell = bw / N, seen = Array(N + 1).fill(0);
            text(c, `${good.size} of the ${ALL.length} rhythms keep the door open`, ox + qw / 2, oy + fs * (wide ? 1.5 : 0.9), fs * 1.02, INK, { italic: true });
            text(c, best.length === 1 ? "gold: the one with fewest beats" : `gold: the ${best.length} with fewest beats`, ox + qw / 2, oy + fs * (wide ? 2.9 : 2.1), fs * 0.92, GOLD);
            ALL.forEach((W2, i) => {
              const b = W2.length, y = top + (seen[b]++ + 0.5) * rh, x0 = gx + (b - 1) * colw + colw * 0.1, id = key(W2), mine = id === key(rhythm), th = Math.min(rh * 0.62, 8);
              spots.push([x0 + bw / 2, y, bw]);
              if (mine || i === over) { c.fillStyle = mine ? rgba(INK, 0.24) : rgba(INK, 0.12); M0H.box(c, x0 - 3, y - rh * 0.62, bw + 6, rh * 1.24, 3); c.fill(); }
              c.fillStyle = gold.has(id) ? GOLD : good.has(id) ? rgba(INK, 0.68) : rgba(INK, 0.13); let p = x0;
              W2.forEach((g) => { c.fillRect(p + 0.7, y - th / 2, g * cell - 1.4, th); p += g * cell; });
            });
            for (let b = 1; b <= N; b++) text(c, b === N ? "8 beats" : String(b), gx + (b - 0.5) * colw, h - fs * 0.85, fs * 0.85, rgba(INK, 0.6));
          } else {
            const total = mode === "clock" ? 24 : 13, y0 = oy + qh * (wide ? 0.3 : 0.24), rh = qh * (wide ? 0.13 : 0.15);
            text(c, mode === "clock" ? "Words of 24 years, by longest letter" : "Words of 13 places, by longest letter", ox + qw / 2, oy + qh * (wide ? 0.16 : 0.07), fs * 1.05, INK, { italic: true });
            for (let j = 1; j <= 4; j++) {
              const y = y0 + (j - 1) * rh, on2 = j === k, open = shuts(dots, j) < 0;
              if (on2) { c.fillStyle = rgba(INK, 0.1); M0H.box(c, ox + qw * 0.07, y - rh * 0.42, qw * 0.86, rh * 0.84, 6); c.fill(); }
              text(c, `k = ${j}`, ox + qw * 0.12, y, fs, on2 ? INK : rgba(INK, 0.65), { align: "left" }); text(c, num(count(total, j)), ox + qw * 0.56, y, fs * 1.05, on2 ? GOLD : rgba(INK, 0.75), { align: "right" });
              text(c, open ? "this word: open" : "this word: shut", ox + qw * 0.62, y, fs * 0.92, open ? rgba(CYAN, on2 ? 1 : 0.7) : rgba("#ffb3c2", on2 ? 1 : 0.7), { align: "left" });
            }
            text(c, mode === "clock" ? "Fibonacci numbers when k = 2" : "each I follows one y or two, never three", ox + qw / 2, y0 + 4 * rh + fs * 0.4, fs * 0.92, rgba(INK, 0.7), { italic: true });
          }

          const nth = ["", "first", "second", "third", "fourth"][k], long = Math.max(...W), held = shut < 0 ? 0 : W[dots.slice(0, shut).filter(Boolean).length], said = mode === "dial" ? W.join(" + ") : mode === "clock" ? "Russell’s 19:30" : "Log entry 31";
          if (shut >= 0) ui.read(`${said}, k = ${k}: the ${nth} silent place ${k === 1 ? "" : "in a row "}shuts the door, inside a letter of ${held} places`);
          else if (mode === "dial") ui.read(`${said}, k = ${k}: open to the end. ${good.size} rhythm${good.size === 1 ? "" : "s"} pass, and ${best.length === 1 ? `one is fastest, with ${best[0].length} beats` : `${best.length} share the fewest beats, ${best[0].length}`}`);
          else ui.read(`${said}, k = ${k}: the door stays open to the end, because no letter lasts longer than ${long} places`);
        },
      };
    },
  });
}
