/* Post 5. A day bent round into a dial, midnight at the bottom and noon at the top. From a time x the point
   moves to φx (the letter 早, one year) while x < 1/φ, and to φ²x − φ (the letter 晚, two years) otherwise.
   The point is kept as (a + bφ)/q in whole numbers, so "home again" is an equality and not a near miss.
   The bars along the foot are the letters, as wide as the years they take. Any ten-minute mark can be picked. */
{
  const PHI = (1 + Math.sqrt(5)) / 2, YEAR = 0.42, HOLD = 4.5;
  const at = ([a, b], q) => (a + b * PHI) / q;
  /** The letters from p/q to its first return: each has its years and the points it leaves and reaches. */
  const walk = (p, q) => {
    const out = [];
    let s = [p, 0];
    do {
      const late = at(s, q) >= 1 / PHI, [a, b] = s, to = late ? [a + b, a + 2 * b - q] : [b, a + b];
      out.push({ years: late ? 2 : 1, from: s, to });
      s = to;
    } while (s[0] !== p || s[1] !== 0);
    return out;
  };
  const trip = (name, p, q) => { const letters = walk(p, q); return { name, p, q, letters, years: letters.reduce((s, l) => s + l.years, 0) }; };
  const CASES = [["19:30", 13, 16], ["22:50", 137, 144], ["04:48", 1, 5], ["12:00", 1, 2]].map((k) => trip(...k));
  /** The ten-minute mark m of 144, as a fraction of a day in lowest terms. */
  const MARK = (m) => { let a = m, b = 144; while (a) [a, b] = [b % a, a]; const two = (v) => String(v).padStart(2, "0"); return trip(`${two(Math.floor(m / 6))}:${two((m % 6) * 10)}`, m / b, 144 / b); };

  M0H.figure("golden-clock", {
    shape: [1.5, 0.85],
    controls: { time: { type: "choice", label: "Time of day", options: CASES.map((k) => [k.name, k.name]), value: "19:30" } },
    data: { CASES, MARK },
    make(ui) {
      "use strict";
      const { TAU, INK, GOLD, CYAN, VIOLET, rgba, ease, line, dot, ring, text } = M0H;
      let own = null, over = -1, dial = [0, 0, 0];   // a mark picked on the dial, the mark under the pointer, and where the dial is
      const now = () => own || CASES.find((k) => k.name === ui.v.time), day = (m) => ((m % 144) + 144) % 144;
      const near = (x, y) => { const [cx, cy, R] = dial, far = Math.hypot(x - cx, y - cy); return x === null || far < R * 0.8 || far > R * 1.25 ? -1 : day(Math.round((Math.atan2(cx - x, y - cy) / TAU) * 144)); };
      const pick = (m) => { const k = MARK(m), named = CASES.find((q) => q.name === k.name); own = named ? null : k; ui.set("time", named ? named.name : null); ui.restart(); };

      return {
        still: 24 * YEAR + 1, moves: true,
        change() { own = null; ui.restart(); },
        hover(x, y) { over = near(x, y); return over >= 0; },
        tap(x, y) { const m = near(x, y); if (m >= 0) pick(m); },
        key(name) { const by = { ArrowLeft: -1, ArrowDown: -1, ArrowRight: 1, ArrowUp: 1 }[name]; if (!by) return false; const { p, q } = now(), m = (144 * p) / q; pick(day(by > 0 ? Math.floor(m + 1e-9) + 1 : Math.ceil(m - 1e-9) - 1)); return true; },
        /** To the end of the letter being written, then to the end of the next one. */
        step(t) {
          const { letters, years } = now(), lap = Math.floor(t / (years * YEAR + HOLD)) * (years * YEAR + HOLD);
          let end = lap;
          for (const l of letters) if ((end += l.years * YEAR) > t + 1e-6) return end + 1e-6;
          return lap + years * YEAR + HOLD + letters[0].years * YEAR + 1e-6;
        },
        frame(c, w, h, t) {
          const { name, p, q, letters, years } = now(), clock = t % (years * YEAR + HOLD);
          let n = 0, age = 0;
          while (n < letters.length && clock >= (age + letters[n].years) * YEAR) age += letters[n++].years;
          const home = n === letters.length, e = home ? 1 : ease((clock - age * YEAR) / (letters[n].years * YEAR));
          const foot = Math.max(34, h * 0.1), fs = Math.max(12, Math.min(17, w / 46)), R = Math.min(w * 0.4, ((h - foot) * 0.5 - fs * 1.45) / 1.075), cx = w / 2, cy = (h - foot) * 0.5;
          dial = [cx, cy, R];
          const on = (x, r = R) => [cx - Math.sin(x * TAU) * r, cy + Math.cos(x * TAU) * r], hue = (l) => (l.years === 1 ? GOLD : VIOLET);

          // the dial: a mark every ten minutes, and the two zones that decide the next letter
          for (let i = 0; i < 144; i++) {
            const hour = i % 6 === 0;
            c.lineWidth = hour ? 1.4 : 1; c.strokeStyle = hour ? "rgba(245,241,232,.6)" : "rgba(245,241,232,.26)";
            line(c, on(i / 144, R * 1.03), on(i / 144, R * (hour ? 1.075 : 1.055)));
          }
          for (const [x0, x1, col] of [[0, 1 / PHI, GOLD], [1 / PHI, 1, VIOLET]]) {
            c.lineWidth = 3; c.strokeStyle = rgba(col, 0.75); c.beginPath(); c.arc(cx, cy, R, TAU / 4 + x0 * TAU, TAU / 4 + x1 * TAU); c.stroke();
          }
          c.textAlign = "center"; c.textBaseline = "middle"; c.font = `${fs * 0.9}px KaTeX_Main, serif`; c.fillStyle = "rgba(245,241,232,.7)";
          [0, 6, 12, 18].forEach((g) => { const [x, y] = on(g / 24, R * 1.075 + fs * 0.9); c.fillText(String(g), x, y); });

          // one chord for each letter
          const start = on(p / q);
          let pen = start;
          c.globalCompositeOperation = "lighter";
          letters.slice(0, home ? n : n + 1).forEach((l, i) => {
            const a = on(at(l.from, q)), b = on(at(l.to, q)), g = i < n ? 1 : e, end = [a[0] + (b[0] - a[0]) * g, a[1] + (b[1] - a[1]) * g];
            c.lineWidth = 8; c.strokeStyle = rgba(hue(l), home ? 0.12 : 0.06); line(c, a, end);
            c.lineWidth = 1.6; c.strokeStyle = rgba(hue(l), home ? 0.95 : 0.7); line(c, a, end);
            pen = end;
          });
          c.globalCompositeOperation = "source-over";
          c.fillStyle = rgba(INK, 0.75); letters.slice(0, n).forEach((l) => { const [x, y] = on(at(l.to, q)); dot(c, x, y, 2.6); });
          c.lineWidth = 2; c.strokeStyle = CYAN; ring(c, start[0], start[1], 8);
          if (over >= 0) { const m = on(over / 144), k = on(over / 144, R * 0.84); c.lineWidth = 1.6; c.strokeStyle = GOLD; ring(c, m[0], m[1], 6); text(c, MARK(over).name, k[0], k[1], fs, GOLD); }
          c.fillStyle = "rgba(7,6,15,.9)"; dot(c, pen[0], pen[1], 7); c.fillStyle = INK; dot(c, pen[0], pen[1], 5);

          // the letters, on a ruler of years
          const wide = Math.min(w * 0.88, 860), u = wide / years, x0 = (w - wide) / 2, y0 = h - foot * 0.92, bh = foot * 0.66;
          let x = x0;
          letters.forEach((l, i) => {
            const g = i < n ? 1 : i === n ? e : 0, bw = l.years * u;
            c.fillStyle = rgba(hue(l), 0.1); c.fillRect(x + 1, y0, bw - 2, bh);
            c.fillStyle = rgba(hue(l), 0.82); c.fillRect(x + 1, y0, (bw - 2) * g, bh);
            if (u > 13) { c.font = `${Math.min(bh * 0.72, u * 0.8, 22)}px serif`; c.fillStyle = g > 0.55 ? "#07060f" : "rgba(245,241,232,.5)"; c.fillText(l.years === 1 ? "早" : "晚", x + bw / 2, y0 + bh / 2 + 1); }
            x += bw;
          });
          ui.read(home ? `${name} is home after ${n} letter${n === 1 ? "" : "s"} and ${years} year${years === 1 ? "" : "s"}` : `${name}: ${n} of ${letters.length} letter${letters.length === 1 ? "" : "s"}, ${age} year${age === 1 ? "" : "s"}`);
        },
      };
    },
  });
}
