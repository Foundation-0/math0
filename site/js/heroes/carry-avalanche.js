/* Post 5. Tiles have to be in a buffer by the cycle in which they are wanted. Forward, each read starts as early as the
   buffers and the ports let it. The local test compares only a tile with the one that takes over its buffer. It never
   sees the queue at the port, where one late start pushes the next and that one the next. */
{
  const STREAMS = { burst: [10, 10, 10, 10, 12, 12, 12, 12], early: [1, 1, 2, 2, 6, 7, 8, 9], steady: [3, 4, 5, 6, 7, 8, 9, 10] };
  /** Earliest starts. why: 0 free, 1 waits for the port, 2 waits for a buffer. */
  const forward = (need, B, L, P, lead = 0) => { const t = [], why = []; need.forEach((n, i) => { let s = i ? t[i - 1] : -lead, y = i ? why[i - 1] && s > t[i - 1] ? 1 : 0 : 0; if (i >= P && t[i - P] + 1 > s) { s = t[i - P] + 1; y = 1; } if (i >= B && need[i - B] + 1 > s) { s = need[i - B] + 1; y = 2; } t.push(s); why.push(y); }); return { t, why, late: need.map((n, i) => Math.max(0, t[i] + L - n)) }; };
  /** Latest starts that are still in time. */
  const latest = (need, L, P) => { const s = []; for (let i = need.length - 1; i >= 0; i--) s[i] = Math.min(need[i] - L, i + P < need.length ? s[i + P] - 1 : Infinity, i + 1 < need.length ? s[i + 1] : Infinity); return s; };
  const margin = (need, B, L) => { let m = Infinity; for (let i = 0; i + B < need.length; i++) m = Math.min(m, need[i + B] - need[i] - L - 1); return m; };
  /** The least lead and the least number of buffers with which nothing is late. */
  const cure = (need, L, P) => { const s = latest(need, L, P); let B = 1, freed = 0; need.forEach((_, i) => { while (freed < i && need[freed] < s[i]) freed++; B = Math.max(B, i - freed + 1); }); return { lead: Math.max(0, -s[0]), B }; };

  M0H.figure("carry-avalanche", {
    shape: [1.7, 0.86],
    controls: {
      stream: { type: "choice", label: "Wanted", options: [["burst", "Two bursts of four"], ["early", "A busy start"], ["steady", "One in each cycle"]], value: "burst" },
      B: { type: "range", label: "Buffers", min: 1, max: 8, step: 1, value: 4 },
      P: { type: "range", label: "Ports", min: 1, max: 4, step: 1, value: 1 },
      L: { type: "range", label: "Read time", min: 1, max: 4, step: 1, value: 1 },
      lead: { type: "range", label: "Start earlier by", min: 0, max: 8, step: 1, value: 0 },
    },
    data: { STREAMS, forward, latest, margin, cure },
    make(ui) {
      "use strict";
      const { INK, GOLD, CYAN, VIOLET, RED, GREEN, rgba, line, dot, box, text, clamp } = M0H;
      return {
        frame(c, w, h) {
          const { stream, B, P, L, lead } = ui.v, need = STREAMS[stream], F = forward(need, B, L, P, lead), m = margin(need, B, L), fix = cure(need, L, P), n = need.length, big = w > 620, fs = clamp(w / 48, 12.5, 16);
          const lo = Math.min(-lead, 0), hi = Math.max(...need, ...F.t.map((t) => t + L)) + 1, x0 = w * (big ? 0.1 : 0.14), S = w * 0.95 - x0, u = S / (hi - lo), X = (v) => x0 + (v - lo) * u, y0 = h * 0.12, row = (h * (big ? 0.7 : 0.66)) / n, Y = (i) => y0 + (i + 0.5) * row;
          for (let v = lo; v <= hi; v++) { c.lineWidth = 1; c.strokeStyle = rgba(INK, v === 0 ? 0.4 : 0.09); line(c, [X(v), y0], [X(v), y0 + n * row]); if (u > 22 || v % 2 === 0) text(c, String(v).replace("-", "−"), X(v), y0 - fs * 0.75, fs * 0.82, rgba(INK, 0.65)); }
          text(c, "tile", x0 - fs * 0.7, y0 - fs * 0.75, fs * 0.85, rgba(INK, 0.7), { align: "right", italic: true });
          need.forEach((d, i) => {
            const late = F.late[i], t = F.t[i], y = Y(i), why = F.why[i], from = why === 2 ? [X(need[i - B]), Y(i - B)] : why === 1 ? [X(F.t[i - P]), Y(i - P)] : null;
            text(c, String(i + 1), x0 - fs * 0.9, y, fs * 0.95, late ? RED : INK, { align: "right" });
            if (from) { c.lineWidth = 1.5; c.strokeStyle = rgba(why === 2 ? VIOLET : late ? RED : CYAN, 0.75); c.beginPath(); c.moveTo(...from); c.quadraticCurveTo(from[0], y, X(t), y); c.stroke(); }
            box(c, X(t), y - row * 0.26, L * u, row * 0.52, 4); c.fillStyle = rgba(late ? RED : CYAN, 0.7); c.fill(); if (!late) { c.fillStyle = rgba(INK, 0.13); c.fillRect(X(t + L), y - row * 0.07, (d - t - L) * u, row * 0.14); }
            c.fillStyle = GOLD; c.beginPath(); const r = Math.min(row * 0.3, 7); c.moveTo(X(d), y - r); c.lineTo(X(d) + r, y); c.lineTo(X(d), y + r); c.lineTo(X(d) - r, y); c.fill(); if (late) text(c, `${late} late`, X(t + L) + 6, y, fs * 0.85, RED, { align: "left" });
          });
          const bad = F.late.filter(Boolean).length, passes = m >= 0, ky = y0 + n * row + fs * 1.4, keys = [[GOLD, "wanted"], [VIOLET, "waits for a buffer"], [CYAN, "read, or waits for the port"]]; let kx = x0; for (const [col, s] of keys) { c.fillStyle = col; dot(c, kx + 4, ky, 4); text(c, s, kx + 13, ky, fs * 0.86, rgba(INK, 0.8), { align: "left" }); kx += 13 + s.length * fs * (big ? 0.47 : 0.43) + fs * 1.1; }
          text(c, `local test: ${m === Infinity ? "nothing to compare" : `least margin ${String(m).replace("-", "−")}`}, ${passes ? "passed" : "failed"}`, x0, ky + fs * 1.7, fs * 0.95, passes ? GREEN : RED, { align: "left" }); text(c, `whole plan: ${bad ? `${bad} tile${bad > 1 ? "s" : ""} late` : "nothing late"}`, w * 0.95, ky + fs * 1.7, fs * 0.95, bad ? RED : GREEN, { align: "right" });
          ui.read(`${passes ? "The local test passes" : "The local test fails"} and ${bad ? `${bad} of ${n} tiles are late` : "every tile is in time"}. This stream needs ${fix.B} buffer${fix.B > 1 ? "s" : ""}${fix.lead ? ` and a start ${fix.lead} cycle${fix.lead > 1 ? "s" : ""} earlier` : ""}`);
        },
      };
    },
  });
}
