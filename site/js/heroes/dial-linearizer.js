/* Post 5. Sixteen tiles copied through a few buffers, with one read and one write issued per cycle at most. A lane is a
   buffer, a cyan bar a read under way and a gold bar a write. The strip below is the program, issued strictly from left
   to right. Sorting the best timetable by its start times gives an ordinary program that runs as fast, provided each
   transfer can be waited for by itself. With full fences every wait is for everything before it. */
{
  const N = 16, WRITE = 1;
  /** Reads and writes of n tiles in groups of U: all the reads of a group and then all its writes. */
  const groups = (n, U) => { const out = []; for (let g = 0; g < n; g += U) for (const d of [0, 1]) for (let i = g; i < Math.min(n, g + U); i++) out.push([i, d]); return out; };
  /** The earliest start of each read when nothing holds the order fixed, one port each way. */
  const free = (i, B, h) => (B >= h ? i : h * Math.floor(i / B) + (i % B));
  const sorted = (n, B, a, b) => { const ev = []; for (let i = 0; i < n; i++) { const r = free(i, B, a + b); ev.push([r, 1, i, 0], [r + a, 0, i, WRITE]); } return ev.sort((x, y) => x[0] - y[0] || x[1] - y[1] || x[2] - y[2]).map((e) => [e[2], e[3]]); };
  const order = (how, n, B, a, b) => (how === "simple" ? groups(n, 1) : how === "batched" ? groups(n, B) : sorted(n, B, a, b));
  /** The fewest fences that separate every pair of transfers of which one waits for the other. */
  const fences = (prog, B) => {
    const at = new Map(prog.map(([i, d], k) => [2 * i + d, k])), deps = [], cut = []; for (const [i, d] of prog) { if (!d) deps.push([at.get(2 * i), at.get(2 * i + 1)]); else if (at.has(2 * (i + B))) deps.push([at.get(2 * i + 1), at.get(2 * (i + B))]); }
    deps.sort((x, y) => x[1] - y[1]).forEach(([u, v]) => { if (!cut.length || cut.at(-1) < u) cut.push(v - 1); }); return new Set(cut);
  };
  /** Issue the program strictly in order, each transfer as early as it may go. */
  const run = (prog, B, a, b, fenced) => {
    const cut = fenced ? fences(prog, B) : new Set(), r = [], w = [], last = [-1, -1], stops = []; let head = 0, end = 0;
    prog.forEach(([i, d], k) => { let t = Math.max(head, last[d] + 1); if (!fenced) t = Math.max(t, d ? r[i] + a : i >= B ? w[i - B] + b : 0); last[d] = t; (d ? w : r)[i] = t; end = Math.max(end, t + (d ? b : a)); head = t; if (cut.has(k)) { head = end; stops.push([k, end]); } });
    return { r, w, T: end, stops };
  };

  M0H.figure("dial-linearizer", {
    shape: [1.8, 0.9],
    controls: {
      how: { type: "choice", label: "Order", options: [["simple", "One tile at a time"], ["batched", "Batches"], ["retimed", "Sorted by start time"]], value: "retimed" },
      wait: { type: "choice", label: "Waiting", options: [["each", "Wait for one transfer"], ["fence", "Wait for all (fences)"]], value: "each" },
      B: { type: "range", label: "Buffers", min: 1, max: 8, step: 1, value: 4 },
      a: { type: "range", label: "Read time", min: 1, max: 8, step: 1, value: 4 },
    },
    data: { N, groups, order, fences, run, free },
    make(ui) {
      "use strict";
      const { INK, GOLD, CYAN, RED, rgba, line, box, text, clamp, num } = M0H, HOWS = ["simple", "batched", "retimed"], NAME = { simple: "one at a time", batched: "batches", retimed: "sorted" };
      return {
        moves: true, still: 2,
        change() {},
        frame(c, w, h, t) {
          const { how, wait, B, a } = ui.v, b = 1, fenced = wait === "fence", all = Object.fromEntries(HOWS.map((k) => [k, run(order(k, N, B, a, b), B, a, b, fenced)])), me = all[how], prog = order(how, N, B, a, b), slow = run(groups(N, 1), B, a, b, false).T, most = Math.max(...HOWS.map((k) => all[k].T), slow);
          const big = w > 620, fs = clamp(w / 48, 12.5, 16), L = w * (big ? 0.1 : 0.13), S = w * 0.96 - L, X = (v) => L + (v / most) * S, top = h * 0.09, lane = (h * (big ? 0.42 : 0.4)) / B, u = S / most;
          text(c, "buffer", w * 0.02, h * 0.045, fs * 0.88, rgba(INK, 0.7), { align: "left", italic: true }); text(c, "cycles from the start", X(most), h * 0.045, fs * 0.88, rgba(INK, 0.7), { align: "right", italic: true });
          for (let k = 0; k < B; k++) { c.fillStyle = rgba(INK, k % 2 ? 0.03 : 0.055); c.fillRect(L, top + k * lane, S, lane); text(c, String(k), L - fs * 0.8, top + (k + 0.5) * lane, fs * 0.9, rgba(INK, 0.75)); }
          const now = ((t * 9) % (me.T + 14)), bar = (from, to, k, col, s) => { const y = top + k * lane + lane * 0.16, on = now >= from && now < to; box(c, X(from) + 0.8, y, (to - from) * u - 1.6, lane * 0.68, 3); c.fillStyle = rgba(col, on ? 0.95 : 0.55); c.fill(); if (s && (to - from) * u > fs * 0.95) text(c, s, X((from + to) / 2), y + lane * 0.35, Math.min(fs * 0.8, lane * 0.6), "#07060f"); };
          for (let i = 0; i < N; i++) { const k = i % B; c.fillStyle = rgba(INK, 0.16); c.fillRect(X(me.r[i] + a), top + (k + 0.44) * lane, (me.w[i] - me.r[i] - a) * u, lane * 0.12); bar(me.r[i], me.r[i] + a, k, CYAN, String(i + 1)); bar(me.w[i], me.w[i] + b, k, GOLD, ""); }
          c.lineWidth = 1.4; c.strokeStyle = rgba(RED, 0.75); c.setLineDash([3, 4]); me.stops.forEach(([, at]) => line(c, [X(at), top], [X(at), top + B * lane])); c.setLineDash([]);
          c.lineWidth = 2; c.strokeStyle = GOLD; line(c, [X(me.T), top - 4], [X(me.T), top + B * lane + 4]); if (now < me.T) { c.lineWidth = 1; c.strokeStyle = rgba(INK, 0.6); line(c, [X(now), top], [X(now), top + B * lane]); }
          text(c, String(me.T), X(me.T), top + B * lane + fs, fs, GOLD);
          // the program itself, always issued from left to right
          const py = top + B * lane + fs * 3, s = S / prog.length, stop = new Set(me.stops.map(([k]) => k));
          text(c, "the program, issued from left to right", L, py - fs * 0.75, fs * 0.88, rgba(INK, 0.7), { align: "left", italic: true });
          prog.forEach(([i, d], k) => { box(c, L + k * s + 0.8, py, s - 1.6, fs * 1.5, 3); c.fillStyle = rgba(d ? GOLD : CYAN, 0.6); c.fill(); if (s > 15) text(c, String(i + 1), L + (k + 0.5) * s, py + fs * 0.78, Math.min(fs * 0.8, s * 0.62), "#07060f"); if (stop.has(k)) { c.fillStyle = RED; c.fillRect(L + (k + 1) * s - 1.2, py - 3, 2.4, fs * 1.5 + 6); } });
          // the three orders side by side
          const cy = py + fs * 3.1, ch = Math.min((h * 0.985 - cy) / 3, fs * 2.4), nx = L + S * (big ? 0.16 : 0.27), nw = S * (big ? 0.76 : 0.6);
          HOWS.forEach((k, j) => { const y = cy + j * ch, on = k === how; text(c, NAME[k], nx - 8, y + ch * 0.42, fs * 0.92, on ? INK : rgba(INK, 0.65), { align: "right" }); c.fillStyle = on ? rgba(GOLD, 0.8) : rgba(INK, 0.25); c.fillRect(nx, y + ch * 0.12, (all[k].T / most) * nw, ch * 0.6); text(c, String(all[k].T), nx + (all[k].T / most) * nw + 6, y + ch * 0.42, fs * 0.92, on ? GOLD : rgba(INK, 0.7), { align: "left" }); });
          const n = me.stops.length;
          ui.read(`${num(me.T)} cycles${fenced ? ` with ${n} fence${n === 1 ? "" : "s"}` : ", waiting for single transfers"}. One tile at a time takes ${slow}, so this is ${(slow / me.T).toFixed(2)} times as fast`);
        },
      };
    },
  });
}
