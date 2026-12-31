/* Post 5. Marionettes as a score. Three hands A, B and C each hold three dancers, and time runs to the right. The hand of
   B is moved by h hours. Free strings only pull; a string that was taut under glass also pushes. The table of costs is
   the last family that fits everything the piece describes: (4, 1, z, 1, z, 5). On the right, all twenty tables that fit
   the movements, and those left when more is written down. */
{
  const ARMS = (x, y, z, u, v) => [[0, 1, 0], [1, 2, 1], [2, 3, 3], [4, 5, 0], [5, 6, 1], [6, 7, y], [8, 9, 0], [9, 10, u], [10, 11, v], [1, 5, 1], [2, 6, 3], [3, 7, x], [5, 9, 1], [6, 10, y], [7, 11, z]];
  const TABLES = []; for (let z = 1; z <= 4; z++) for (let u = 1; u <= z; u++) for (let v = 1; u + v <= z + 1; v++) TABLES.push([4, 1, z, u, v, 5]);
  /** The least pose (or, for a hand let down, the greatest) in which every string is obeyed. Nodes 0, 4, 8 are the hands. */
  const pose = (tab, h, frozen) => {
    const [x, y, z, u, v, w] = tab, arms = ARMS(x, y, z, u, v);
    const free = (k) => { const t = [0, 0, 1, 4, 2 + k, 0, 0, 0, w]; t[5] = Math.max(1, t[4]); t[6] = Math.max(4, t[5] + 1); t[7] = Math.max(4 + x, t[6] + y); t[9] = Math.max(w, t[5] + 1); t[10] = Math.max(t[9] + u, t[6] + y); t[11] = Math.max(t[10] + v, t[7] + z); return t; };
    if (!frozen) return free(h);
    const rest = free(0), t = [...rest], all = [...arms, ...arms.filter(([i, j, k]) => rest[j] === rest[i] + k).map(([i, j, k]) => [j, i, -k])]; t[4] += h;
    for (let n = 0; n < 14; n++) for (const [i, j, k] of all) { if (h >= 0) t[j] = Math.max(t[j], t[i] + k); else t[i] = Math.min(t[i], t[j] - k); }
    return t;
  };
  const LEFT = { moves: () => true, second: ([, , , u]) => u === 1, third: ([, , z, u, v]) => u === 1 && u + v === 1 + z };

  M0H.figure("glass-stage", {
    shape: [1.75, 0.92],
    controls: {
      h: { type: "range", label: "Hand B moved by", min: -2, max: 6, step: 1, value: 2, show: (v) => (v > 0 ? `+${v}` : String(v).replace("-", "−")) },
      frozen: { type: "toggle", label: "Under glass", value: false },
      z: { type: "range", label: "Cost z", min: 1, max: 4, step: 1, value: 2 },
      watch: { type: "choice", label: "Written down", options: [["moves", "Who moves"], ["second", "+ B₂ touches C₂"], ["third", "+ C₂ touches C₃"], ["level", "+ hour of C₃"]], value: "moves" },
    },
    data: { TABLES, ARMS, pose, LEFT },
    make(ui) {
      "use strict";
      const { INK, GOLD, CYAN, VIOLET, rgba, line, dot, ring, box, text, clamp } = M0H, NAME = ["", "A₁", "A₂", "A₃", "", "B₁", "B₂", "B₃", "", "C₁", "C₂", "C₃"], HUE = [CYAN, GOLD, VIOLET];
      return {
        frame(c, w, h) {
          const { z, frozen, watch } = ui.v, tab = [4, 1, z, 1, z, 5], rest = pose(tab, 0, false), now = pose(tab, ui.v.h, frozen), dur = [0, 1, 3, 4, 0, 1, 1, z, 0, 1, z, 1], big = w > 620, fs = clamp(w / 48, 12.5, 16), L = w * (big ? 0.05 : 0.08), S = w * (big ? 0.62 : 0.88), X = (t) => L + ((t + 1.5) / 20.5) * S, top = h * 0.1, gap = h * (big ? 0.27 : 0.16), bh = Math.min(30, gap * 0.36), Y = (i) => top + Math.floor(i / 4) * gap + bh;
          for (let t = 0; t <= 18; t += 3) { c.lineWidth = 1; c.strokeStyle = rgba(INK, 0.09); line(c, [X(t), top], [X(t), top + gap * 2 + bh * 2.2]); text(c, String(t), X(t), top + gap * 2 + bh * 2.2 + fs * 0.8, fs * 0.8, rgba(INK, 0.6)); }
          for (const [i, j, k] of ARMS(...tab)) { if (i % 4 === 0) continue; const taut = now[j] === now[i] + k, a = [X(now[i] + dur[i]), Y(i) + bh / 2], b = [X(now[j]), Y(j) + bh / 2]; c.lineWidth = taut ? 2.4 : 1; c.setLineDash(taut ? [] : [3, 5]); c.strokeStyle = taut ? INK : rgba(INK, 0.35); line(c, a, b); } c.setLineDash([]);
          for (let i = 0; i < 12; i++) {
            const hue = HUE[Math.floor(i / 4)], y = Y(i);
            if (i % 4 === 0) { c.fillStyle = now[i] !== rest[i] ? INK : hue; const x = X(now[i]) - 5; c.beginPath(); c.moveTo(x, y + bh / 2); c.lineTo(x - 9, y + bh / 2 - 7); c.lineTo(x - 9, y + bh / 2 + 7); c.fill(); continue; }
            if (now[i] !== rest[i]) { c.lineWidth = 1; c.setLineDash([3, 3]); c.strokeStyle = rgba(hue, 0.6); c.strokeRect(X(rest[i]), y, X(dur[i]) - X(0), bh); c.setLineDash([]); }
            box(c, X(now[i]) + 1, y, X(dur[i]) - X(0) - 2, bh, 4); c.fillStyle = rgba(hue, now[i] !== rest[i] ? 0.9 : 0.42); c.fill(); text(c, NAME[i], X(now[i] + dur[i] / 2), y + bh / 2 + 1, Math.min(fs, (X(1) - X(0)) * 0.8), now[i] !== rest[i] ? "#07060f" : INK);
          }
          text(c, "hour", X(9), top + gap * 2 + bh * 2.2 + fs * 2, fs * 0.9, rgba(INK, 0.7), { italic: true });
          // the twenty tables, a triangle for each z
          const keep = (t) => (watch === "level" ? LEFT.third(t) && t[2] === z : LEFT[watch](t)), n = TABLES.filter(keep).length, qx = big ? w * 0.72 : w * 0.1, qw = big ? w * 0.25 : w * 0.8, qy = big ? h * 0.13 : h * 0.68, step = big ? Math.min(qw / 5.5, h * 0.044) : Math.min(qw / 19, h * 0.045); let ox = qx, oy = qy;
          text(c, "tables of costs that still fit", big ? qx : w / 2, qy - fs * 1.1, fs * 0.92, rgba(INK, 0.8), { italic: true, align: big ? "left" : "center" });
          for (let k = 1; k <= 4; k++) { text(c, `z = ${k}`, ox, oy + step * 0.4, fs * 0.82, rgba(INK, 0.7), { align: "left" }); for (const t of TABLES) if (t[2] === k) { const x = ox + (big ? fs * 3.4 : step * 0.4) + (t[3] - 1) * step, y = oy + (big ? step * 0.4 : step * 1.6) + (t[4] - 1) * step; c.fillStyle = keep(t) ? GOLD : rgba(INK, 0.15); dot(c, x, y, step * 0.32); if (k === z && t[3] === 1 && t[4] === k) { c.lineWidth = 1.5; c.strokeStyle = INK; ring(c, x, y, step * 0.46); } } if (big) oy += (k + 0.9) * step; else ox += (k + 1.7) * step; }
          const moved = [1, 2, 3, 5, 6, 7, 9, 10, 11].filter((i) => now[i] !== rest[i]).map((i) => NAME[i]), v = ui.v.h;
          ui.read(`${v ? `Hand B ${v > 0 ? "later" : "earlier"} by ${Math.abs(v)}, ${frozen ? "under glass" : "strings free"}: ${moved.length === 9 ? "everyone moves" : `${moved.join(", ")} move${moved.length === 1 ? "s" : ""}`}` : "At rest"}. ${n} table${n > 1 ? "s" : ""} of costs still fit${n > 1 ? "" : "s"}`);
        },
      };
    },
  });
}
