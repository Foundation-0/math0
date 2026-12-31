/* Post 6. Cheapest route from S to T through three layers of three states. Glue a layer into one state and keep the
   cheapest arrow, or take its states out and keep the cheapest way through. The number at each state is its height,
   the least cost from S. No arrow climbs by more than its cost, so the height of T is a lower bound on every route. */
{
  const ARROWS = [[0, 1, 1], [0, 2, 2], [0, 3, 4], [1, 4, 9], [1, 5, 6], [2, 4, 9], [2, 5, 9], [2, 6, 2], [3, 5, 6], [3, 6, 5], [4, 7, 6], [4, 8, 2], [5, 7, 8], [5, 8, 2], [5, 9, 9], [6, 8, 9], [6, 9, 9], [7, 10, 5], [8, 10, 2], [9, 10, 1]];
  const LAYERS = { a: [1, 2, 3], b: [4, 5, 6], c: [7, 8, 9] }, keep = (E, u, v, w) => { const k = `${u}-${v}`; if (!E.has(k) || E.get(k)[2] > w) E.set(k, [u, v, w]); };
  /** The smaller graph: its arrows, the state each old state went to (null if taken out), and every height. */
  const shrink = (how, on) => {
    const to = Array.from({ length: 11 }, (_, i) => i); let E = new Map(); ARROWS.forEach((e) => keep(E, ...e));
    for (const k of Object.keys(LAYERS)) if (on[k]) {
      if (how === "glue") { LAYERS[k].forEach((v) => { to[v] = LAYERS[k][1]; }); const F = new Map(); E.forEach(([u, v, w]) => keep(F, to[u], to[v], w)); E = F; }
      else LAYERS[k].forEach((x) => { const all = [...E.values()], F = new Map(); all.filter(([u, v]) => u !== x && v !== x).forEach((e) => keep(F, ...e)); all.filter((e) => e[1] === x).forEach(([u, , p]) => all.filter((e) => e[0] === x).forEach(([, v, q]) => keep(F, u, v, p + q))); E = F; to[x] = null; });
    }
    const high = Array(11).fill(null); high[0] = 0; const arrows = [...E.values()];
    for (let i = 0; i < 11; i++) arrows.forEach(([u, v, w]) => { if (high[u] !== null && (high[v] === null || high[u] + w < high[v])) high[v] = high[u] + w; });
    const route = []; for (let v = 10; v !== 0;) { const e = arrows.find(([u, x, w]) => x === v && high[u] !== null && high[u] + w === high[v]); route.push(e); v = e[0]; }
    return { arrows, to, high, route };
  };

  M0H.figure("quotient-lp-bridge", {
    shape: [1.85, 0.86],
    controls: {
      how: { type: "choice", label: "What to do", options: [["glue", "Glue"], ["out", "Take out"]], value: "glue" },
      a: { type: "toggle", label: "Layer 1", value: false }, b: { type: "toggle", label: "Layer 2", value: true }, c: { type: "toggle", label: "Layer 3", value: false },
    },
    data: { ARROWS, LAYERS, shrink },
    make(ui) {
      "use strict";
      const { INK, GOLD, CYAN, VIOLET, RED, GREEN, rgba, near, line, dot, ring, box, text } = M0H, KEYS = ["a", "b", "c"];
      let G, at = [], over = -1, bands = null; const load = () => { G = shrink(ui.v.how, ui.v); }; load();
      const flip = (i) => { ui.set(KEYS[i], !ui.v[KEYS[i]]); load(); ui.settle(); };
      const find = (x, y) => (bands && y >= bands[2] && y <= bands[3] ? [0, 1, 2].findIndex((i) => Math.abs(x - bands[0][i]) < bands[1]) : -1);
      return {
        change() { load(); ui.settle(); },
        hover(x, y) { over = x === null ? -1 : find(x, y); return over >= 0; },
        tap(x, y) { const i = find(x, y); if (i >= 0) flip(i); },
        key(k) { if (k === "ArrowRight" || k === "ArrowDown") over = (over + 1) % 3; else if (k === "ArrowLeft" || k === "ArrowUp") over = (Math.max(over, 0) + 2) % 3; else if ((k === "Enter" || k === " ") && over >= 0) flip(over); else return false; return true; },
        frame(c, w, h, t, dt) {
          const wide = w > 620, fs = M0H.clamp(w / 50, 13, 16), r = wide ? 16 : 13, X = [0.07, 0.29, 0.5, 0.71, 0.93].map((v) => v * w), top = h * (wide ? 0.13 : 0.1), mid = h * (wide ? 0.43 : 0.4), dy = h * (wide ? 0.27 : 0.25), glue = ui.v.how === "glue";
          const home = (v) => (v === 0 ? [X[0], mid] : v === 10 ? [X[4], mid] : [X[1 + Math.floor((v - 1) / 3)], mid + dy * (((v - 1) % 3) - 1)]);
          bands = [X.slice(1, 4), w * 0.075, top - fs * 1.4, mid + dy + r * 1.7];
          KEYS.forEach((k, i) => {
            const on = ui.v[k]; c.fillStyle = on ? rgba(glue ? GOLD : CYAN, 0.08) : "rgba(170,165,255,.04)"; box(c, X[i + 1] - w * 0.055, bands[2], w * 0.11, bands[3] - bands[2], 12); c.fill();
            c.lineWidth = over === i ? 1.8 : 1; c.strokeStyle = over === i ? INK : on ? rgba(glue ? GOLD : CYAN, 0.6) : "rgba(220,214,255,.16)"; c.stroke();
          });
          for (let v = 0; v < 11; v++) { const goal = home(G.to[v] === null ? v : G.to[v]); at[v] = at[v] ? at[v].map((x, i) => near(x, goal[i], dt)) : goal; }
          const best = new Set(G.route.map(([u, v]) => `${u}-${v}`)), labels = [];
          [...G.arrows].sort((p, q) => best.has(`${p[0]}-${p[1]}`) - best.has(`${q[0]}-${q[1]}`)).forEach(([u, v, cost]) => {
            const on = best.has(`${u}-${v}`), [p, q] = [at[u], at[v]], len = Math.hypot(q[0] - p[0], q[1] - p[1]) || 1, e = [(q[0] - p[0]) / len, (q[1] - p[1]) / len], far = X.findIndex((x) => Math.abs(x - home(v)[0]) < 1) - X.findIndex((x) => Math.abs(x - home(u)[0]) < 1) > 1;
            const bow = far && Math.abs(p[1] - q[1]) < 4 ? dy * 0.42 : 0, b = [q[0] - e[0] * (r + 3), q[1] - e[1] * (r + 3)], ctl = [(p[0] + q[0]) / 2, (p[1] + q[1]) / 2 - bow * 2];
            c.lineWidth = on ? 2.8 : 1.1; c.strokeStyle = on ? GOLD : "rgba(200,195,255,.42)"; c.beginPath(); c.moveTo(p[0] + e[0] * r, p[1] + e[1] * r); c.quadraticCurveTo(ctl[0], ctl[1], b[0], b[1]); c.stroke();
            const f = bow ? Math.atan2(b[1] - ctl[1], b[0] - ctl[0]) : Math.atan2(e[1], e[0]); c.fillStyle = on ? GOLD : "rgba(200,195,255,.6)"; c.beginPath(); c.moveTo(b[0], b[1]); c.lineTo(b[0] - 8 * Math.cos(f - 0.42), b[1] - 8 * Math.sin(f - 0.42)); c.lineTo(b[0] - 8 * Math.cos(f + 0.42), b[1] - 8 * Math.sin(f + 0.42)); c.closePath(); c.fill();
            const z = bow ? 0.5 : !far ? 0.36 : Math.abs(p[1] - q[1]) > 1.5 * dy ? 0.2 : 0.3, k = (i) => (1 - z) ** 2 * p[i] + 2 * z * (1 - z) * ctl[i] + z * z * q[i]; labels.push([k(0), k(1), cost, on]);
          });
          labels.forEach(([x, y, cost, on]) => { if (!wide && labels.length > 14 && !on) return; c.fillStyle = "rgba(7,6,15,.85)"; dot(c, x, y, fs * 0.62); text(c, String(cost), x, y + 0.5, fs * 0.88, on ? GOLD : rgba(INK, 0.8)); });
          for (let v = 0; v < 11; v++) {
            const [x, y] = at[v]; if (G.to[v] === null) { c.lineWidth = 1; c.strokeStyle = rgba(INK, 0.25); ring(c, x, y, 5); continue; }
            if (G.to[v] !== v) continue;
            const blob = glue && v % 3 === 2 && v < 10 && ui.v[KEYS[Math.floor((v - 1) / 3)]]; c.fillStyle = "#07060f"; dot(c, x, y, r + 2); c.fillStyle = v === 0 || v === 10 ? CYAN : blob ? GOLD : VIOLET; dot(c, x, y, r);
            text(c, v === 0 ? "S" : v === 10 ? "T" : String(G.high[v]), x, y + 1, fs, "#07060f"); if (v === 10) text(c, String(G.high[v]), x, y + r + fs, fs * 1.05, CYAN);
          }
          for (let i = 0; i < 3; i++) text(c, `layer ${i + 1}`, X[i + 1], bands[2] + fs * 0.75, fs * 0.8, rgba(INK, 0.6));

          // the true answer against the answer of the smaller graph
          const bx = w * (wide ? 0.2 : 0.16), bw = w * (wide ? 0.64 : 0.7), by = h * (wide ? 0.87 : 0.85), U = (v) => bx + (bw * v) / 12, now = G.high[10], bh = h * 0.035;
          [["true", 11, rgba(INK, 0.45)], [glue ? "glued" : "taken out", now, now === 11 ? GREEN : RED]].forEach(([s, v, hue], i) => {
            const y = by + i * bh * 2.1; text(c, s, bx - 8, y, fs * 0.9, rgba(INK, 0.8), { align: "right" }); c.fillStyle = hue; box(c, bx, y - bh / 2, U((at[i ? "now" : "true"] = near(at[i ? "now" : "true"], v, dt))) - bx, bh, 3); c.fill(); text(c, String(v), U(v) + 9, y, fs, INK, { align: "left" });
          });
          const n = KEYS.filter((k) => ui.v[k]).length, which = n === 1 ? `layer ${KEYS.findIndex((k) => ui.v[k]) + 1}` : n === 2 ? `layers ${KEYS.map((k, i) => (ui.v[k] ? i + 1 : 0)).filter(Boolean).join(" and ")}` : "all three layers";
          ui.read(!n ? "Nothing changed: the cheapest route costs 11" : glue ? `Gluing ${which} gives ${now}. ${now === 11 ? "Nothing is lost here" : `Every real route costs at least ${now}, and the cheapest costs 11`}` : `With ${which} taken out the cheapest route still costs ${now}, over ${G.arrows.length} arrow${G.arrows.length === 1 ? "" : "s"}`);
        },
      };
    },
  });
}
