/* Post 2. One fibre of Theorem 1 or 2, built by hand. The subsets of the base points are drawn in rows by size.
   A set the reader adds brings with it every union the rules force: with the other members, and with the two
   3-sets. The bars weigh the result: the weighted counts against the constant times the number of members. */
M0H.figure("fibre-weigh", {
  shape: [1.6, 0.76],
  controls: {
    pair: { type: "choice", label: "The two 3-sets", options: [["124", "{1,2,3} and {1,2,4}"], ["145", "{1,2,3} and {1,4,5}"]], value: "124" },
    fibre: { type: "choice", label: "Start from", options: [["start", "∅ alone"], ["a", "Tight fibre A"], ["b", "Tight fibre B"], ["c", "Tight fibre C"]], value: "start" },
  },
  data: {
    CASES: {
      124: { d: 4, sets: [7, 11], w: [31, 31, 24, 24], c: 54, start: [0], a: [0, 1, 2, 8], b: [0, 1, 2, 4], e: [0, 4, 8] },
      145: { d: 5, sets: [7, 25], w: [41, 25, 25, 25, 25], c: 69, start: [0], a: [0, 1, 6], b: [0, 1, 24], e: [0, 2, 4, 8, 16] },
    },
    /** The smallest family that contains `from` and is closed under unions and under adding either 3-set. */
    close(from, sets) {
      const G = new Set(from), todo = [...G];
      while (todo.length) {
        const x = todo.pop();
        for (const y of [...G, ...sets]) if (!G.has(x | y)) { G.add(x | y); todo.push(x | y); }
      }
      return G;
    },
    /** Weighted counts, one for each point, and what they have to reach. */
    weigh(G, { d, w, c }) {
      const f = [...Array(d).keys()].map((i) => [...G].filter((m) => m & (1 << i)).length), left = f.map((n, i) => n * w[i]);
      return { f, left, sum: left.reduce((a, b) => a + b, 0), need: c * G.size };
    },
  },
  make(ui) {
    "use strict";
    const { INK, GOLD, CYAN, VIOLET, RED, GREEN, rgba, line, dot, ring, box, text } = M0H, HUES = [GOLD, CYAN, VIOLET, RED, GREEN], D = M0H.figures["fibre-weigh"].data;
    let K, chosen, G, spots = [], over = -1, at = 0, note = "", shown = [], keys = false;
    const name = (m) => (m ? [1, 2, 3, 4, 5].filter((x) => m & (1 << (x - 1))).join("") : "∅");
    const load = () => { K = D.CASES[ui.v.pair]; chosen = new Set(K[{ start: "start", a: "a", b: "b", c: "e" }[ui.v.fibre || "start"]]); G = D.close(chosen, K.sets); note = ""; shown = []; at = 0; };
    const find = (x, y) => spots.findIndex((p) => p && Math.hypot(p[0] - x, p[1] - y) < p[2] * 1.35);
    const toggle = (m) => {
      note = "";
      if (!chosen.has(m) && G.has(m)) {   // already there by force: say which union put it there
        const from = [...G].find((x) => x !== m && [...G, ...K.sets].some((y) => y !== m && (x | y) === m)), by = [...G, ...K.sets].find((y) => y !== m && (from | y) === m);
        note = `${name(m)} is forced: it is ${name(from)} ∪ ${name(by)}. `;
      } else {
        const next = new Set(chosen);
        if (!next.delete(m)) next.add(m);
        if (!next.size) { note = "A fibre has at least one member. "; return; }
        chosen = next; G = D.close(chosen, K.sets);
      }
      ui.set("fibre", null); ui.settle();
    };
    load();
    // the subsets by size, so that every row is one size
    const rows = () => Array.from({ length: K.d + 1 }, (_, s) => [...Array(1 << K.d).keys()].filter((m) => name(m) === "∅" ? s === 0 : name(m).length === s).sort((a, b) => (name(a) < name(b) ? -1 : 1)));

    return {
      change(k) { if (k === "pair") ui.set("fibre", ui.v.fibre || "start"); load(); ui.settle(); },
      hover(x, y) { over = x === null ? -1 : find(x, y); return over >= 0; },
      tap(x, y) { const m = find(x, y); keys = false; if (m >= 0) toggle((at = m)); },
      key(k) {
        const all = rows(), r = all.findIndex((q) => q.includes(at)), i = all[r].indexOf(at), go = (q, j) => { at = q[Math.max(0, Math.min(q.length - 1, j))]; };
        keys = true;
        if (k === "ArrowLeft") go(all[r], i - 1); else if (k === "ArrowRight") go(all[r], i + 1);
        else if (k === "ArrowUp" && r < K.d) go(all[r + 1], Math.round((i * all[r + 1].length) / all[r].length)); else if (k === "ArrowDown" && r) go(all[r - 1], Math.floor((i * all[r - 1].length) / all[r].length));
        else if (k === "Enter" || k === " ") toggle(at); else return ["ArrowUp", "ArrowDown"].includes(k);
        return true;
      },
      frame(c, w, h, t, dt) {
        const wide = w > 620, all = rows(), aw = wide ? w * 0.68 : w, ah = wide ? h : h * 0.62, most = Math.max(...all.map((r) => r.length));
        const r = Math.min((aw * 0.94) / most / 2.5, ah * 0.052), P = [];
        all.forEach((row, s) => row.forEach((m, i) => { P[m] = [aw / 2 + ((i - (row.length - 1) / 2) * aw * 0.94) / Math.max(most * 0.86, row.length), ah * 0.92 - (s * ah * 0.82) / K.d, r]; }));
        spots = P;
        for (let m = 0; m < P.length; m++) for (let i = 0; i < K.d; i++) if (!(m & (1 << i))) {
          const q = m | (1 << i), lit = G.has(m) && G.has(q);
          c.lineWidth = lit ? 2 : 1; c.strokeStyle = rgba(HUES[i], lit ? 0.75 : K.d === 5 ? 0.13 : 0.2); line(c, P[m], P[q]);
        }
        P.forEach(([x, y], m) => {
          const inG = G.has(m), mine = chosen.has(m);
          c.fillStyle = "#07060f"; dot(c, x, y, r + 1.5);
          c.fillStyle = mine ? INK : inG ? "rgba(245,241,232,.2)" : "rgba(7,6,15,.9)"; dot(c, x, y, r);
          c.lineWidth = inG ? 1.8 : 1; c.strokeStyle = inG ? INK : m === over ? "rgba(245,241,232,.8)" : "rgba(245,241,232,.28)"; ring(c, x, y, r);
          if (keys && m === at) { c.lineWidth = 2; c.strokeStyle = GOLD; ring(c, x, y, r + 4.5); }
          text(c, name(m), x, y + 0.5, r * (name(m).length > 3 ? 0.68 : 0.88), mine ? "#07060f" : inG ? INK : "rgba(245,241,232,.55)");
        });

        // the two sides of the inequality, on one scale
        const { f, left, sum, need } = D.weigh(G, K), bx = wide ? w * 0.735 : w * 0.16, bw = wide ? w * 0.085 : w * 0.26, y0 = wide ? h * 0.86 : h * 0.95, bh = wide ? h * 0.66 : h * 0.27, small = M0H.clamp(w / 58, 12, 15);
        shown = [...left, need].map((v, i) => M0H.near(shown[i], v, dt)); const top = Math.max(shown.slice(0, K.d).reduce((a, b) => a + b, 0), shown[K.d]) * 1.02, u = bh / top;
        let y = y0;
        left.forEach((v, i) => {
          const g = shown[i] * u;
          c.fillStyle = rgba(HUES[i], 0.85); box(c, bx, y - g + 1, bw, Math.max(0, g - 2), 3); c.fill();
          if (g > small * 1.2) text(c, `${K.w[i]} × ${f[i]}`, bx + bw / 2, y - g / 2 + 0.5, small, "#07060f");
          text(c, String(i + 1), bx - small, y - g / 2, small, HUES[i]);
          y -= g;
        });
        const x2 = bx + bw * 1.5, tight = sum === need, g2 = shown[K.d] * u;
        c.fillStyle = "rgba(245,241,232,.22)"; box(c, x2, y0 - g2 + 1, bw, g2 - 2, 3); c.fill(); c.lineWidth = 1.2; c.strokeStyle = "rgba(245,241,232,.6)"; c.stroke();
        text(c, `${K.c} × ${G.size}`, x2 + bw / 2, y0 - g2 / 2, small, INK);
        c.setLineDash([4, 5]); c.lineWidth = 1.4; c.strokeStyle = tight ? GREEN : INK; line(c, [bx - 4, y0 - g2], [x2 + bw + 4, y0 - g2]); c.setLineDash([]);
        text(c, String(sum), bx + bw / 2, y0 + small, small * 1.1, INK); text(c, String(need), x2 + bw / 2, y0 + small, small * 1.1, INK);
        text(c, tight ? "tight" : `${sum - need} to spare`, (bx + x2 + bw) / 2, y0 - bh - small * 1.2, small * 1.15, tight ? GREEN : INK, { italic: true });
        ui.read(`${note}${G.size} members, counts (${f.join(", ")}): ${sum} ${tight ? "=" : ">"} ${need}${tight ? ", a tight fibre" : ""}`);
      },
    };
  },
});
