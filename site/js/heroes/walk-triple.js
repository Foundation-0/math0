/* Post 1. Three points and the colours of their three pairs, where a colour is the length of a shortest walk
   (0: no walk of length k-1 or less). Left, the walks are joined end to end and a point walks round them. Right,
   every triple of colours, with the ones that cannot occur at odd girth 2k+1 struck out. There are two reasons:
   the three walks close up into an odd walk shorter than 2k+1, or two of them join into a walk that is shorter
   than the third colour claims. */
{
  /** Can the colours T of three pairs occur at odd girth 2k+1? If not, why. */
  const verdict = (k, T) => {
    const sum = T[0] + T[1] + T[2];
    if (T.every((x) => x > 0) && sum % 2 === 1 && sum < 2 * k + 1) return { bad: true, loop: sum };
    for (const i of [2, 1, 0]) {
      const [a, b] = T.filter((_, j) => j !== i);
      if (a && b && a + b < k && (T[i] === 0 || T[i] > a + b)) return { bad: true, pair: i, walk: a + b };
    }
    return { bad: false };
  };
  const triples = (k) => {
    const all = [];
    for (let a = 0; a < k; a++) for (let b = a; b < k; b++) for (let d = b; d < k; d++) all.push([a, b, d]);
    return all;
  };

  M0H.figure("walk-triple", {
    shape: [1.75, 0.74],
    controls: {
      k: { type: "choice", label: "Case", options: [["3", "k = 3"], ["4", "k = 4"], ["5", "k = 5"]], value: "5" },
      triple: { type: "choice", label: "Triple of colours", options: [["333", "3, 3, 3"], ["144", "1, 4, 4"], ["114", "1, 1, 4"], ["334", "3, 3, 4"]], value: "333" },
    },
    data: { verdict, triples },
    make(ui) {
      "use strict";
      const { INK, GOLD, CYAN, VIOLET, RED, GREEN, rgba, line, dot, ring, box, text } = M0H, HUES = ["#8d86a3", CYAN, GREEN, GOLD, VIOLET];
      let T = [...ui.v.triple].map(Number), over = -1, cells = [];
      const all = () => triples(+ui.v.k), same = (a, b) => a.join("") === b.join("");
      const known = (x) => ["333", "144", "114", "334"].includes(x.join("")) ? x.join("") : null;
      const pick = (x) => { T = x; ui.set("triple", known(x)); };
      const fit = () => { const top = +ui.v.k - 1; if (T.some((x) => x > top)) pick(T.map((x) => Math.min(x, top)).sort()); };
      fit();
      const find = (x, y) => cells.findIndex((q) => x >= q[0] && x <= q[0] + q[2] && y >= q[1] && y <= q[1] + q[3]);

      return {
        moves: true, still: 2.2,
        change(name) {
          if (name === "triple") { T = [...ui.v.triple].map(Number); if (Math.max(...T) > +ui.v.k - 1) ui.set("k", "5"); }
          fit(); ui.restart();
        },
        hover(x, y) { over = x === null ? -1 : find(x, y); return over >= 0; },
        tap(x, y) { const i = find(x, y); if (i >= 0) { pick(all()[i]); ui.restart(); } },
        key(name) {
          const by = { ArrowLeft: -1, ArrowRight: 1, ArrowUp: -5, ArrowDown: 5 }[name], list = all();
          if (!by) return false;
          pick(list[M0H.clamp(list.findIndex((x) => same(x, T)) + by, 0, list.length - 1)]); ui.restart();
          return true;
        },
        frame(c, w, h, t) {
          const k = +ui.v.k, list = all(), v = verdict(k, T), sum = T[0] + T[1] + T[2], wide = w > 620;
          const aw = wide ? w * 0.54 : w, ah = wide ? h : h * 0.5, R = Math.min(aw * 0.3, ah * 0.32), cx = aw / 2, cy = ah * 0.56, fs = M0H.clamp(R / 7.5, 13, 19);
          const P = [-90, 30, 150].map((d) => [cx + R * Math.cos((d * Math.PI) / 180), cy + R * Math.sin((d * Math.PI) / 180)]);

          // each pair as a walk of its own length, bent outwards; the joined walk, step by step
          const walk = [];
          T.forEach((len, i) => {
            const a = P[i], b = P[(i + 1) % 3], mx = (a[0] + b[0]) / 2, my = (a[1] + b[1]) / 2, ox = mx - cx, oy = my - cy, o = Math.hypot(ox, oy);
            const bend = len > 1 ? R * 0.62 : 0, q = [mx + (ox / o) * bend, my + (oy / o) * bend];
            const on = (s) => [(1 - s) ** 2 * a[0] + 2 * s * (1 - s) * q[0] + s * s * b[0], (1 - s) ** 2 * a[1] + 2 * s * (1 - s) * q[1] + s * s * b[1]];
            const part = v.bad && (v.loop || v.pair !== i), claim = v.bad && v.pair === i;
            if (!len || claim) { c.setLineDash([5, 7]); c.lineWidth = 1.6; c.strokeStyle = claim ? rgba(RED, 0.9) : "rgba(245,241,232,.35)"; line(c, a, b); c.setLineDash([]); }
            for (let s = 0; s < len; s++) {
              const p = on(s / len), r = on((s + 1) / len);
              if (part) { c.lineWidth = 9; c.strokeStyle = rgba(GOLD, 0.13); line(c, p, r); }
              c.lineWidth = 2.4; c.strokeStyle = rgba(HUES[len], claim ? 0.35 : 0.95); line(c, p, r);
              if (s) { c.fillStyle = "#07060f"; dot(c, p[0], p[1], 5.4); c.fillStyle = rgba(HUES[len], claim ? 0.4 : 1); dot(c, p[0], p[1], 3.8); }
              walk[i] = (walk[i] || []).concat([[p, r]]);
            }
            const d = R * (len > 1 ? 0.31 : 0) + fs * 1.15;
            text(c, String(len), mx + (ox / o) * d, my + (oy / o) * d, fs * 1.15, claim ? RED : HUES[len]);
          });
          P.forEach((p) => { c.fillStyle = "#07060f"; dot(c, p[0], p[1], 10); c.fillStyle = INK; dot(c, p[0], p[1], 7.5); });

          // the walker goes round what is joined: all three walks, or the two that contradict the third
          const legs = v.bad && !v.loop ? [(v.pair + 1) % 3, (v.pair + 2) % 3] : T.every((x) => x) ? [0, 1, 2] : [];
          const way = legs.flatMap((i) => walk[i]);
          if (way.length) {
            const s = (t * 2.2) % (way.length + (legs.length < 3 ? 1.2 : 0)), i = Math.min(way.length - 1, Math.floor(s)), f = Math.min(1, s - i), [p, q] = way[i];
            c.fillStyle = rgba(INK, 0.22); dot(c, p[0] + (q[0] - p[0]) * f, p[1] + (q[1] - p[1]) * f, 12);
            c.fillStyle = INK; dot(c, p[0] + (q[0] - p[0]) * f, p[1] + (q[1] - p[1]) * f, 5.5);
          }
          const mid = v.loop ? [`${T.join(" + ")}`, `= ${sum}`] : v.bad ? [`${v.walk} step${v.walk > 1 ? "s" : ""},`, `not ${T[v.pair] || "0"}`] : T.every((x) => x) ? [`${T.join(" + ")}`, `= ${sum}`] : ["no closed", "walk"];
          mid.forEach((s, i) => text(c, s, cx, cy + (i - 0.5) * fs * 1.3, fs, v.bad ? RED : rgba(INK, 0.8)));

          // every triple
          const cols = 5, rows = Math.ceil(list.length / cols), gx = wide ? w * 0.56 : w * 0.05, gw = wide ? w * 0.4 : w * 0.9, gy = wide ? h * 0.15 : h * 0.57, gh = wide ? h * 0.8 : h * 0.41;
          const bw = gw / cols, bh = Math.min(gh / 7, 46), bad = list.filter((x) => verdict(k, x).bad).length;
          text(c, `${bad} of the ${list.length} triples cannot occur`, gx + gw / 2, gy - bh * 0.55, Math.min(17, w / 24), INK, { italic: true });
          cells = list.map((x, i) => [gx + (i % cols) * bw + 2, gy + Math.floor(i / cols) * bh + 2, bw - 4, bh - 4]);
          list.forEach((x, i) => {
            const [bx, by, cw, ch] = cells[i], no = verdict(k, x).bad, on = same(x, T);
            box(c, bx, by, cw, ch, 5);
            c.fillStyle = no ? rgba(RED, on ? 0.34 : 0.13) : rgba(INK, on ? 0.2 : i === over ? 0.12 : 0.04); c.fill();
            if (on || i === over) { c.lineWidth = on ? 1.8 : 1; c.strokeStyle = rgba(INK, on ? 0.95 : 0.5); c.stroke(); }
            text(c, x.join(" "), bx + cw / 2, by + ch / 2 + 1, Math.min(16, bh * 0.45), no ? "#ffc2ce" : rgba(INK, 0.85));
            if (no) { c.lineWidth = 1.2; c.strokeStyle = rgba(RED, 0.85); line(c, [bx + cw * 0.2, by + ch / 2 + 1], [bx + cw * 0.8, by + ch / 2 + 1]); }
          });

          const girth = 2 * k + 1;
          ui.read(v.loop ? `${T.join(", ")}: a closed walk of ${sum} steps contains an odd cycle of length at most ${sum}. Forbidden at odd girth ${girth}`
            : v.bad ? `${T.join(", ")}: two of the walks join into one of ${v.walk} steps, so the third pair cannot have colour ${T[v.pair]}. Forbidden`
            : !T.every((x) => x) ? `${T.join(", ")}: allowed`
            : sum % 2 ? `${T.join(", ")}: an odd closed walk of ${sum} steps is allowed at odd girth ${girth}` : `${T.join(", ")}: the closed walk has ${sum} steps, an even number. Allowed`);
        },
      };
    },
  });
}
