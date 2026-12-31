/* Post 3. Sixty-four candidates in eight supposed orbits of eight, tried by two rules in the same order. The loop
   tries one candidate for each orbit, excludes the orbit, and when all are excluded clears its memory and starts
   again. The sweep tries the same eight and then every candidate it has not visited. With the labels right, the
   whole of one orbit passes the check. With the labels wrong, one candidate passes and no representative is it.
   A model of the two rules, not a benchmark run. */
{
  const ORBITS = 8, SIZE = 8, ALL = ORBITS * SIZE;
  /** What each rule tries, in order, for as many evaluations as there are candidates. */
  const plan = (labels, seed) => {
    const R = M0H.rng(seed), deal = (list) => { const a = list.slice(); for (let i = a.length - 1; i > 0; i--) { const j = Math.floor(R() * (i + 1)); [a[i], a[j]] = [a[j], a[i]]; } return a; };
    const order = deal([...Array(ALL).keys()]), reps = [], seen = new Set();
    for (const x of order) if (!seen.has(Math.floor(x / SIZE))) { seen.add(Math.floor(x / SIZE)); reps.push(x); }
    const rest = order.filter((x) => !reps.includes(x)), home = Math.floor(R() * ORBITS);
    const good = new Set(labels === "right" ? [...Array(SIZE).keys()].map((i) => home * SIZE + i) : [rest[Math.floor(rest.length * (0.35 + 0.6 * R()))]]);
    const loop = Array.from({ length: ALL }, (_, i) => reps[i % ORBITS]), sweep = [...reps, ...rest];
    const ends = (list) => { const i = list.findIndex((x) => good.has(x)); return i < 0 ? ALL : i + 1; };
    return { good, loop, sweep, ends: [ends(loop), ends(sweep)], solved: [loop.some((x) => good.has(x)), sweep.some((x) => good.has(x))] };
  };

  M0H.figure("orbit-sweep", {
    shape: [1.75, 0.72],
    controls: {
      labels: { type: "choice", label: "Symmetry labels", options: [["wrong", "Labels wrong"], ["right", "Labels right"]], value: "wrong" },
      again: { type: "button", label: "New order" },
    },
    data: { ALL, ORBITS, plan },
    make(ui) {
      "use strict";
      const { INK, GOLD, CYAN, RED, GREEN, rgba, box, text, ring } = M0H, RATE = 5, HOLD = 4;
      let seed = 3, p = plan(ui.v.labels, seed);
      const done = (t) => Math.min(ALL, Math.floor((t % (ALL / RATE + HOLD)) * RATE + 1e-6));

      function panel(c, x0, y0, w, h, title, list, end, solved, n) {
        const k = Math.min(n, end), tried = list.slice(0, k), times = new Map(), fs = M0H.clamp(w / 24, 13, 17), s = Math.min((w * 0.84) / SIZE, (h * 0.66) / ORBITS), gx = x0 + (w - s * SIZE) / 2 + 8, gy = y0 + h * 0.21;
        tried.forEach((x) => times.set(x, (times.get(x) || 0) + 1));
        text(c, title, x0 + w / 2, y0 + h * 0.075, fs * 1.05, INK, { italic: true });
        text(c, `${k} evaluations, ${times.size} different candidates`, x0 + w / 2, y0 + h * 0.145, fs * 0.9, rgba(INK, 0.75));
        for (let o = 0; o < ORBITS; o++) {
          text(c, String(o + 1), gx - 14, gy + (o + 0.5) * s, fs * 0.75, rgba(INK, 0.5));
          for (let i = 0; i < SIZE; i++) {
            const id = o * SIZE + i, q = times.get(id) || 0, good = p.good.has(id), x = gx + i * s + 2, y = gy + o * s + 2, d = s - 4;
            box(c, x, y, d, d, 4);
            c.fillStyle = q ? (good ? GOLD : rgba(RED, Math.min(0.85, 0.24 + 0.1 * q))) : "rgba(245,241,232,.06)"; c.fill();
            if (good) { c.lineWidth = 1.8; c.strokeStyle = GOLD; c.stroke(); }
            if (k && k <= end && list[k - 1] === id) { c.lineWidth = 2.2; c.strokeStyle = INK; box(c, x - 1.5, y - 1.5, d + 3, d + 3, 5); c.stroke(); }
            if (q) text(c, good ? "✓" : q > 1 ? `×${q}` : "×", x + d / 2, y + d / 2 + 1, Math.min(14, d * 0.46), good ? "#07060f" : INK);
          }
        }
        const over = k >= end;
        text(c, over ? (solved ? `solved after ${end}` : "budget spent, not solved") : "", x0 + w / 2, y0 + h * 0.945, fs, over && solved ? GREEN : "#ffb3c2");
      }

      return {
        moves: true, still: 60,
        change() { p = plan(ui.v.labels, seed); ui.restart(); },
        press() { p = plan(ui.v.labels, ++seed); ui.restart(); },
        step: (t) => (done(t) >= ALL ? 0 : (done(t) + 1) / RATE),
        frame(c, w, h, t) {
          const n = done(t), wide = w > 620, pw = wide ? w / 2 : w, ph = wide ? h : h / 2;
          panel(c, 0, 0, pw, ph, "Loop: clear the memory and start again", p.loop, p.ends[0], p.solved[0], n);
          panel(c, wide ? pw : 0, wide ? 0 : ph, pw, ph, "Sweep: then try everything unvisited", p.sweep, p.ends[1], p.solved[1], n);
          const tried = (list, end) => new Set(list.slice(0, Math.min(n, end))).size;
          ui.read(p.solved[0] ? (n >= p.ends[1] ? `Labels right: both rules are done after ${p.ends[1]} evaluations, one for each orbit at most` : `Labels right, ${n} evaluations so far`)
            : `After ${n} evaluations the loop has tried ${tried(p.loop, ALL)} candidates and the sweep ${tried(p.sweep, p.ends[1])}${n >= p.ends[1] ? `, solving it at ${p.ends[1]}` : ""}`);
        },
      };
    },
  });
}
