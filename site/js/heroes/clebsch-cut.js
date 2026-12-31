/* Post 6. The Clebsch graph: 16 binary words of length four, joined when they differ by one of 1, 2, 4, 8, 15. Put
   each vertex on a side. The edges with both ends on one side number 8 + zᵀ(A + 3I)z/4 with z = ±1, so never fewer
   than 8, whatever the sides are. The bars split z between the three eigenvalues of A. */
{
  const GENS = [1, 2, 4, 8, 15], V = Array.from({ length: 16 }, (_, i) => i), odd = (x) => { let c = 0; while (x) { c ^= x & 1; x >>= 1; } return c; };
  const EDGES = V.flatMap((u) => GENS.map((g) => [u, u ^ g]).filter(([a, b]) => a < b)), START = { stuck: 0x18e7, all: 0, best: V.reduce((m, v) => m | (odd(v & 7) << v), 0) };
  const side = (m, v) => (m >> v) & 1, bad = (m) => EDGES.filter(([a, b]) => side(m, a) === side(m, b)), same = (m, v) => GENS.filter((g) => side(m, v) === side(m, v ^ g)).length;
  /** The parts of z in the eigenspaces of 5, 1 and -3, as sixteenths. The parity of v & k is an eigenvector for every k. */
  const split = (m) => {
    const out = { 5: 0, 1: 0, "-3": 0 };
    for (const k of V) { const dot = V.reduce((s, v) => s + (side(m, v) ? -1 : 1) * (odd(v & k) ? -1 : 1), 0); out[GENS.reduce((s, g) => s + (odd(g & k) ? -1 : 1), 0)] += (dot * dot) / 16; }
    return out;
  };
  const near = (u, v) => GENS.includes(u ^ v);
  /** Every ordered choice of four roots whose only edges are first-last and second-third, and the sides it gives. */
  const MATCHINGS = V.flatMap((a) => GENS.flatMap((g) => { const d = a ^ g, far = V.filter((v) => v !== a && v !== d && !near(v, a) && !near(v, d)); return far.flatMap((b) => far.filter((c) => near(b, c)).map((c) => [a, b, c, d])); }));
  const rule = (roots) => V.reduce((m, v) => m | (+(roots.filter((r) => near(r, v)).length === 2) << v), 0);

  M0H.figure("clebsch-cut", {
    shape: [1.75, 0.76],
    controls: {
      start: { type: "choice", label: "Start", options: [["stuck", "12 edges, stuck"], ["all", "All on one side"], ["best", "8 edges"]], value: "stuck" },
      better: { type: "button", label: "Flip one that helps" },
      match: { type: "button", label: "Matching rule" },
    },
    data: { EDGES, START, MATCHINGS, bad, same, split, rule },
    make(ui) {
      "use strict";
      const { TAU, INK, GOLD, CYAN, RED, GREEN, VIOLET, rgba, near: slide, line, dot, ring, box, text, frac } = M0H, rand = M0H.rng(6);
      let m = START[ui.v.start], roots = [], over = -1, P = [], note = "", shown = {};
      const flip = (v) => { m ^= 1 << v; roots = []; note = ""; ui.set("start", null); ui.settle(); };
      const find = (x, y) => P.findIndex((p) => Math.hypot(p[0] - x, p[1] - y) < 20);
      return {
        change(k, v) { m = START[v]; roots = []; note = ""; ui.settle(); },
        press(k) {
          if (k === "better") { const v = V.find((i) => same(m, i) > 2); if (v === undefined) note = "No single flip helps"; else { flip(v); over = v; } }
          else { roots = MATCHINGS[Math.floor(rand() * MATCHINGS.length)]; m = rule(roots); note = "The matching rule"; ui.set("start", null); ui.settle(); }
        },
        hover(x, y) { over = x === null ? -1 : find(x, y); return over >= 0; },
        tap(x, y) { const v = find(x, y); if (v >= 0) flip(v); },
        key(k) {
          if (k === "ArrowRight" || k === "ArrowDown") over = (over + 1) % 16; else if (k === "ArrowLeft" || k === "ArrowUp") over = (Math.max(over, 0) + 15) % 16;
          else if ((k === "Enter" || k === " ") && over >= 0) flip(over); else return false;
          return true;
        },
        frame(c, w, h, t, dt) {
          const wide = w > 620, fs = M0H.clamp(w / 50, 13, 16), R = wide ? Math.min(w * 0.25, h * 0.43) : Math.min(w * 0.42, h * 0.31), cx = wide ? w * 0.29 : w / 2, cy = wide ? h * 0.51 : h * 0.335, wrong = bad(m), n = wrong.length;
          const put = (r, a) => [cx + R * r * Math.sin((a * TAU) / 5), cy - R * r * Math.cos((a * TAU) / 5)];
          P = []; P[0] = [cx, cy]; GENS.forEach((g, i) => { P[g] = put(0.42, i); P[g ^ GENS[(i + 1) % 5]] = put(1, i + 0.5); P[GENS[(i + 4) % 5] ^ GENS[(i + 1) % 5]] = put(0.78, i); });
          EDGES.forEach(([a, b]) => { if (side(m, a) !== side(m, b)) { c.lineWidth = 1.1; c.strokeStyle = "rgba(170,165,255,.33)"; line(c, P[a], P[b]); } });
          c.lineWidth = 3.2; c.strokeStyle = RED; wrong.forEach(([a, b]) => line(c, P[a], P[b]));
          V.forEach((v) => {
            const [x, y] = P[v]; c.fillStyle = "#07060f"; dot(c, x, y, 14.5); c.fillStyle = side(m, v) ? GOLD : CYAN; dot(c, x, y, 12);
            if (v === over || roots.includes(v)) { c.lineWidth = 2; c.strokeStyle = roots.includes(v) ? GREEN : INK; ring(c, x, y, 16.5); }
            text(c, String(v), x, y + 1, fs * 0.85, "#07060f");
          });

          // z split between the eigenvalues, each part of sixteen
          const gx = wide ? w * 0.6 : w * 0.1, gw = wide ? w * 0.34 : w * 0.8, gy = wide ? h * 0.13 : h * 0.72, gap = wide ? h * 0.13 : h * 0.05, S = split(m);
          text(c, "share of the sides on each eigenvalue", gx, gy - fs * 0.6, fs * 0.92, rgba(INK, 0.8), { align: "left" });
          [["5", RED, "5"], ["1", VIOLET, "1"], ["-3", GREEN, "−3"]].forEach(([k, hue, name], i) => {
            const y = gy + (i + 0.55) * gap, x0 = gx + fs * 1.9, len = gw - fs * 5.4, bh = Math.min(16, gap * 0.5), v = (shown[k] = slide(shown[k], S[k] / 16, dt));
            text(c, name, gx + fs * 1.2, y, fs, hue, { align: "right" }); c.fillStyle = "rgba(245,241,232,.08)"; box(c, x0, y - bh / 2, len, bh, 3); c.fill(); c.fillStyle = hue; box(c, x0, y - bh / 2, Math.max(0, len * v), bh, 3); c.fill();
            text(c, `${(100 * S[k]) / 16 === Math.round((100 * S[k]) / 16) ? (100 * S[k]) / 16 : ((100 * S[k]) / 16).toFixed(1)}%`, gx + gw, y, fs * 0.92, INK, { align: "right" });
          });

          // the count on a line from 0 to 40
          const y = wide ? h * 0.74 : h * 0.945, X = (v) => gx + (gw * v) / 40, u = (shown.n = slide(shown.n, n, dt));
          c.lineWidth = 6; c.strokeStyle = rgba(GREEN, 0.3); line(c, [X(0), y], [X(8), y]); c.strokeStyle = "rgba(245,241,232,.14)"; line(c, [X(8), y], [X(40), y]);
          c.lineWidth = 2; c.strokeStyle = GREEN; line(c, [X(8), y - 11], [X(8), y + 11]); text(c, "floor 8", X(8), y - fs * 1.35, fs * 0.9, GREEN);
          c.fillStyle = RED; dot(c, X(u), y, 8); if (n > 13) text(c, `${n} edges`, X(Math.min(n, 36)), y - fs * 1.35, fs * 0.95, INK);
          if (wide) text(c, `price ${frac(n, 256)}`, X(20), y + fs * 1.7, fs * 1.05, INK);
          ui.read(`${note ? `${note}. ` : ""}${n} edges inside a side${n > 8 ? ` = 8 + ${n - 8}` : ", the fewest possible"}. In a large graph built on this one that is ${frac(n, 256)} of n²`);
        },
      };
    },
  });
}
