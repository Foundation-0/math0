/* Post 2. A join of two small graphs: every edge between the sides is there, and the reader switches the edges
   inside each side on and off. The bar is s⁻, the sum of the squares of the negative eigenvalues, one block for
   each eigenvalue, against the number of vertices n. Theorem C says it reaches n when no vertex dominates. */
{
  /** Adjacency matrix of the join of sizes a and b, given the edges inside the sides as "i-j" with i < j. */
  const join = (a, b, inside) => Array.from({ length: a + b }, (_, i) => Array.from({ length: a + b }, (_, j) => (i === j ? 0 : i < a !== j < a || inside.has(`${Math.min(i, j)}-${Math.max(i, j)}`) ? 1 : 0)));
  const energy = (A) => {
    const neg = M0H.eigen(A).values.filter((x) => x < -1e-9).sort((x, y) => x - y);
    return { neg, minus: neg.reduce((s, x) => s + x * x, 0) };
  };
  const hub = (A) => A.findIndex((r) => r.reduce((x, y) => x + y, 0) === A.length - 1);
  /** 2K₁ joined to a vertex and a complete graph: the least s⁻ found for n = 5 to 8. */
  const least = (n) => { const e = []; for (let i = 3; i < n; i++) for (let j = i + 1; j < n; j++) e.push(`${i}-${j}`); return { a: 2, b: n - 2, e }; };
  const GRAPHS = { c4: { a: 2, b: 2, e: [] }, diamond: { a: 2, b: 2, e: ["2-3"] }, star: { a: 1, b: 4, e: [] }, k33: { a: 3, b: 3, e: [] }, low5: least(5), low8: least(8) };

  M0H.figure("join-energy", {
    shape: [1.7, 0.82],
    controls: {
      graph: { type: "choice", label: "Graph", options: [["c4", "C₄"], ["diamond", "K₄ minus an edge"], ["star", "Star"], ["k33", "K₃,₃"], ["low5", "Least at n = 5"], ["low8", "Least at n = 8"]], value: "c4" },
      a: { type: "range", label: "Left side", min: 1, max: 4, value: 2 },
      b: { type: "range", label: "Right side", min: 1, max: 6, value: 2 },
    },
    data: { join, energy, hub, least, GRAPHS },
    make(ui) {
      "use strict";
      const { TAU, INK, GOLD, CYAN, VIOLET, RED, GREEN, rgba, line, dot, ring, box, text } = M0H;
      let inside, P = [], over = null, focus = -1, shown = [], total;
      const load = (id) => { const g = GRAPHS[id]; ui.set("a", g.a); ui.set("b", g.b); inside = new Set(g.e); };
      const pairs = () => { const { a, b } = ui.v, out = []; for (let i = 0; i < a + b; i++) for (let j = i + 1; j < a + b; j++) if (i < a === j < a) out.push(`${i}-${j}`); return out; };
      const ends = (e) => e.split("-").map(Number);
      const gap = (e, x, y) => { const [p, q] = ends(e).map((i) => P[i]), dx = q[0] - p[0], dy = q[1] - p[1], s = M0H.clamp(((x - p[0]) * dx + (y - p[1]) * dy) / (dx * dx + dy * dy), 0.12, 0.88); return Math.hypot(x - p[0] - s * dx, y - p[1] - s * dy); };
      const find = (x, y) => { let best = null, d = 15; if (P.length) for (const e of pairs()) { const g = gap(e, x, y); if (g < d) { d = g; best = e; } } return best; };
      const toggle = (e) => { if (!inside.delete(e)) inside.add(e); ui.set("graph", null); ui.settle(); };
      load(ui.v.graph);

      return {
        change(k) {
          if (k === "graph") load(ui.v.graph);
          else {   // a side changed size: keep the edges whose ends are still there
            const old = P.length ? P.a : ui.v.a, was = [...inside].map(ends), kept = new Set();
            for (const [i, j] of was) {
              const left = i < old, s = left ? 0 : old, u = i - s, v = j - s, size = left ? ui.v.a : ui.v.b, o = left ? 0 : ui.v.a;
              if (u < size && v < size) kept.add(`${o + u}-${o + v}`);
            }
            inside = kept; ui.set("graph", null);
          }
          focus = -1; over = null; P = []; ui.settle();
        },
        hover(x, y) { over = x === null ? null : find(x, y); return !!over; },
        tap(x, y) { const e = find(x, y); focus = -1; if (e) toggle(e); },
        key(k) {
          const all = pairs();
          if (!all.length) return false;
          if (k === "ArrowRight" || k === "ArrowDown") focus = (focus + 1) % all.length; else if (k === "ArrowLeft" || k === "ArrowUp") focus = (focus + all.length - (focus < 0 ? 0 : 1)) % all.length;
          else if ((k === "Enter" || k === " ") && focus >= 0) toggle(all[focus]); else return false;
          return true;
        },
        frame(c, w, h, t, dt) {
          const { a, b } = ui.v, n = a + b, A = join(a, b, inside), { neg, minus } = energy(A), top = hub(A), wide = w > 620;
          const gw = wide ? w * 0.6 : w, gh = wide ? h : h * 0.6, fs = M0H.clamp(w / 48, 13, 17), rad = Math.min(gw * 0.17, gh * 0.33);
          // each side on its own small circle, turned so that no two pairs share a midpoint
          const place = (size, cx, turn) => Array.from({ length: size }, (_, i) => (size === 1 ? [cx, gh * 0.5] : [cx + Math.cos((i / size) * TAU + turn) * rad * (size === 2 ? 0.7 : 1), gh * 0.5 + Math.sin((i / size) * TAU + turn) * rad * (size === 2 ? 1 : 1.15)]));
          P = [...place(a, gw * 0.24, TAU / 4 + (a > 2 ? 0.25 : 0)), ...place(b, gw * 0.76, TAU / 4 + (b > 2 ? 0.2 : 0))]; P.a = a;
          for (let i = 0; i < a; i++) for (let j = a; j < n; j++) { c.lineWidth = 1.2; c.strokeStyle = "rgba(170,165,255,.33)"; line(c, P[i], P[j]); }
          pairs().forEach((e, i) => {
            const [p, q] = ends(e).map((x) => P[x]), on = inside.has(e), hot = e === over || i === focus;
            if (!on) c.setLineDash([4, 6]);
            if (hot) { c.lineWidth = 12; c.strokeStyle = rgba(INK, 0.16); line(c, p, q); }
            c.lineWidth = on ? 3 : 1.2; c.strokeStyle = on ? INK : rgba(INK, 0.3); line(c, p, q); c.setLineDash([]);
          });
          P.forEach(([x, y], i) => {
            const full = A[i].reduce((s, v) => s + v, 0) === n - 1;
            c.fillStyle = "#07060f"; dot(c, x, y, 12); c.fillStyle = full ? RED : i < a ? CYAN : VIOLET; dot(c, x, y, 8.5);
            if (full) { c.lineWidth = 1.6; c.strokeStyle = RED; ring(c, x, y, 13.5); }
          });
          text(c, top < 0 ? "no vertex sees all the others" : "a ringed vertex sees all the others", gw / 2, gh * 0.95, fs * 0.95, top < 0 ? rgba(INK, 0.75) : "#ffb3c2", { italic: true });

          // s⁻ as a stack of squares, against n
          const x0 = wide ? w * 0.72 : w * 0.12, y0 = wide ? h * 0.86 : h * 0.86, long = wide ? h * 0.72 : w * 0.76, across = wide ? w * 0.075 : h * 0.085, most = Math.max(n + 1, minus) * 1.06, u = long / most;
          total = M0H.near(total, minus, dt);
          const bar = (from, to) => (wide ? [x0, y0 - to * u, across, (to - from) * u] : [x0 + from * u, y0 - across, (to - from) * u, across]);
          let s = 0;
          neg.forEach((v, i) => {
            shown[i] = M0H.near(shown[i], v * v, dt);
            const [x, y, bw, bh] = bar(s, s + shown[i]);
            c.fillStyle = rgba(GOLD, i % 2 ? 0.55 : 0.8); box(c, x + 1, y + 1, Math.max(0, bw - 2), Math.max(0, bh - 2), 3); c.fill();
            if ((wide ? bh : bw) > fs * (wide ? 1.2 : 3)) text(c, `(${v.toFixed(2).replace("-", "−")})²`, x + bw / 2, y + bh / 2, fs * 0.8, "#07060f");
            s += shown[i];
          });
          shown.length = neg.length;
          const close = Math.abs(minus - n) < 1e-7, ok = close || minus > n, col = ok ? GREEN : RED;
          c.lineWidth = 2; c.strokeStyle = col; c.setLineDash([6, 5]);
          if (wide) { line(c, [x0 - 10, y0 - n * u], [x0 + across + 12, y0 - n * u]); c.setLineDash([]); text(c, `n = ${n}`, x0 + across + 18, y0 - n * u, fs, INK, { align: "left" }); text(c, `s⁻ = ${close ? n : minus.toFixed(2)}`, x0 + across / 2, y0 + fs, fs * 1.1, INK); }
          else { line(c, [x0 + n * u, y0 - across - 8], [x0 + n * u, y0 + 8]); c.setLineDash([]); text(c, `n = ${n}`, x0 + n * u, y0 - across - fs, fs, INK); text(c, `s⁻ = ${close ? n : minus.toFixed(2)}`, x0 + long / 2, y0 + fs * 1.5, fs * 1.1, INK); }
          const val = close ? String(n) : minus.toFixed(2);
          ui.read(top < 0 ? `No dominating vertex. s⁻ = ${val} ${close ? "=" : ">"} n = ${n}${close ? ", the bound is attained" : ""}`
            : `A dominating vertex, so Theorem C says nothing. s⁻ = ${val} ${close ? "=" : ok ? ">" : "<"} n = ${n}`);
        },
      };
    },
  });
}
