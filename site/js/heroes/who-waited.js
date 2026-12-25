/* Post 5. The same clock readings, different stories. In the first two cases every finishing time is known, and a story
   picks, for each job, one of the jobs that really held it up. In the others pairs of parties meet at hour 1 with a beat
   of 1, so one came at 0 and one at 1, and a story says who. */
{
  const CASES = {
    ties: { kind: "tight", nodes: [["start", 0, 0.5], ["A", 0.33, 0.2], ["B", 0.33, 0.8], ["C", 0.68, 0.2], ["D", 0.68, 0.8]], edges: [[0, 1], [0, 2], [1, 3], [2, 3], [1, 4], [2, 4]] },
    loop: { kind: "tight", nodes: [["start", 0.05, 0.5], ["A", 0.75, 0.15], ["B", 0.75, 0.85]], edges: [[0, 1], [0, 2], [1, 2], [2, 1]] },
    square: { kind: "meet", nodes: [["A", 0.2, 0.12], ["B", 0.8, 0.12], ["C", 0.8, 0.88], ["D", 0.2, 0.88]], edges: [[0, 1], [1, 2], [2, 3], [3, 0]] },
    pairs: { kind: "meet", nodes: [["A", 0.2, 0.12], ["B", 0.8, 0.12], ["C", 0.2, 0.88], ["D", 0.8, 0.88]], edges: [[0, 1], [2, 3]] },
    triangle: { kind: "meet", nodes: [["A", 0.5, 0.08], ["B", 0.88, 0.9], ["C", 0.12, 0.9]], edges: [[0, 1], [1, 2], [2, 0]] },
  };
  /** Every story: the chosen edges, or the hour each party came. */
  const stories = (id) => {
    const { kind, nodes, edges } = CASES[id], n = nodes.length;
    if (kind === "meet") return Array.from({ length: 1 << n }, (_, m) => nodes.map((_, i) => (m >> i) & 1)).filter((t) => edges.every(([a, b]) => t[a] !== t[b]));
    let out = [[]]; for (let v = 1; v < n; v++) out = out.flatMap((s) => edges.flatMap(([a, b], i) => (b === v ? [[...s, i]] : [])));
    return out.filter((s) => nodes.every((_, v) => { let k = 0; while (v && k++ <= n) v = edges[s[v - 1]][0]; return !v; }));
  };
  const matrix = (id) => { const { nodes, edges } = CASES[id], n = nodes.length - 1, L = Array.from({ length: n }, () => Array(n).fill(0)); for (const [a, b] of edges) { L[b - 1][b - 1]++; if (a) L[b - 1][a - 1]--; } return L; };
  const det = (M) => (M.length === 1 ? M[0][0] : M[0].reduce((s, v, j) => s + (j % 2 ? -v : v) * det(M.slice(1).map((r) => r.filter((_, k) => k !== j))), 0));

  M0H.figure("who-waited", {
    shape: [1.75, 0.9],
    controls: {
      net: { type: "choice", label: "Network", options: [["ties", "Ties"], ["loop", "A loop"], ["square", "Four in a ring"], ["pairs", "Two pairs"], ["triangle", "Three in a ring"]], value: "loop" },
      next: { type: "button", label: "Next story" },
    },
    data: { CASES, stories, matrix, det },
    make(ui) {
      "use strict";
      const { TAU, INK, GOLD, CYAN, VIOLET, RED, rgba, line, dot, ring, text, clamp } = M0H; let k = 0;
      return {
        change() { k = 0; },
        press() { k++; ui.repaint(); },
        frame(c, w, h) {
          const id = ui.v.net, { kind, nodes, edges } = CASES[id], all = stories(id), now = all.length ? k % all.length : -1, s = all[now], big = w > 620, fs = clamp(w / 48, 12.5, 16), bx = w * (big ? 0.08 : 0.12), bw = w * (big ? 0.46 : 0.76), by = h * (big ? 0.14 : 0.08), bh = h * (big ? 0.7 : 0.45), at = nodes.map(([, x, y]) => [bx + x * bw, by + y * bh]), R = fs * 1.25;
          edges.forEach(([a, b], i) => {
            const p = at[a], q = at[b], d = Math.hypot(q[0] - p[0], q[1] - p[1]), u = [(q[0] - p[0]) / d, (q[1] - p[1]) / d], both = edges.some(([x, y]) => x === b && y === a), o = both ? 9 : 0, A = [p[0] + u[0] * R - u[1] * o, p[1] + u[1] * R + u[0] * o], B = [q[0] - u[0] * (R + 3) - u[1] * o, q[1] - u[1] * (R + 3) + u[0] * o], on = kind === "tight" && s && s.includes(i);
            c.lineWidth = on ? 3.4 : 1.6; c.strokeStyle = kind === "meet" ? rgba(VIOLET, 0.8) : on ? GOLD : rgba(INK, 0.3); line(c, A, B);
            if (kind === "tight") { c.fillStyle = on ? GOLD : rgba(INK, 0.4); c.beginPath(); c.moveTo(B[0], B[1]); c.lineTo(B[0] - u[0] * 11 - u[1] * 5, B[1] - u[1] * 11 + u[0] * 5); c.lineTo(B[0] - u[0] * 11 + u[1] * 5, B[1] - u[1] * 11 - u[0] * 5); c.fill(); }
            else text(c, "meet at 1, beat 1", (p[0] + q[0]) / 2, (p[1] + q[1]) / 2 - fs * 0.8, fs * 0.82, rgba(INK, 0.75), { italic: true });
          });
          nodes.forEach(([name], i) => { c.fillStyle = "#07060f"; dot(c, ...at[i], R); c.lineWidth = 2; c.strokeStyle = kind === "meet" && s ? (s[i] ? GOLD : CYAN) : kind === "meet" ? RED : i ? INK : CYAN; ring(c, ...at[i], R); text(c, name === "start" ? "0" : name, at[i][0], at[i][1] + 1, fs, INK); if (kind === "meet" && s) text(c, s[i] ? "came at 1" : "came at 0, waited", at[i][0], at[i][1] + (nodes[i][2] < 0.5 ? -1 : 1) * R * 1.75, fs * 0.85, s[i] ? GOLD : CYAN); });
          // the count, as a determinant or as free pieces
          const qx = big ? w * 0.78 : w * 0.5, qy = big ? h * 0.26 : h * 0.68;
          if (kind === "tight") { const L = matrix(id), u = fs * 2.1, x0 = qx - ((L.length - 1) * u) / 2; text(c, "arrows in, less arrows between", qx, qy - fs * 1.8, fs * 0.9, rgba(INK, 0.75), { italic: true }); L.forEach((r, i) => r.forEach((v, j) => text(c, String(v).replace("-", "−"), x0 + j * u, qy + i * u * 0.8, fs, v ? INK : rgba(INK, 0.35)))); const y1 = qy + (L.length - 1) * u * 0.8 + fs, x1 = x0 - u * 0.6, x2 = x0 + (L.length - 0.4) * u; c.lineWidth = 1.5; c.strokeStyle = rgba(INK, 0.7); for (const x of [x1, x2]) line(c, [x, qy - fs], [x, y1]); text(c, `determinant ${det(L)}`, qx, y1 + fs * 1.4, fs * 1.1, GOLD); }
          else { text(c, all.length ? "groups that can be turned round" : "round an odd ring", qx, qy - fs * 1.2, fs * 0.92, rgba(INK, 0.75), { italic: true }); text(c, all.length ? `2${id === "pairs" ? "²" : "¹"} = ${all.length}` : "0 and 1 cannot alternate", qx, qy + fs * 0.6, all.length ? fs * 1.5 : fs, GOLD); }
          const n = all.length, dy = big ? h * 0.8 : h * 0.95; for (let i = 0; i < n; i++) { c.fillStyle = i === now ? GOLD : rgba(INK, 0.3); dot(c, qx + (i - (n - 1) / 2) * 18, dy, 5); }
          const bits = n > 1 ? `, so ${Math.ceil(Math.log2(n))} bit${n > 2 ? "s" : ""} would settle it` : "";
          ui.read(!n ? "No story fits: these three readings cannot all be true" : kind === "tight" ? `Story ${now + 1} of ${n}: ${s.map((e) => `${nodes[edges[e][1]][0]} waited for ${edges[e][0] ? nodes[edges[e][0]][0] : "the start"}`).join(", ")}${bits}` : `Story ${now + 1} of ${n}${bits}`);
        },
      };
    },
  });
}
