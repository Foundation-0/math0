/* Post 4. C₁₁ and one isolated vertex of weight x, with the rest of the weight shared equally round the cycle.
   Each of the eleven best cuts leaves one edge of the cycle inside a side. Balance asks that, on average over the
   best cuts, every vertex of positive weight has neighbours of total weight 2F on its own side. The isolated
   vertex has no neighbours, so it gets 0 at every x. `row` is the balance identity for a vertex seen from two
   points with every colour 0, the one the audit reported at x = 1/12. */
{
  const gcd = (a, b) => { a = a < 0n ? -a : a; while (b) [a, b] = [b, a % b]; return a; };
  const Q = (p, q = 1n) => { const g = gcd(p, q) || 1n; return [p / g, q / g]; };
  const add = (a, b) => Q(a[0] * b[1] + b[0] * a[1], a[1] * b[1]), mul = (...v) => v.reduce((a, b) => Q(a[0] * b[0], a[1] * b[1])), sub = (a, b) => add(a, [-b[0], b[1]]);
  const PARTS = 48;
  /** Everything at isolated weight j/48, in exact fractions. */
  function weigh(j) {
    const x = Q(BigInt(j), BigInt(PARTS)), y = Q(BigInt(PARTS - j), BigInt(PARTS * 11)), F = mul(y, y), twice = mul(Q(2n), F);
    const own = mul(Q(2n, 11n), y);   // each of a vertex's two edges is the bad one in one cut out of eleven
    // pairs of points with every colour 0, seen from a cycle vertex (the isolated vertex and the two opposite ones) and from the isolated vertex
    const seen = add(mul(x, x), mul(Q(4n), x, y)), alone = add(add(mul(Q(22n), y, y), mul(Q(22n), x, y)), mul(x, x));
    return { x, y, F, twice, own, row: add(mul(Q(11n), y, sub(own, twice), seen), mul(x, sub(Q(0n), twice), alone)) };
  }
  const say = ([p, q]) => (q === 1n ? String(p) : `${String(p).replace("-", "−")}/${q}`), real = ([p, q]) => Number(p) / Number(q);

  M0H.figure("wrong-weights", {
    shape: [1.8, 0.8],
    controls: { x: { type: "range", label: "Weight of the isolated vertex", min: 0, max: 24, value: 4, show: (v) => M0H.frac(v, PARTS) } },
    data: { weigh, say, PARTS },
    make(ui) {
      "use strict";
      const { TAU, INK, GOLD, CYAN, VIOLET, RED, GREEN, rgba, line, dot, ring, box, text } = M0H, n = 11;
      let shown = [];

      return {
        moves: true, still: 2.5,
        change() {},
        frame(c, w, h, t, dt) {
          const k = weigh(ui.v.x), wide = w > 620, gw = wide ? w * 0.48 : w, gh = wide ? h : h * 0.52, fs = M0H.clamp(w / 50, 13, 16), R = Math.min(gw * 0.36, gh * 0.38), cx = gw / 2, cy = gh * 0.5;
          const cut = Math.floor(t / 1.1) % n, on = (i) => { const a = (i / n) * TAU - TAU / 4; return [cx + Math.cos(a) * R, cy + Math.sin(a) * R]; };
          // side of vertex i when the edge after vertex `cut` is the one inside a side
          const side = (i) => ((i - cut - 1 + n) % n) % 2;
          for (let i = 0; i < n; i++) {
            const bad = i === cut;
            if (bad) { c.lineWidth = 12; c.strokeStyle = rgba(GOLD, 0.16); line(c, on(i), on((i + 1) % n)); }
            c.lineWidth = bad ? 3.4 : 1.6; c.strokeStyle = bad ? GOLD : "rgba(170,165,255,.5)"; line(c, on(i), on((i + 1) % n));
          }
          const size = (v) => 3 + 58 * Math.sqrt(v) * (R / 150);
          for (let i = 0; i < n; i++) { const [x, y] = on(i), r = size(real(k.y)) * 0.8; c.fillStyle = "#07060f"; dot(c, x, y, r + 2.5); c.fillStyle = side(i) ? VIOLET : CYAN; dot(c, x, y, r); }
          const r0 = ui.v.x ? size(real(k.x)) * 0.8 : 4;
          c.fillStyle = ui.v.x ? rgba(RED, 0.8) : "#07060f"; dot(c, cx, cy, r0); c.lineWidth = 1.6; c.strokeStyle = RED; ring(c, cx, cy, r0 + 2);
          text(c, "isolated", cx, cy + r0 + fs * 1.1, fs * 0.9, rgba(INK, 0.8), { italic: true });

          // own-side weight, on average over the eleven best cuts, against 2F
          const x0 = wide ? w * 0.56 : w * 0.12, bw = wide ? w * 0.09 : w * 0.18, y0 = wide ? h * 0.8 : h * 0.92, bh = wide ? h * 0.58 : h * 0.26, most = 2 / 121 * 1.12, Y = (v) => y0 - (bh * v) / most;
          const vals = [real(k.own), 0, real(k.twice)];
          vals.forEach((v, i) => { shown[i] = M0H.near(shown[i], v, dt || 1); });
          [["a cycle vertex", CYAN], ["isolated", RED]].forEach(([s, col], i) => {
            const x = x0 + i * bw * 1.8, g = y0 - Y(shown[i]);
            c.fillStyle = rgba(col, 0.85); box(c, x, y0 - g, bw, g, 4); c.fill(); c.lineWidth = 1; c.strokeStyle = rgba(INK, 0.4); line(c, [x - 5, y0], [x + bw + 5, y0]);
            text(c, i ? "0" : say(k.own), x + bw / 2, y0 - g - fs * (i || !ui.v.x ? 0.8 : 0.8), fs, INK); text(c, s, x + bw / 2, y0 + fs * 1.1, fs * 0.88, rgba(INK, 0.8));
          });
          const right = x0 + bw * 2.8 + 8, y2 = Y(shown[2]);
          c.setLineDash([6, 5]); c.lineWidth = 2; c.strokeStyle = GOLD; line(c, [x0 - 8, y2], [right, y2]); c.setLineDash([]);
          text(c, `2F = ${say(k.twice)}`, right + 8, y2, fs, INK, { align: "left" });
          text(c, "average weight of neighbours on its own side", x0 - 6, wide ? h * 0.09 : h * 0.59, fs * 0.9, rgba(INK, 0.75), { align: "left", italic: true });
          const zero = k.row[0] === 0n, long = String(k.row[1]).length > 9;
          ui.read(zero ? `No weight on the isolated vertex: F = ${say(k.F)}, every vertex that counts is balanced, and the row is 0`
            : `Isolated weight ${say(k.x)}: F = ${say(k.F)}, below 1/121, and the row is ${long ? `about ${real(k.row).toFixed(6).replace("-", "−")}` : say(k.row)}`);
        },
      };
    },
  });
}
