/* Post 5. How long should a character be? The cost of a sparse picture for every block length up to 64 places, exactly.
   Dots come as a two-state chain: a share p of places hold a dot and β is how much the next place copies the last.
   C = 20 voices, all alike (shared) or independent. The two-level code sends the character as it is; the counting code
   sends how many dots it has and which of the characters with that many it is. */
{
  const C = 20, TOP = 64;
  const upTo = (n) => { let k = 0; while (1n << BigInt(k) < n) k++; return k; };   // ⌈log₂ n⌉
  const BITS = [[]]; { let row = [1n]; for (let m = 1; m <= TOP; m++) { row = Array.from({ length: m + 1 }, (_, i) => (row[i - 1] || 0n) + (row[i] || 0n)); BITS.push(row.map((v, k) => (k ? upTo(BigInt(m)) + upTo(v) : 0))); } }
  /** The cost per place of every block length m = 1 … 64 (index 0 unused). */
  const costs = ({ code, p, beta, shared }) => {
    const s = 1 - p, r = 1 - p * (1 - beta), s0 = shared ? s : s ** C, r0 = 1 - (1 - s0) * (1 - beta), out = [NaN];
    let quiet = [s], loud = [0, p];   // the weight so far, by the last place
    for (let m = 1; m <= TOP; m++) {
      if (m > 1) { const q = [], l = []; for (let k = 0; k <= m; k++) { const a = quiet[k] || 0, b = loud[k] || 0, a1 = quiet[k - 1] || 0, b1 = loud[k - 1] || 0; q[k] = a * r + b * (1 - p) * (1 - beta); l[k] = a1 * p * (1 - beta) + b1 * (p + beta * (1 - p)); } quiet = q; loud = l; }
      const f0 = s0 * r0 ** (m - 1), q = s * r ** (m - 1);
      const pay = code === "two" ? (1 - q) * m : BITS[m].reduce((t, bits, k) => t + bits * ((quiet[k] || 0) + (loud[k] || 0)), 0);
      out.push((1 / C + 1 - f0 + pay) / m);
    }
    return out;
  };
  /** Lambert's formula for the two-level code when a whole line is never empty; null when the code never wins. */
  const lambert = ({ p, beta }) => { const s = 1 - p, r = 1 - p * (1 - beta), la = -Math.log(r), z = -0.5 * Math.sqrt(((1 + 1 / C) * la * r) / s); if (z < -1 / Math.E) return null; let y = 0; for (let i = 0; i < 200; i++) y = z * Math.exp(-y); return (-2 / la) * y; };

  M0H.figure("block-cost", {
    shape: [1.75, 0.92],
    controls: {
      code: { type: "choice", label: "Code", options: [["two", "Two levels"], ["rank", "Count, then which"]], value: "two" },
      p: { type: "range", label: "Dots", min: 1, max: 40, step: 1, value: 5, show: (v) => `${v}%` },
      beta: { type: "range", label: "Clumping", min: 0, max: 0.9, step: 0.1, value: 0, show: (v) => v.toFixed(1) },
      shared: { type: "toggle", label: "All voices together", value: false },
      dip: { type: "button", label: "A second dip" },
    },
    data: { costs, lambert, TOP },
    make(ui) {
      "use strict";
      const { INK, GOLD, CYAN, VIOLET, RED, rgba, line, dot, ring, text, clamp, plot, path } = M0H;
      return {
        press() { ui.set("code", "rank"); ui.set("p", 15); ui.set("beta", 0); ui.set("shared", false); },
        frame(c, w, h) {
          const o = { code: ui.v.code, p: ui.v.p / 100, beta: ui.v.beta, shared: ui.v.shared }, J = costs(o), fs = clamp(w / 48, 12.5, 16), top = clamp(Math.max(...J.slice(2)) * 1.05, 1.1, 2), best = J.reduce((a, v, m) => (m && v < J[a] ? m : a), 1), pows = [2, 4, 8, 16, 32, 64], win = pows.reduce((a, m) => (J[m] < J[a] ? m : a)), first = pows.find((m, i) => i === 5 || J[pows[i + 1]] > J[m]);
          const px = w * 0.09, pw = w * 0.87, [X, Y] = plot(c, { x: px, y: h * 0.12, w: pw, h: h * 0.7, xs: [0, 6], ys: [0, top], xt: [1, ...pows].map((m) => [Math.log2(m), String(m)]), yt: [0, 0.25, 0.5, 0.75, 1, 1.5].filter((v) => v <= top).map((v) => [v, String(v)]), xl: "places in one character", yl: "bits for each place", fs });
          c.lineWidth = 1.5; c.setLineDash([6, 5]); c.strokeStyle = rgba(RED, 0.8); line(c, [X(0), Y(1)], [X(6), Y(1)]); c.setLineDash([]); text(c, "sending every place as it is", X(6), Y(1) - fs * 0.8, fs * 0.88, "#ffb3c2", { align: "right" });
          c.save(); c.beginPath(); c.rect(px - 8, h * 0.12 - 8, pw + 16, h * 0.7 + 8); c.clip();
          path(c, J.slice(1).map((v, i) => [X(Math.log2(i + 1)), Y(v)])); c.lineWidth = 2.2; c.strokeStyle = o.code === "two" ? CYAN : VIOLET; c.stroke(); c.fillStyle = rgba(INK, 0.55); J.forEach((v, m) => { if (m && !pows.includes(m)) dot(c, X(Math.log2(m)), Y(v), 2); });
          for (const m of pows) { c.fillStyle = m === win ? GOLD : INK; dot(c, X(Math.log2(m)), Y(J[m]), m === win ? 7 : 4.5); } c.restore();
          if (first !== win) { c.lineWidth = 2; c.strokeStyle = RED; ring(c, X(Math.log2(first)), Y(J[first]), 11); text(c, "stopping here is too soon", X(Math.log2(first)), Y(J[first]) + fs * 1.9, fs * 0.92, "#ffb3c2"); }
          const la = o.code === "two" && !o.shared ? lambert(o) : null; if (la !== null && la >= 1 && la <= 64) { c.lineWidth = 1.4; c.setLineDash([3, 4]); c.strokeStyle = rgba(GOLD, 0.8); line(c, [X(Math.log2(la)), Y(0)], [X(Math.log2(la)), Y(Math.min(top, J[Math.max(1, Math.round(la))] * 0.92))]); c.setLineDash([]); text(c, `formula: ${la.toFixed(2)}`, X(Math.log2(la)) + 7, Y(top * 0.05), fs * 0.9, GOLD, { align: "left" }); }
          const say = (m) => J[m].toFixed(4);
          ui.read(first !== win ? `4, 8, 16, 32, 64 places cost ${[4, 8, 16, 32, 64].map(say).join(", ")}. A search that stops when doubling gets worse stops at ${first}, and ${win} is better` : J[best] < 1 ? `Best length ${best} at ${say(best)} bits a place. Among powers of two it is ${win}, at ${say(win)}` : `No length beats sending every place as it is. The nearest is ${best}, at ${say(best)}`);
        },
      };
    },
  });
}
