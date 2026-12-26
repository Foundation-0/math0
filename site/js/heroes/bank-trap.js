/* Post 5. A memory of 32 banks, each busy for 32 cycles after an access, read at a fixed stride. The plain map keeps the
   last five bits of the address, the other folds three groups of five together with XOR. Folding rescues the strides
   that are multiples of 32 and breaks the ones next to them, where the groups are copies of each other and cancel. */
{
  const BANKS = 32, COUNT = 1024, MAPS = { low: (x) => x & 31, xor: (x) => (x ^ (x >> 5) ^ (x >> 10)) & 31 };
  /** Cycles lost per access when one access is issued per cycle and a busy bank makes everything wait. */
  const stalls = (map, s, n = COUNT) => { const free = Array(BANKS).fill(0); let t = 0; for (let i = 0; i < n; i++) { const b = MAPS[map](i * s); t = Math.max(t, free[b]); free[b] = t + BANKS; t++; } return (t - n) / n; };
  const reach = (map, s) => new Set(Array.from({ length: BANKS }, (_, i) => MAPS[map](i * s))).size;

  M0H.figure("bank-trap", {
    shape: [1.75, 0.8],
    controls: {
      map: { type: "choice", label: "Bank", options: [["low", "Last five bits"], ["xor", "XOR of three groups"]], value: "xor" },
      s: { type: "range", label: "Stride", min: 1, max: 66, step: 1, value: 33 },
      pad: { type: "button", label: "Plain map, odd stride" },
    },
    data: { MAPS, stalls, reach },
    make(ui) {
      "use strict";
      const { INK, GOLD, CYAN, RED, GREEN, rgba, line, box, text, clamp, plot } = M0H, all = Object.fromEntries(Object.keys(MAPS).map((m) => [m, Array.from({ length: 67 }, (_, s) => (s ? stalls(m, s) : 0))]));
      return {
        press() { ui.set("map", "low"); ui.set("s", ui.v.s % 2 ? ui.v.s : Math.min(ui.v.s + 1, 65)); },
        frame(c, w, h) {
          const { map, s } = ui.v, big = w > 620, fs = clamp(w / 48, 12.5, 16), side = Math.min(w * (big ? 0.36 : 0.62), h * (big ? 0.66 : 0.42)), gx = big ? w * 0.08 : (w - side) / 2 + fs, gy = h * (big ? 0.12 : 0.06), u = side / BANKS, f = MAPS[map];
          // which bank each of the first 32 accesses finds
          text(c, "bank", gx, gy - fs * 0.8, fs * 0.9, rgba(INK, 0.7), { align: "left", italic: true }); c.fillStyle = rgba(INK, 0.045); c.fillRect(gx, gy, side, side);
          c.lineWidth = 1; c.strokeStyle = rgba(INK, 0.1); for (let k = 0; k <= 32; k += 8) { line(c, [gx, gy + k * u], [gx + side, gy + k * u]); line(c, [gx + k * u, gy], [gx + k * u, gy + side]); }
          for (const k of [0, 8, 16, 24]) text(c, String(k), gx - fs * 0.6, gy + side - (k + 0.5) * u, fs * 0.8, rgba(INK, 0.65), { align: "right" });
          const seen = Array(BANKS).fill(0); for (let i = 0; i < BANKS; i++) { const b = f(i * s), again = seen[b]++; c.fillStyle = again ? RED : CYAN; c.fillRect(gx + i * u + 0.5, gy + side - (b + 1) * u + 0.5, u - 1, u - 1); }
          text(c, "the first 32 accesses", gx + side / 2, gy + side + fs * 0.95, fs * 0.9, rgba(INK, 0.7), { italic: true });
          // the cost of every stride under this map
          const px = w * (big ? 0.55 : 0.12), py = big ? gy : gy + side + fs * 3.6, pw = w * 0.96 - px, ph = big ? side : h * 0.2, [X, Y] = plot(c, { x: px, y: py, w: pw, h: ph, xs: [0, 67], ys: [0, 32], xt: [1, 16, 32, 48, 64].map((v) => [v, String(v)]), yt: [0, 10, 20, 30].map((v) => [v, String(v)]), xl: "stride", yl: "cycles lost per access", fs }), bw = Math.max(1.5, (pw / 67) * 0.66);
          for (let k = 1; k <= 66; k++) { const v = all[map][k], other = all[map === "low" ? "xor" : "low"][k]; c.fillStyle = rgba(INK, 0.17); if (other > 0.005) c.fillRect(X(k) - bw / 2, Y(other), bw, Y(0) - Y(other)); c.fillStyle = k === s ? GOLD : v > 1 ? RED : CYAN; c.fillRect(X(k) - bw / 2, Math.min(Y(v), Y(0) - 1.5), bw, Math.max(1.5, Y(0) - Y(v))); }
          c.fillStyle = GOLD; c.beginPath(); c.moveTo(X(s), Y(all[map][s]) - 4); c.lineTo(X(s) - 4, Y(all[map][s]) - 11); c.lineTo(X(s) + 4, Y(all[map][s]) - 11); c.fill();
          // the address of access 21 in groups of five bits
          const i = 21, x = i * s, bits = x.toString(2).padStart(15, "0").match(/.{5}/g), y = h * (big ? 0.93 : 0.945), g = fs * 3.5, parts = map === "xor" ? bits : [bits[2]], x0 = big ? gx : w * 0.05;
          text(c, `access 21, address ${x}`, x0, y - fs * 1.6, fs * 0.9, rgba(INK, 0.75), { align: "left", italic: true });
          bits.forEach((b, k) => { const on = map === "xor" || k === 2; box(c, x0 + k * g, y - fs * 0.8, g - 5, fs * 1.6, 4); c.fillStyle = rgba(on ? CYAN : INK, on ? 0.16 : 0.05); c.fill(); text(c, b, x0 + k * g + g / 2 - 2.5, y, fs * 0.95, on ? INK : rgba(INK, 0.45)); });
          text(c, `${parts.length > 1 ? "XOR gives" : "keeps"} ${f(x).toString(2).padStart(5, "0")}, bank ${f(x)}`, x0 + 3 * g + 4, y, fs * 0.95, GOLD, { align: "left" });
          const v = all[map][s], r = reach(map, s), good = v < 0.005; ui.read(`Stride ${s}: the first 32 accesses reach ${r} bank${r > 1 ? "s" : ""} and ${good ? "nothing waits" : `${v.toFixed(2)} cycles are lost per access`}`); if (good) { c.fillStyle = GREEN; c.beginPath(); c.arc(gx + side - fs * 0.7, gy - fs * 0.8, 4.5, 0, Math.PI * 2); c.fill(); }
        },
      };
    },
  });
}
