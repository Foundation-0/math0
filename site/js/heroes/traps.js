/* Post 3. The trap blocks G(16,8). Each ridge is one hidden block of eight bits: across is the number of
   bits that match the hidden answer, up is the defect the checker reports, 0 only when all eight match.
   Two copies of one simple search run side by side from the same starts. It flips one bit at a time, keeps
   a flip that lowers the defect and restarts when no flip helps. They differ only in what a restart
   throws away. One evaluation is one flip tried. This is a model of the idea; it is not Verge. */
M0H.add((ui) => {
  "use strict";
  const { INK, GOLD, VIOLET, RED, rgba, line, dot } = M0H, K = 16, S = 8;
  const defect = (n) => (n === S ? 0 : n >= 6 ? S + 1 - n : 2 + n);
  // the drawn curve passes through the nine true values; between them it is only a guide for the eye
  const height = (x) => { const i = Math.min(S - 1, Math.floor(x)), f = x - i, e = f * f * (3 - 2 * f); return defect(i) + (defect(i + 1) - defect(i)) * e; };
  const rng = (a) => () => { a = (a + 0x6d2b79f5) >>> 0; let x = Math.imul(a ^ (a >>> 15), a | 1); x ^= x + Math.imul(x ^ (x >>> 7), x | 61); return ((x ^ (x >>> 14)) >>> 0) / 4294967296; };

  function search(seed, keeps) {
    const R = rng(seed), bits = Array.from({ length: K }, () => Array(S).fill(0)), n = Array(K).fill(0), at = Array(K).fill(0);
    const s = { keeps, n, at, evals: 0, restarts: 0, best: 0, flash: 0, solved: () => n.filter((x) => x === S).length };
    let todo = [], moved = false;
    const deal = (all) => { for (let b = 0; b < K; b++) if (all || n[b] < S) { for (let i = 0; i < S; i++) bits[b][i] = R() < 0.5 ? 1 : 0; n[b] = bits[b].reduce((x, y) => x + y, 0); } };
    const sweep = () => {
      todo = []; moved = false;
      for (let b = 0; b < K; b++) if (n[b] < S) for (let i = 0; i < S; i++) todo.push([b, i]);
      for (let i = todo.length - 1; i > 0; i--) { const j = Math.floor(R() * (i + 1)); [todo[i], todo[j]] = [todo[j], todo[i]]; }
    };
    s.step = () => {
      if (s.solved() === K) return false;
      if (!todo.length) { if (!moved) { s.best = Math.max(s.best, s.solved()); s.restarts++; s.flash = 1; deal(!keeps); } sweep(); }
      const [b, i] = todo.pop() || [0, 0];
      if (n[b] === S) return true;
      s.evals++;
      const to = n[b] + (bits[b][i] ? -1 : 1);
      if (defect(to) < defect(n[b])) { bits[b][i] ^= 1; n[b] = to; moved = true; s.best = Math.max(s.best, s.solved()); }
      return true;
    };
    deal(true); sweep(); s.at = n.slice();
    return s;
  }
  let seed = 7, pair = [], owed = 0, rest = 0;
  const start = () => {
    pair = [search(seed, true), search(seed, false)]; owed = rest = 0;
    if (M0H.reduced) for (let i = 0; i < 2500; i++) pair.forEach((s) => { s.step(); s.flash = 0; });   // no motion: show a later moment
  };
  start();
  ui.choice("Search", ["New start"], () => { seed++; start(); ui.restart(); }, -1);

  function panel(c, s, x0, y0, w, h, title, dt) {
    const top = y0 + h * 0.52, deep = h * 0.38, unit = h * 0.04;
    s.flash = Math.max(0, s.flash - dt * 2.2);
    for (let b = 0; b < K; b++) {
      const z = b / (K - 1), half = w * (0.33 + 0.13 * z), mid = x0 + w / 2, base = top + deep * z ** 1.15, up = unit * (0.75 + 0.5 * z);
      const X = (v) => mid - half + (2 * half * v) / S, Y = (v) => base - height(v) * up, ok = s.n[b] === S;
      s.at[b] += (s.n[b] - s.at[b]) * (dt || !M0H.reduced ? Math.min(1, dt * 11) : 1);
      const trace = () => { c.beginPath(); for (let v = 0; v <= S; v += 0.125) c.lineTo(X(v), Y(v)); };
      trace(); c.lineTo(X(S), base + unit * 1.6); c.lineTo(X(0), base + unit * 1.6); c.closePath(); c.fillStyle = "rgba(7,6,15,.86)"; c.fill();
      const g = c.createLinearGradient(X(0), 0, X(S), 0), a = 0.35 + 0.5 * z;
      if (ok) { g.addColorStop(0, rgba(GOLD, a * 0.45)); g.addColorStop(1, rgba(GOLD, 1)); }
      else { g.addColorStop(0, rgba(RED, a)); g.addColorStop(0.62, rgba(VIOLET, a)); g.addColorStop(1, rgba(GOLD, a)); }
      trace(); c.strokeStyle = g; c.lineWidth = ok ? 2 : 1.3; c.stroke();
      if (s.flash) { c.strokeStyle = rgba(RED, 0.8 * s.flash); c.lineWidth = 1 + 3 * s.flash; if (!s.keeps || !ok) c.stroke(); }
      const px = X(s.at[b]), py = Y(s.at[b]), r = 2.4 + 2.6 * z;
      c.fillStyle = rgba(ok ? GOLD : INK, 0.18); dot(c, px, py - r * 0.6, r * 2.6);
      c.fillStyle = ok ? GOLD : INK; dot(c, px, py - r * 0.6, r);
    }
    const fs = Math.max(13, Math.min(19, w / 26)), num = (v) => v.toLocaleString("en-GB");
    c.textAlign = "center"; c.textBaseline = "alphabetic";
    c.font = `italic ${fs}px KaTeX_Main, serif`; c.fillStyle = INK; c.fillText(title, x0 + w / 2, y0 + fs * 1.3);
    c.font = `${fs * 0.82}px KaTeX_Main, serif`; c.fillStyle = "rgba(245,241,232,.75)";
    c.fillText(`${num(s.evals)} evaluations, ${num(s.restarts)} restarts`, x0 + w / 2, y0 + fs * 2.5);
    c.fillStyle = GOLD; c.fillText(`${s.solved()} of ${K} solved now, ${s.best} at best`, x0 + w / 2, y0 + fs * 3.6);
    c.font = `${Math.max(11, fs * 0.7)}px KaTeX_Main, serif`; c.fillStyle = "rgba(245,241,232,.6)";
    c.textAlign = "left"; c.fillText("trap: no bit matches", x0 + w * 0.04, y0 + h * 0.965); c.textAlign = "right"; c.fillText("answer: all eight match", x0 + w * 0.96, y0 + h * 0.965);
  }

  return {
    still: 1,
    frame(c, w, h, t, dt) {
      owed += dt * Math.min(260, 60 + t * 22);
      for (; owed >= 1; owed--) pair.forEach((s) => s.step());
      if (pair[0].solved() === K) { rest += dt; if (rest > 7) { seed++; start(); } }
      const wide = w > 680, pw = wide ? w / 2 : w, ph = wide ? h : h / 2;
      panel(c, pair[0], 0, 0, pw, ph, "A restart keeps solved blocks", dt);
      panel(c, pair[1], wide ? pw : 0, wide ? 0 : ph, pw, ph, "A restart discards every block", dt);
      if (wide) { c.lineWidth = 1; c.strokeStyle = "rgba(245,241,232,.14)"; line(c, [w / 2, h * 0.06], [w / 2, h * 0.94]); }
      ui.read(pair[0].solved() === K ? `All 16 blocks solved after ${pair[0].evals.toLocaleString("en-GB")} evaluations when solved blocks are kept` : "Gold ridges are solved blocks");
    },
  };
});
