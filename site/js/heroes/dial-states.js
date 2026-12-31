/* Post 5. The smallest machine that accepts exactly the rhythms of one program. A program is a word, one letter for the
   buffer each transfer uses, and a beat is a run of transfers with no buffer twice. After p transfers the machine is
   either between beats or inside one, and inside it must know only how many more transfers the beat could still take. */
{
  const WORDS = { one: "AAAAAAAA", two: "AABBAABB", four: "AABBCCDD", turn2: "ABABABAB", turn3: "ABCABCAB", turn4: "ABCDABCD", odd: "ABACABAD" };
  /** Where a beat that starts at transfer i (from 0) must end at the latest. */
  const far = (w, i) => { const s = new Set(); while (i < w.length && !s.has(w[i])) s.add(w[i++]); return i; };
  /** States: [p, room], room −1 between beats and otherwise the transfers the open beat could still take. */
  const machine = (w) => {
    const n = w.length, states = [], id = new Map(), add = (p, m) => { const k = p === n ? "end" : `${p},${m}`; if (!id.has(k)) { id.set(k, states.length); states.push(p === n ? [n, 0] : [p, m]); } return id.get(k); }, edges = [];
    add(0, -1); for (let i = 0; i < states.length; i++) { const [p, m] = states[i]; if (p === n) continue; if (m < 0) edges.push([i, add(p + 1, far(w, p) - p - 1), "o"]); else { edges.push([i, add(p, -1), "t"]); if (m) edges.push([i, add(p + 1, m - 1), "o"]); } }
    return { states, edges, id };
  };
  const formula = (w) => { let s = 2 * w.length; for (let i = 0; i < w.length; i++) for (let j = i + 1; j < w.length; j++) if (w[i] === w[j] && new Set(w.slice(i, j)).size === j - i) s += j - i - 1; return s; };
  const rhythm = (w, how) => { const cuts = []; let p = 0; while (p < w.length) { const q = how === "slow" ? p + 1 : far(w, p); cuts.push(q - p); p = q; } return cuts; };

  M0H.figure("dial-states", {
    shape: [1.8, 0.92],
    controls: {
      word: { type: "choice", label: "Program", options: [["one", "One buffer"], ["two", "2 in order"], ["four", "4 in order"], ["turn2", "2 in turn"], ["turn3", "3 in turn"], ["turn4", "4 in turn"], ["odd", "ABACABAD"]], value: "turn4" },
      how: { type: "choice", label: "Rhythm shown", options: [["fast", "Fastest"], ["slow", "One at a time"]], value: "fast" },
    },
    data: { WORDS, machine, formula, rhythm, far },
    make(ui) {
      "use strict";
      const { INK, GOLD, CYAN, VIOLET, rgba, line, dot, ring, text, clamp } = M0H;
      return {
        frame(c, w, h) {
          const word = WORDS[ui.v.word], M = machine(word), cuts = rhythm(word, ui.v.how), n = word.length, fs = clamp(w / 48, 12.5, 16), L = w * 0.06, S = w * 0.88, dx = S / n, r = Math.min(dx * 0.19, 13), base = h * 0.84, up = (h * 0.56) / 3.6, P = ([p, m]) => [L + p * dx, p === n ? base - up * 0.5 : m < 0 ? base : base - up * (m + 0.9)];
          let i = 0; cuts.forEach((k, b) => { c.fillStyle = rgba(b % 2 ? VIOLET : CYAN, 0.2); c.fillRect(L + i * dx + 3, h * 0.05, k * dx - 6, fs * 1.8); i += k; }); [...word].forEach((s, p) => text(c, s, L + (p + 0.5) * dx, h * 0.05 + fs * 0.95, fs * 1.1, INK));
          const path = new Set(); { let s = 0; cuts.forEach((k, b) => { for (let q = 0; q <= (b < cuts.length - 1 ? k : k - 1); q++) { const e = M.edges.findIndex(([a, , t]) => a === s && t === (q < k ? "o" : "t")); path.add(e); s = M.edges[e][1]; } }); }
          M.edges.forEach(([a, b, t], e) => { const p = P(M.states[a]), q = P(M.states[b]), on = path.has(e); c.lineWidth = on ? 3 : 1; c.strokeStyle = on ? GOLD : rgba(t === "t" ? VIOLET : INK, 0.34); const bend = t === "t" && Math.abs(p[1] - q[1]) > up ? dx * 0.16 : 0; c.beginPath(); c.moveTo(...p); c.quadraticCurveTo((p[0] + q[0]) / 2 + bend * 2, (p[1] + q[1]) / 2, ...q); c.stroke(); });
          for (const s of M.states) { const [x, y] = P(s), open = s[1] >= 0 && s[0] < n; c.fillStyle = "#07060f"; dot(c, x, y, r); c.lineWidth = 2; c.strokeStyle = s[0] === n ? GOLD : open ? INK : VIOLET; ring(c, x, y, r); if (open) text(c, String(s[1]), x, y + 1, Math.min(fs * 0.85, r * 1.5), INK); if (s[0] === n) ring(c, x, y, r * 0.6); }
          text(c, "between beats", L, base + r + fs * 0.9, fs * 0.85, VIOLET, { align: "left", italic: true }); text(c, "inside a beat, with room for this many more", L, h * 0.05 + fs * 3.1, fs * 0.88, rgba(INK, 0.75), { align: "left", italic: true });
          ui.read(`${word}: ${M.states.length} states. Rhythm shown: ${cuts.join(" + ")}, ${cuts.length} beats`);
        },
      };
    },
  });
}
