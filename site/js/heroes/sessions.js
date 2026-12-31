/* Post 4. The 98 logged sessions, one mark each, sorted by model or by subject. The counts are those of the
   published log (data/boundary_stats_98.json in ahrazzle/ant-router). The two groupings come from separate
   tables, so a mark in one view is not a particular mark in the other. */
{
  const BY = {   // name, clean pass, fallback, hard stop
    model: [["Opus 5.6", 64, 16, 4], ["Sonnet 5.6", 12, 2, 0]],
    subject: [
      ["Systems engineering", 18, 0, 0], ["Spectral graph theory", 14, 0, 0], ["Odd-girth graph problems", 13, 0, 0], ["Lean 4 outside cryptography", 8, 0, 0], ["Simplex and quadrilateral geometry", 4, 0, 0],
      ["Ten other subjects", 19, 5, 0], ["Frontier number theory", 0, 5, 0], ["Polytope volume, shift rank", 0, 2, 3], ["Finite fields", 0, 2, 0], ["Tensor rank", 0, 2, 0], ["Masked prompt", 0, 1, 1], ["No stated subject", 0, 1, 0],
    ],
  };

  M0H.figure("sessions", {
    shape: [1.7, 0.8],
    controls: { by: { type: "choice", label: "Sort the sessions", options: [["subject", "By subject"], ["model", "By model"]], value: "subject" } },
    data: { BY },
    make(ui) {
      "use strict";
      const { INK, GOLD, CYAN, VIOLET, RED, rgba, box, line, text, dot } = M0H, KINDS = [["clean pass", CYAN], ["fallback", GOLD], ["hard stop", RED]];
      let rows = [], over = -1, held = -1, fade = 1;   // the row under the pointer, and the row tapped

      return {
        change() { fade = M0H.reduced ? 1 : 0; over = held = -1; ui.settle(0.6); },
        hover(x, y) { over = x === null ? -1 : rows.findIndex(([a, b]) => y >= a && y < b); return false; },
        tap(x, y) { const i = rows.findIndex(([a, b]) => y >= a && y < b); held = i === held ? -1 : i; },
        frame(c, w, h, t, dt) {
          const lit = over < 0 ? held : over;
          const list = BY[ui.v.by], wide = w > 620, fs = M0H.clamp(w / 52, 12, 16), top = fs * 3.4, name = wide ? w * 0.33 : w * 0.04, right = w * (wide ? 0.88 : 0.84);
          fade = Math.min(1, fade + dt / 0.5);
          // the key
          let x = wide ? name : w * 0.04;
          KINDS.forEach(([s, col], k) => { mark(c, x + 6, fs * 1.5, 5.5, k, 1); text(c, s, x + 18, fs * 1.5 + 0.5, fs * 0.95, INK, { align: "left" }); x += c.measureText(s).width + 44; });
          const per = ui.v.by === "model" ? 22 : 25, tall = list.map((r) => Math.max(1, Math.ceil((r[1] + r[2] + r[3]) / per))), units = tall.reduce((a, b) => a + b, 0) + list.length * (wide ? 0.45 : 1.25), u = Math.min((h - top - fs) / units, wide ? 34 : 24), step = Math.min((right - name) / per, u * 1.05), r = Math.min(step, u) * 0.36;
          let y = top + (h - top - fs - u * units) / 2;
          rows = [];
          list.forEach(([label, ...n], i) => {
            const all = n[0] + n[1] + n[2], start = y;
            if (!wide) { text(c, label, name, y + u * 0.45, fs * 0.95, lit === i ? INK : rgba(INK, 0.8), { align: "left" }); y += u * 0.95; }
            const deep = tall[i] * u;
            if (lit === i) { c.fillStyle = "rgba(245,241,232,.06)"; c.fillRect(0, start - u * 0.1, w, y + deep - start + u * 0.2); }
            if (wide) text(c, label, name - 16, y + deep / 2, fs, lit === i ? INK : rgba(INK, 0.8), { align: "right" });
            const last = Math.min(all, per);
            for (let k = 0; k < all; k++) mark(c, name + ((k % per) + 0.5) * step, y + (Math.floor(k / per) + 0.5) * u, r, k < n[0] ? 0 : k < n[0] + n[1] ? 1 : 2, fade);
            text(c, `${n[0]} of ${all}`, name + last * step + 12, y + (tall[i] > 1 ? 0.5 : deep / u / 2) * u, fs * 0.95, lit === i ? INK : rgba(INK, 0.75), { align: "left" });
            y += deep + u * (wide ? 0.45 : 0.3); rows.push([start - u * 0.15, y - u * 0.15]);
          });
          const sum = (k) => list.reduce((s, q) => s + q[k], 0), at = list[lit];
          ui.read(at ? `${at[0]}: ${at[1]} clean, ${at[2]} fell back, ${at[3]} stopped` : `${sum(1) + sum(2) + sum(3)} sessions: ${sum(1)} ran clean, ${sum(2)} fell back, ${sum(3)} ended in a hard stop`);
        },
      };
      /** One session. The shape says what the colour says: a disc, a ring, a cross. */
      function mark(c, x, y, r, kind, a) {
        c.globalAlpha = a;
        if (kind === 0) { c.fillStyle = rgba(CYAN, 0.85); dot(c, x, y, r); }
        else if (kind === 1) { c.lineWidth = Math.max(2, r * 0.45); c.strokeStyle = GOLD; M0H.ring(c, x, y, r * 0.85); }
        else { c.lineWidth = Math.max(2.4, r * 0.5); c.strokeStyle = RED; line(c, [x - r * 0.75, y - r * 0.75], [x + r * 0.75, y + r * 0.75]); line(c, [x - r * 0.75, y + r * 0.75], [x + r * 0.75, y - r * 0.75]); }
        c.globalAlpha = 1;
      }
    },
  });
}
