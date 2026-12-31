/* Post 5. One signed number seen from two places. A queue has q messages left over, a more arrive, and one place is
   on offer: d = q + a - 1. Its positive part is the new backlog and its negative part the empty place. Two parties
   who arrive at the hours q + a and 1 and leave together wait for those same two amounts, and together for |d|.
   Drop what does not fit, and the two accounts part. */
{
  const STREAM = [1, 0, 2, 0, 0, 3, 0, 0, 1, 0, 2, 2, 0, 0, 0, 1, 1, 0, 0, 3, 1, 0, 0, 0, 0, 2, 0, 1, 0, 0], LAP = STREAM.length;
  /** Every slot up to the last arrival given: what was left over, what came, the signed number, and what was dropped. */
  const run = (arrivals, clip) => {
    let q = 0, lost = 0;
    return arrivals.map((a) => {
      const d = q + a - 1, up = Math.max(d, 0), down = Math.max(-d, 0), row = { q, a, d, up, down, dot: q + a > 0, left: clip ? 0 : up };
      if (clip) lost += up;
      q = row.left; row.lost = lost;
      return row;
    });
  };
  /** Two parties arrive at hours x and y and leave together. */
  const meet = (x, y) => ({ leave: Math.max(x, y), a: Math.max(x, y) - x, b: Math.max(x, y) - y, beat: Math.abs(x - y) });

  M0H.figure("waiting-carry", {
    shape: [1.62, 0.74],
    controls: {
      none: { type: "button", label: "None arrives" }, one: { type: "button", label: "One" }, two: { type: "button", label: "Two" }, three: { type: "button", label: "Three" },
      clip: { type: "toggle", label: "Drop what does not fit", value: false },
    },
    data: { STREAM, run, meet },
    make(ui) {
      "use strict";
      const { INK, GOLD, CYAN, RED, rgba, line, dot, ring, box, text, clamp, near, ease } = M0H, BEAT = 1.7, BUTTONS = ["none", "one", "two", "three"];
      let skip = 0, since = 0, given = {}, pin = -1, over = -1, strip = null, shown = {}, clock = 0;
      const beats = (t) => (t - since) / BEAT, at = (t) => (((Math.floor(beats(t) + 1e-6) + skip) % LAP) + LAP) % LAP;
      const rows = () => run(STREAM.map((a, i) => given[i] ?? a), ui.v.clip);
      const add = (a) => { skip = (at(clock) + 1) % LAP; since = clock; given[skip] = a; pin = -1; ui.settle(0.8); };   // the slot starts now, so it is shown for a whole beat
      const sign = (d) => (d > 0 ? `+${d}` : d < 0 ? `−${-d}` : "0");
      const find = (x, y) => (strip && x !== null && x >= strip.x && x < strip.x + strip.u * LAP && y >= strip.y && y <= strip.y + strip.h ? Math.floor((x - strip.x) / strip.u) : -1);

      return {
        moves: true, still: BEAT * 5 + 1.2,
        change() { ui.settle(0.8); },
        press(k) { add(BUTTONS.indexOf(k)); },
        step: (t) => since + (Math.floor(beats(t) + 1e-6) + 1) * BEAT + 1e-6,
        hover(x, y) { const i = find(x, y); over = i >= 0 && i <= at(clock) ? i : -1; return over >= 0; },
        tap(x, y) { const i = find(x, y); pin = i >= 0 && i <= at(clock) && i !== pin ? i : -1; },
        key(name) {
          if ("0123".includes(name)) { add(+name); return true; }
          const by = { ArrowLeft: -1, ArrowRight: 1 }[name], last = at(clock);
          if (!by) return false;
          pin = clamp((pin < 0 ? last : pin) + by, 0, last); if (pin === last) pin = -1;
          return true;
        },
        frame(c, w, h, t, dt) {
          clock = t;
          const all = rows(), n = at(t), i = over >= 0 && over <= n ? over : pin >= 0 && pin <= n ? pin : n, s = all[i], m = meet(s.q + s.a, 1), wide = w > 620, fs = clamp(w / 48, 13, 17);
          const live = i === n, e = live && ui.moving() ? ease((beats(t) % 1) * 2.4) : 1;
          for (const k of ["up", "down"]) shown[k] = dt ? near(shown[k], s[k], dt, 9) : s[k];
          const pw = wide ? w / 2 : w, ph = wide ? h * 0.56 : h * 0.31, lost = ui.v.clip;

          // the queue: what was left over, what comes in, and the one place
          {
            const cy = ph * 0.6, px = pw * (wide ? 0.8 : 0.84), gap = Math.min(30, (pw * 0.62) / 7), r = gap * 0.36, inHand = s.q + s.a;
            text(c, "One voice in the picture", pw / 2, ph * 0.13, fs * 1.05, INK, { italic: true });
            c.lineWidth = 1.6; c.strokeStyle = s.dot ? rgba(INK, 0.55) : CYAN; box(c, px - gap * 0.7, cy - gap * 0.7, gap * 1.4, gap * 1.4, 5); c.stroke();
            text(c, "one place", px, cy + gap * 1.45, fs * 0.85, rgba(INK, 0.7));
            for (let k = 0; k < inHand; k++) {   // the first in line takes the place, the rest move up
              const isNew = k >= s.q, x = k === 0 ? px - (1 - e) * gap * 1.7 : px - gap * (1.7 + (k - 1) + (1 - e)), y = isNew ? cy - (1 - e) * ph * 0.3 : cy, spare = k > 0;
              const drop = lost && spare; c.globalAlpha = drop ? 1 - 0.65 * e : isNew ? 0.25 + 0.75 * e : 1;
              c.fillStyle = drop ? RED : spare ? GOLD : INK; dot(c, x, y + (drop ? e * gap * 0.9 : 0), r); c.globalAlpha = 1;
            }
            if (!s.dot) text(c, "empty", px, cy, fs * 0.72, CYAN, { italic: true });
            text(c, s.up ? `${s.up} ${lost ? "dropped" : "left over"}` : s.down ? "nothing to write" : "nobody left over", px - gap * 2.6, cy + gap * 1.45, fs * 0.95, s.up ? (lost ? "#ffb3c2" : GOLD) : s.down ? CYAN : rgba(INK, 0.7), { align: "right" });
          }

          // the two parties
          {
            const ox = wide ? pw : 0, oy = wide ? 0 : ph, x0 = ox + pw * (wide ? 0.13 : 0.12), unit = Math.min((pw * 0.7) / 6, 58), X = (v) => x0 + v * unit, ya = oy + ph * 0.42, yb = oy + ph * 0.66;
            text(c, "Two parties who leave together", ox + pw / 2, oy + ph * 0.13, fs * 1.05, INK, { italic: true });
            const hours = Math.max(5, Math.min(6, m.leave));
            for (let k = 0; k <= hours; k++) { c.lineWidth = 1; c.strokeStyle = "rgba(245,241,232,.12)"; line(c, [X(k), oy + ph * 0.28], [X(k), oy + ph * 0.8]); text(c, String(k), X(k), oy + ph * 0.88, fs * 0.8, rgba(INK, 0.55)); }
            text(c, "hour", X(hours) + unit * 0.55, oy + ph * 0.88, fs * 0.8, rgba(INK, 0.55), { italic: true });
            const cap = (v) => Math.min(v, hours);
            c.setLineDash([4, 5]); c.lineWidth = 1.6; c.strokeStyle = rgba(INK, 0.7); line(c, [X(cap(m.leave)), oy + ph * 0.28], [X(cap(m.leave)), oy + ph * 0.8]); c.setLineDash([]);
            for (const [name, v, wait, y, col] of [["A", s.q + s.a, shown.down, ya, CYAN], ["B", 1, shown.up, yb, GOLD]]) {
              text(c, name, x0 - fs * 1.3, y, fs * 1.1, INK);
              c.lineWidth = 3; c.strokeStyle = rgba(INK, 0.85); line(c, [X(0), y], [X(cap(v)), y]); c.fillStyle = INK; dot(c, X(cap(v)), y, 5.5);
              if (wait > 0.02) { c.lineWidth = 9; c.strokeStyle = rgba(col, 0.75); c.lineCap = "butt"; line(c, [X(cap(v)) + 6, y], [X(cap(v + wait)), y]); c.lineCap = "round"; }
            }
            if (s.down) text(c, "A waits 1", X(1) + 12, ya, fs * 0.95, CYAN, { align: "left" });
            if (s.up) text(c, `B waits ${s.up}`, X(1 + Math.min(s.up, hours - 1) / 2), yb + fs * 1.25, fs * 0.95, GOLD);
          }

          // every slot so far: the signed number as a bar, the dot that is written, and the beat
          const top = wide ? h * 0.6 : h * 0.64, left = w * (wide ? 0.13 : 0.17), u = (w * 0.97 - left) / LAP, most = Math.max(3, ...all.map((r) => r.up)), room = h - top, mid = top + room * 0.5, unit = (room * 0.4) / most;
          strip = { x: left, y: top, u, h: room };
          c.lineWidth = 1; c.strokeStyle = rgba(INK, 0.4); line(c, [left, mid], [left + u * LAP, mid]);
          all.slice(0, n + 1).forEach((r, k) => {
            const x = left + k * u;
            if (k === i) { c.fillStyle = "rgba(245,241,232,.1)"; c.fillRect(x, top, u, room); }
            if (r.up) { c.fillStyle = lost ? RED : GOLD; c.fillRect(x + 1.5, mid - r.up * unit, u - 3, r.up * unit); }
            if (r.down) { c.fillStyle = CYAN; c.fillRect(x + 1.5, mid, u - 3, Math.min(unit, room * 0.12)); }
            if (r.dot) { c.fillStyle = INK; dot(c, x + u / 2, top + room * 0.76, Math.min(4.2, u * 0.3)); } else { c.lineWidth = 1; c.strokeStyle = rgba(CYAN, 0.8); ring(c, x + u / 2, top + room * 0.76, Math.min(4, u * 0.28)); }
            if (u > 13 || k === i) text(c, String(r.up + r.down), x + u / 2, top + room * 0.92, Math.min(fs * 0.85, 14), rgba(INK, k === i ? 1 : 0.65));
          });
          for (const [s2, y, col] of [[lost ? "dropped" : "backlog", mid - room * 0.2, lost ? "#ffb3c2" : GOLD], ["empty", mid + room * 0.07, CYAN], ["written", top + room * 0.76, INK], ["beat", top + room * 0.92, rgba(INK, 0.75)]]) text(c, s2, left - 8, y, fs * 0.85, col, { align: "right" });

          const sum = `${s.q} left over + ${s.a} new − 1 place = ${sign(s.d)}`;
          ui.read(lost ? `${sum}. ${s.lost} message${s.lost === 1 ? "" : "s"} lost so far, and the dots do not show it` : `${sum}. Backlog ${s.up}, empty places ${s.down}. A waits ${m.a}, B waits ${m.b}, and the beat is ${m.beat}`);
        },
      };
    },
  });
}
