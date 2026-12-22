/* math0 · heroes.js: the frame around the figure that opens each blog post.
   A post names its figure in frontmatter (hero: figure: NAME) and the page loads js/heroes/NAME.js,
   which calls M0H.add(ui => ({ still, frame(c, w, h, t, dt) })). This file sizes the canvas to the screen,
   runs the clock only while the figure is in view, and adds the pause button, the choices and dragging. */
window.M0H = (() => {
  "use strict";
  const TAU = Math.PI * 2, reduce = window.matchMedia("(prefers-reduced-motion: reduce)");
  const H = {
    TAU, INK: "#f5f1e8", GOLD: "#ffd166", CYAN: "#67e8f9", VIOLET: "#c4a1ff", RED: "#ff6b8b", GREEN: "#9be564", reduced: reduce.matches,
    ease: (x) => { x = Math.max(0, Math.min(1, x)); return x * x * (3 - 2 * x); },
    rgb(hex) { const n = parseInt(hex.slice(1), 16); return [n >> 16, (n >> 8) & 255, n & 255]; },
    rgba(hex, a) { return `rgba(${H.rgb(hex)},${a})`; },
    mix(a, b, e) { const p = H.rgb(a), q = H.rgb(b); return `rgb(${p.map((x, i) => Math.round(x + (q[i] - x) * e))})`; },
    line(c, a, b) { c.beginPath(); c.moveTo(a[0], a[1]); c.lineTo(b[0], b[1]); c.stroke(); },
    dot(c, x, y, r) { c.beginPath(); c.arc(x, y, Math.max(0, r), 0, TAU); c.fill(); },
    /** A point of space on the canvas: turned by yaw, seen from above by pitch, in perspective. Returns [x, y, scale]. */
    view(w, h, size, yaw, pitch, far = 4.2) {
      const cy = Math.cos(yaw), sy = Math.sin(yaw), cp = Math.cos(pitch), sp = Math.sin(pitch);
      return ([x, y, z]) => {
        const x1 = cy * x - sy * z, z1 = sy * x + cy * z, y1 = cp * y + sp * z1, z2 = cp * z1 - sp * y, k = far / (far + z2);
        return [w / 2 + x1 * k * size, h / 2 - y1 * k * size, k];
      };
    },
  };

  H.add = (make) => {
    const fig = document.querySelector("figure.opener"), cv = fig && fig.querySelector("canvas"), c = cv && cv.getContext("2d");
    if (!c) return;
    const bar = fig.querySelector(".opener-bar"), out = fig.querySelector(".opener-read");
    let w = 0, h = 0, t = 0, last = 0, raf = 0, seen = true, playing = !reduce.matches, shown = "";
    const ui = {
      yaw: 0, pitch: 0,
      read(text) { if (text !== shown) out.textContent = shown = text; },
      restart() { t = playing ? 0 : hero.still; paint(0); },
      /** A row of buttons, one pressed at a time. Returns a function that presses one. */
      choice(label, names, pick, first = 0) {
        const box = document.createElement("div");
        box.className = "opener-choice"; box.setAttribute("role", "group"); box.setAttribute("aria-label", label);
        const press = (i) => [...box.children].forEach((b, j) => b.setAttribute("aria-pressed", String(i === j)));
        names.forEach((name, i) => {
          const b = document.createElement("button");
          b.type = "button"; b.textContent = name; b.onclick = () => { press(i); pick(i); };
          box.append(b);
        });
        bar.append(box); press(first);
        return press;
      },
    };
    const play = document.createElement("button");
    play.type = "button"; play.className = "opener-play";
    const label = () => { play.textContent = playing ? "Pause" : "Play"; };
    play.onclick = () => { playing = !playing; label(); wake(); };
    bar.append(play); label();

    const hero = make(ui);
    t = playing ? 0 : hero.still;
    function paint(dt) {
      if (!w) return;
      c.setTransform(cv.width / w, 0, 0, cv.height / h, 0, 0);
      c.clearRect(0, 0, w, h); c.lineCap = "round"; c.lineJoin = "round";
      hero.frame(c, w, h, t, dt);
    }
    function tick(now) {
      raf = 0;
      if (!playing || !seen || document.hidden) return;
      const dt = Math.max(0, Math.min(0.05, (now - last) / 1000)); last = now; t += dt;
      paint(dt); raf = requestAnimationFrame(tick);
    }
    function wake() { if (!raf && playing && seen && !document.hidden) { last = performance.now(); raf = requestAnimationFrame(tick); } }
    function size() {
      const d = Math.min(2, window.devicePixelRatio || 1), W = cv.clientWidth, Hh = cv.clientHeight;
      if (W === w && Hh === h && cv.width === Math.round(W * d)) return;
      w = W; h = Hh; cv.width = Math.round(w * d); cv.height = Math.round(h * d); paint(0);
    }
    new ResizeObserver(size).observe(cv);
    window.addEventListener("resize", size);
    new IntersectionObserver((e) => { seen = e[e.length - 1].isIntersecting; wake(); }).observe(cv);
    document.addEventListener("visibilitychange", wake);
    if (document.fonts) document.fonts.ready.then(() => paint(0));

    if (hero.turns) {
      let from = null;
      cv.classList.add("turns");
      cv.addEventListener("pointerdown", (e) => { from = [e.clientX, e.clientY, ui.yaw, ui.pitch]; cv.setPointerCapture(e.pointerId); });
      cv.addEventListener("pointermove", (e) => {
        if (!from) return;
        ui.yaw = from[2] - (e.clientX - from[0]) * 0.008; ui.pitch = Math.max(-1, Math.min(1, from[3] + (e.clientY - from[1]) * 0.006));
        if (!raf) paint(0);
      });
      ["pointerup", "pointercancel"].forEach((n) => cv.addEventListener(n, () => { from = null; }));
    }
    H.seek = (x) => { playing = false; label(); t = x; paint(0); };   // stop at a moment, for checks
    size(); wake();
  };
  return H;
})();
