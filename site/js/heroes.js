/* math0 · heroes.js: the frame around the interactive figures inside the blog posts.

   scripts/build_blog.py turns each :::figure block of a post into
     <figure class="blog-inline-figure" data-visual="NAME" data-params='{"n":"11"}'>
   and loads js/heroes/NAME.js, which describes the figure once:

     M0H.figure("NAME", {
       shape: [1.7, 0.95],         // width / height of the canvas on a wide screen and on a phone
       controls: {                 // in the order they are shown; a post can set the first value of each
         n: { type: "choice", label: "Cycle", options: [["7", "C₇"], ["9", "C₉"]], value: "7" },
         m: { type: "range", label: "Copies", min: 1, max: 9, step: 1, value: 7, show: (v) => String(v) },
         on: { type: "toggle", label: "Keep solved blocks", value: false },
         again: { type: "button", label: "New start" },
       },
       data: { ... },              // anything scripts/test_heroes.js should be able to check
       make(ui) { return { frame(c, w, h, t, dt) { ... } }; },
     });

   make runs once for every figure on the page, so whatever it declares belongs to that figure alone.
   ui:   v (the value of each control), read(text), set(name, value), restart(), repaint(), settle(seconds),
         yaw, pitch, moving()
   make returns frame(c, w, h, t, dt) and any of:
         moves (it has a clock, so it gets Pause), still (the moment shown when motion is reduced),
         turns (drag to rotate), step(t) (one step on: returns the new time), change(name, value),
         press(name), tap(x, y), hover(x, y) (true over something that can be tapped; null when the pointer leaves),
         key(name) (true if it used the key)

   A canvas wider than 620 pixels takes the first shape and any other the second (blog.css), so a figure that
   tests w > 620 changes its layout at the same moment.
   This file sizes each canvas to the screen, runs a clock only while its figure is in view, and adds the
   buttons. Figures share nothing but the helpers in M0H. */
window.M0H = (() => {
  "use strict";
  const TAU = Math.PI * 2, reduce = window.matchMedia("(prefers-reduced-motion: reduce)");
  const H = {
    TAU, INK: "#f5f1e8", GOLD: "#ffd166", CYAN: "#67e8f9", VIOLET: "#c4a1ff", RED: "#ff6b8b", GREEN: "#9be564",
    get reduced() { return reduce.matches; },
    clamp: (x, a, b) => Math.max(a, Math.min(b, x)),
    ease: (x) => { x = Math.max(0, Math.min(1, x)); return x * x * (3 - 2 * x); },
    /** a moved towards b, for values that slide to a new place after a change. */
    near: (a, b, dt, rate = 9) => (Number.isFinite(a) ? a + (b - a) * Math.min(1, dt * rate) : b),
    rgb(hex) { const n = parseInt(hex.slice(1), 16); return [n >> 16, (n >> 8) & 255, n & 255]; },
    rgba(hex, a) { return `rgba(${H.rgb(hex)},${a})`; },
    mix(a, b, e) { const p = H.rgb(a), q = H.rgb(b); return `rgb(${p.map((x, i) => Math.round(x + (q[i] - x) * e))})`; },
    num: (v) => v.toLocaleString("en-GB"),
    /** p/q in lowest terms, for whole numbers. */
    frac(p, q) { let a = Math.abs(p), b = q; while (b) [a, b] = [b, a % b]; return q / a === 1 ? String(p / a) : `${p / a}/${q / a}`; },
    /** A pseudo-random stream in [0, 1), the same for the same seed. */
    rng: (a) => () => { a = (a + 0x6d2b79f5) >>> 0; let x = Math.imul(a ^ (a >>> 15), a | 1); x ^= x + Math.imul(x ^ (x >>> 7), x | 61); return ((x ^ (x >>> 14)) >>> 0) / 4294967296; },
    /** Eigenvalues and eigenvectors of a symmetric matrix, by Jacobi rotations: { values, vectors[row][k] }. */
    eigen(M) {
      const A = M.map((r) => r.slice()), n = A.length, V = A.map((_, i) => A.map((_, j) => (i === j ? 1 : 0)));
      for (let sweep = 0; sweep < 60; sweep++) {
        let off = 0;
        for (let p = 0; p < n; p++) for (let q = p + 1; q < n; q++) {
          off += A[p][q] ** 2;
          if (Math.abs(A[p][q]) < 1e-15) continue;
          const th = (A[q][q] - A[p][p]) / (2 * A[p][q]), g = (th < 0 ? -1 : 1) / (Math.abs(th) + Math.sqrt(th * th + 1)), co = 1 / Math.sqrt(g * g + 1), si = g * co;
          for (const X of [A, V]) for (let k = 0; k < n; k++) { const x = X[k][p], y = X[k][q]; X[k][p] = co * x - si * y; X[k][q] = si * x + co * y; }
          for (let k = 0; k < n; k++) { const x = A[p][k], y = A[q][k]; A[p][k] = co * x - si * y; A[q][k] = si * x + co * y; }
        }
        if (off < 1e-26) break;
      }
      return { values: A.map((r, i) => r[i]), vectors: V };
    },
    line(c, a, b) { c.beginPath(); c.moveTo(a[0], a[1]); c.lineTo(b[0], b[1]); c.stroke(); },
    dot(c, x, y, r) { c.beginPath(); c.arc(x, y, Math.max(0, r), 0, TAU); c.fill(); },
    ring(c, x, y, r) { c.beginPath(); c.arc(x, y, Math.max(0, r), 0, TAU); c.stroke(); },
    /** A rounded box: a path, to fill or stroke. */
    box(c, x, y, w, h, r = 4) {
      r = Math.max(0, Math.min(r, w / 2, h / 2));
      c.beginPath(); c.moveTo(x + r, y); c.arcTo(x + w, y, x + w, y + h, r); c.arcTo(x + w, y + h, x, y + h, r); c.arcTo(x, y + h, x, y, r); c.arcTo(x, y, x + w, y, r); c.closePath();
    },
    text(c, s, x, y, size, color = "#f5f1e8", { align = "center", base = "middle", italic = false } = {}) {
      c.font = `${italic ? "italic " : ""}${size}px KaTeX_Main, "Times New Roman", serif`; c.textAlign = align; c.textBaseline = base; c.fillStyle = color; c.fillText(s, x, y);
    },
    path(c, pts) { c.beginPath(); pts.forEach(([x, y], i) => (i ? c.lineTo(x, y) : c.moveTo(x, y))); },
    /** The axes of a small chart in the box x, y, w, h. A tick is [value, label]. Returns the maps from values to pixels. */
    plot(c, { x, y, w, h, xs, ys, xt = [], yt = [], xl, yl, fs }) {
      const X = (v) => x + ((v - xs[0]) / (xs[1] - xs[0])) * w, Y = (v) => y + h - ((v - ys[0]) / (ys[1] - ys[0])) * h, soft = "rgba(245,241,232,.68)";
      c.lineWidth = 1; c.strokeStyle = "rgba(245,241,232,.11)";
      for (const [v, s] of yt) { H.line(c, [x, Y(v)], [x + w, Y(v)]); H.text(c, s, x - 7, Y(v), fs * 0.82, soft, { align: "right" }); }
      c.strokeStyle = "rgba(245,241,232,.45)"; H.line(c, [x, y + h], [x + w, y + h]);
      for (const [v, s] of xt) { H.line(c, [X(v), y + h], [X(v), y + h + 4]); H.text(c, s, X(v), y + h + fs * 0.95, fs * 0.82, soft); }
      if (xl) H.text(c, xl, x + w / 2, y + h + fs * 2.2, fs * 0.9, soft, { italic: true });
      if (yl) H.text(c, yl, x, y - fs * 0.9, fs * 0.9, soft, { italic: true, align: "left" });
      return [X, Y];
    },
    /** A point of space on the canvas: turned by yaw, seen from above by pitch, in perspective. Returns [x, y, scale]. */
    view(w, h, size, yaw, pitch, far = 4.2) {
      const cy = Math.cos(yaw), sy = Math.sin(yaw), cp = Math.cos(pitch), sp = Math.sin(pitch);
      return ([x, y, z]) => {
        const x1 = cy * x - sy * z, z1 = sy * x + cy * z, y1 = cp * y + sp * z1, z2 = cp * z1 - sp * y, k = far / (far + z2);
        return [w / 2 + x1 * k * size, h / 2 - y1 * k * size, k];
      };
    },
  };

  /** One value for one control, checked: a post that asks for a value the figure does not have is a mistake. */
  function checked(name, s, v) {
    if (s.type === "choice") { if (s.options.some(([x]) => x === String(v))) return String(v); }
    else if (s.type === "toggle") { if (v === true || v === "true") return true; if (v === false || v === "false") return false; }
    else if (s.type === "range") {
      const x = v === "" ? NaN : Number(v), k = (x - s.min) / (s.step || 1);
      if (x >= s.min && x <= s.max && Math.abs(k - Math.round(k)) < 1e-9) return x;
    }
    throw new Error(`${name}=${v} is not a value of this figure`);
  }
  /** The first value of every control: the figure's own, or what the post asks for. */
  H.values = (def, given = {}) => {
    const specs = def.controls || {}, out = {};
    for (const k of Object.keys(given)) if (!Object.hasOwn(specs, k) || specs[k].type === "button") throw new Error(`this figure has no setting ${k}`);
    for (const [k, s] of Object.entries(specs)) if (s.type !== "button") out[k] = checked(k, s, Object.hasOwn(given, k) ? given[k] : s.value);
    return out;
  };

  H.figures = {};   // every kind of figure the page has loaded, by name
  H.live = [];      // every figure on the page, in the order they were set up

  H.figure = (name, def) => {
    H.figures[name] = def;
    document.querySelectorAll(`figure.blog-inline-figure[data-visual="${name}"]`).forEach((fig) => {
      try { mount(fig, name, def); } catch (e) {   // one broken figure must not take the others with it
        fig.querySelector(".fig-read").textContent = `This figure could not start: ${e.message}`;
        console.error(`figure ${name}:`, e);
      }
    });
  };

  function mount(fig, name, def) {
    const cv = fig.querySelector("canvas"), bar = fig.querySelector(".fig-bar"), out = fig.querySelector(".fig-read"), c = cv.getContext("2d");
    if (!c) return;
    const first = H.values(def, JSON.parse(fig.dataset.params || "{}")), specs = def.controls || {}, widgets = {};
    let hero, w = 0, h = 0, t = 0, last = 0, raf = 0, busy = 0, shown = "", seen = !window.IntersectionObserver, stale = true, playing = !reduce.matches;

    const ui = {
      v: { ...first }, yaw: 0, pitch: 0,
      read(text) { if (text !== shown) out.textContent = shown = text; },
      set(k, v) { ui.v[k] = v; widgets[k].show(v); },   // v null: no button of a choice is pressed
      restart() { t = begin(); paint(0); },
      repaint() { if (!raf) paint(0); },
      settle(s = 0.7) { if (reduce.matches) paint(1); else { busy = s; wake(); } },
      moving: () => playing && !!hero.moves,
    };
    const begin = () => (playing || !hero.moves ? 0 : hero.still || 0);
    const running = () => busy > 0 || (playing && hero.moves);

    function paint(dt) {
      if (!hero || !w) return;
      if (!seen) { stale = true; return; }
      stale = false;
      c.setTransform(cv.width / w, 0, 0, cv.height / h, 0, 0);
      c.clearRect(0, 0, w, h); c.globalAlpha = 1; c.globalCompositeOperation = "source-over"; c.lineCap = "round"; c.lineJoin = "round"; c.setLineDash([]);
      hero.frame(c, w, h, t, dt);
    }
    function tick(now) {
      raf = 0;
      if (!running() || !seen || document.hidden) return;
      const dt = H.clamp((now - last) / 1000, 0, 0.05); last = now;
      if (playing && hero.moves) t += dt;
      busy = Math.max(0, busy - dt);
      paint(dt); raf = requestAnimationFrame(tick);
    }
    function wake() { if (!raf && hero && running() && seen && !document.hidden) { last = performance.now(); raf = requestAnimationFrame(tick); } }
    function size() {
      const d = Math.min(2, window.devicePixelRatio || 1), W = cv.clientWidth, Hh = cv.clientHeight;
      if (W === w && Hh === h && cv.width === Math.round(W * d)) return;
      w = W; h = Hh; cv.width = Math.round(w * d); cv.height = Math.round(h * d); paint(0);
    }

    // ---------------------------------------------------------------- the row under the canvas
    const button = (text, cls, press) => {
      const b = document.createElement("button");
      b.type = "button"; b.className = cls; b.textContent = text; b.addEventListener("click", press);
      return b;
    };
    function change(k, v) {
      ui.set(k, checked(k, specs[k], v));
      if (hero.change) { hero.change(k, ui.v[k]); ui.repaint(); } else ui.restart();
    }
    function press(k) { if (hero.press) hero.press(k); ui.repaint(); }
    const make = {
      choice(k, s) {
        const box = document.createElement("div");
        box.className = "fig-choice"; box.setAttribute("role", "group"); box.setAttribute("aria-label", s.label);
        const all = s.options.map(([v, text]) => { const b = button(text, "", () => change(k, v)); box.append(b); return [v, b]; });
        return { node: box, show: (v) => all.forEach(([x, b]) => b.setAttribute("aria-pressed", String(x === v))) };
      },
      range(k, s) {
        const box = document.createElement("label"), name = document.createElement("span"), input = document.createElement("input"), value = document.createElement("output");
        box.className = "fig-range"; name.textContent = s.label;
        Object.assign(input, { type: "range", min: s.min, max: s.max, step: s.step || 1 });
        input.addEventListener("input", () => change(k, input.value));
        box.append(name, input, value);
        return { node: box, show(v) { const text = s.show ? s.show(v) : String(v); input.value = v; value.textContent = text; input.setAttribute("aria-valuetext", text); } };
      },
      toggle(k, s) { const b = button(s.label, s.label.startsWith("--") ? "fig-toggle fig-flag" : "fig-toggle", () => change(k, !ui.v[k])); return { node: b, show: (v) => b.setAttribute("aria-pressed", String(v)) }; },
      button: (k, s) => ({ node: button(s.label, "fig-act", () => press(k)), show() {} }),
    };
    const play = button("", "fig-act fig-play", () => { playing = !playing; label(); wake(); });
    const next = button("Step", "fig-act", step), again = button("Reset", "fig-act fig-reset", reset);
    function label() {
      play.textContent = playing ? "Pause" : "Play";
      out.setAttribute("aria-live", ui.moving() ? "off" : "polite");   // a line that changes every frame must not be read out
    }
    function step() {   // a frame asked for while it played would find it stopped and draw nothing, so draw now
      cancelAnimationFrame(raf); raf = 0; playing = false; label();
      t = hero.step(t); paint(0); wake();
    }
    function reset() {
      cancelAnimationFrame(raf); raf = 0; busy = 0; playing = !reduce.matches;
      Object.assign(ui, { v: { ...first }, yaw: 0, pitch: 0 });
      for (const k of Object.keys(first)) widgets[k].show(first[k]);
      hero = def.make(ui); label(); ui.restart(); wake();
    }

    for (const [k, s] of Object.entries(specs)) widgets[k] = make[s.type](k, s);
    for (const k of Object.keys(first)) widgets[k].show(first[k]);
    hero = def.make(ui);
    if (hero.moves) bar.append(play);
    if (hero.step) bar.append(next);
    bar.append(...Object.values(widgets).map((x) => x.node), again); label();
    const shape = def.shape || [1.7, 0.95];
    cv.style.setProperty("--wide", shape[0]); cv.style.setProperty("--narrow", shape[1]);
    t = begin();

    // ---------------------------------------------------------------- pointer and keyboard on the canvas
    let from = null;
    const spot = (e) => { const r = cv.getBoundingClientRect(); return [e.clientX - r.left, e.clientY - r.top]; };
    const turn = (yaw, pitch) => { ui.yaw = yaw; ui.pitch = H.clamp(pitch, -1, 1); ui.repaint(); };
    if (hero.turns) cv.classList.add("turns");
    if (hero.turns || hero.key) {
      cv.tabIndex = 0;
      cv.addEventListener("keydown", (e) => {
        if (e.ctrlKey || e.metaKey || e.altKey) return;
        const by = hero.turns && { ArrowLeft: [0.12, 0], ArrowRight: [-0.12, 0], ArrowUp: [0, -0.1], ArrowDown: [0, 0.1] }[e.key];
        if (by) turn(ui.yaw + by[0], ui.pitch + by[1]);
        else if (hero.key && hero.key(e.key)) ui.repaint();
        else if (e.key === " " && hero.moves) play.click();
        else return;
        e.preventDefault();
      });
    }
    cv.addEventListener("pointerdown", (e) => {
      from = [...spot(e), ui.yaw, ui.pitch];
      if (hero.turns) cv.setPointerCapture(e.pointerId);
      if (hero.hover) hero.hover(from[0], from[1]);   // a finger lands without having hovered first
    });
    cv.addEventListener("pointermove", (e) => {
      const [x, y] = spot(e);
      if (from && hero.turns) turn(from[2] - (x - from[0]) * 0.008, from[3] + (y - from[1]) * 0.006);
      if (hero.hover) { cv.style.cursor = hero.hover(x, y) ? "pointer" : ""; ui.repaint(); }
    });
    cv.addEventListener("pointerup", (e) => {
      const [x, y] = spot(e), still = from && Math.hypot(x - from[0], y - from[1]) < 9;
      from = null;
      if (still && hero.tap) { hero.tap(x, y); ui.repaint(); }
    });
    cv.addEventListener("pointercancel", () => { from = null; });
    cv.addEventListener("pointerleave", () => { if (hero.hover) { hero.hover(null); ui.repaint(); } });

    // ---------------------------------------------------------------- when to draw
    if (window.ResizeObserver) new ResizeObserver(size).observe(cv);
    window.addEventListener("resize", size);
    (function density() {   // a window dragged to a sharper screen need not change size
      window.matchMedia(`(resolution: ${window.devicePixelRatio || 1}dppx)`).addEventListener("change", () => { size(); density(); }, { once: true });
    })();
    reduce.addEventListener("change", () => { if (reduce.matches && playing) { playing = false; label(); } });
    if (window.IntersectionObserver) new IntersectionObserver((e) => { seen = e[e.length - 1].isIntersecting; if (seen && stale) paint(0); wake(); }, { rootMargin: "120px 0px" }).observe(cv);
    window.addEventListener("beforeprint", () => { const was = seen; seen = true; paint(0); seen = was; });
    document.addEventListener("visibilitychange", wake);
    if (document.fonts) document.fonts.ready.then(() => paint(0));

    H.live.push({
      name, fig, ui, change, press, step, reset,
      seek(x) { playing = false; label(); t = x; paint(0); },   // stop at a moment, for checks
      get hero() { return hero; }, get read() { return shown; }, get time() { return t; }, get running() { return raf !== 0; },
    });
    size(); wake();
  }
  return H;
})();
