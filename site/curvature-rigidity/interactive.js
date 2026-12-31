/* math0 · curvature-rigidity/interactive.js
 * Figure 1: the distance law E(t) = |b-c|^2 - 2t·ΔM + t^2·H(Z) as an energy in t, plus the tripod-cone failure.
 * Figure 2: four acts and the erasure boundary, a clickable inspector.
 * Page chrome: KaTeX auto-render, reading progress, scroll-spy for the contents rail and the nav.
 * No dependencies beyond the deferred KaTeX scripts; every widget degrades to static text if one is missing. */
(function () {
  "use strict";

  const $ = (s, r) => (r || document).querySelector(s);
  const $$ = (s, r) => Array.from((r || document).querySelectorAll(s));
  const SVGNS = "http://www.w3.org/2000/svg";

  function svgEl(tag, attrs, parent) {
    const n = document.createElementNS(SVGNS, tag);
    if (attrs) for (const k in attrs) if (attrs[k] !== undefined && attrs[k] !== null) n.setAttribute(k, String(attrs[k]));
    if (parent) parent.appendChild(n);
    return n;
  }
  function svgText(str, attrs, parent) { const t = svgEl("text", attrs, parent); t.textContent = str; return t; }
  const clamp = (x, a, b) => Math.min(b, Math.max(a, x));
  function fmt(x, d) {
    const p = d === undefined ? 3 : d;
    if (!isFinite(x)) return "∞";
    const s = Math.abs(x).toFixed(p);
    return (x < 0 && Number(s) !== 0 ? "−" : "") + s;
  }
  function signClass(el, x, tol) {
    if (!el) return;
    el.classList.remove("neg", "zero", "pos");
    el.classList.add(Math.abs(x) <= tol ? "zero" : x < 0 ? "neg" : "pos");
  }

  // ---------------------------------------------------------------- KaTeX
  const DELIMS = [{ left: "$$", right: "$$", display: true }, { left: "$", right: "$", display: false }];
  function renderMath(root) {
    if (!root || typeof window.renderMathInElement !== "function") return;
    try {
      window.renderMathInElement(root, { delimiters: DELIMS, throwOnError: false, ignoredTags: ["script", "noscript", "style", "textarea", "pre", "code", "option", "svg"] });
    } catch (e) { /* leave the TeX source visible */ }
  }
  function tex(el, src, display) {
    if (!el) return;
    if (window.katex) {
      try { window.katex.render(src, el, { throwOnError: false, displayMode: !!display }); return; } catch (e) { /* fall through */ }
    }
    el.textContent = src;
  }

  // ---------------------------------------------------------------- Figure 1: distance-law explorer
  function initExplorer() {
    const svg = $("#ex-svg");
    if (!svg) return;
    const W = 640, H = 360, L = 56, R = 22, T = 20, B = 42;
    const TMAX = 4, YMIN = -1.25, YMAX = 2.6;
    const xs = (t) => L + (t / TMAX) * (W - L - R);
    const ys = (e) => T + ((YMAX - e) / (YMAX - YMIN)) * (H - T - B);

    const fullnorm = $("#ex-fullnorm");
    const tIn = $("#ex-t"), rhoIn = $("#ex-rho"), hIn = $("#ex-h");
    const wIn = [$("#ex-w1"), $("#ex-w2"), $("#ex-w3")];
    const out = (id) => $("#" + id);
    const D2 = 1; // normalised |b - c|_Haar^2

    function setRange(inp, v) {
      if (!inp) return;
      const lo = Number(inp.min), hi = Number(inp.max);
      inp.value = String(clamp(v, lo, hi));
    }
    const num = (inp, dflt) => (inp && inp.value !== "" && isFinite(Number(inp.value)) ? Number(inp.value) : dflt);

    function defs() {
      const d = svgEl("defs", null, svg);
      const g = svgEl("linearGradient", { id: "ex-grad", gradientUnits: "userSpaceOnUse", x1: L, y1: 0, x2: W - R, y2: 0 }, d);
      [["0%", "#ffd166"], ["35%", "#ff6b8b"], ["68%", "#c4a1ff"], ["100%", "#67e8f9"]].forEach(([o, c]) => svgEl("stop", { offset: o, "stop-color": c }, g));
      const cp = svgEl("clipPath", { id: "ex-clip" }, d);
      svgEl("rect", { x: L, y: T, width: W - L - R, height: H - T - B }, cp);
    }

    // ---- full-norm mode: the parabola
    function drawLaw() {
      const t = num(tIn, 0.6), rho = num(rhoIn, 0.8), hz = Math.max(num(hIn, 1.2), 1e-6);
      const E = (s) => D2 - 2 * s * rho + s * s * hz;
      const tstar = rho / hz, emin = D2 - (rho * rho) / hz, et = E(t);
      const eqTol = 0.004;

      // outputs and readouts
      out("ex-t-out").textContent = fmt(t, 2);
      out("ex-rho-out").textContent = fmt(rho, 2);
      out("ex-h-out").textContent = fmt(hz, 2);
      out("ro-d2").textContent = fmt(D2);
      out("ro-lin").textContent = fmt(-2 * t * rho);
      out("ro-quad").textContent = fmt(t * t * hz);
      out("ro-e").textContent = fmt(et);
      signClass(out("ro-e"), et, eqTol);
      out("ro-tstar").textContent = fmt(tstar);
      out("ro-emin").textContent = fmt(emin);
      signClass(out("ro-emin"), emin, eqTol);

      const fill = out("hb-fill"), hv = out("hb-v"), note = out("ex-note");
      note.classList.remove("bad", "eq");
      if (emin < -eqTol) {
        fill.style.width = "0%";
        hv.textContent = "NA";
        note.classList.add("bad");
        note.textContent = `ΔM² = ${fmt(rho * rho)} exceeds H(Z)·‖b−c‖² = ${fmt(hz)}: the parabola dips below zero, which 0 ≤ d² forbids. No pair b, c under HasFullNorm realises these values; this is information Bessel in its smallest case.`;
      } else if (Math.abs(emin) <= eqTol) {
        fill.style.width = "0%";
        hv.textContent = fmt(0);
        note.classList.add("eq");
        note.textContent = `Equality: E(t*) = 0, so ζ_b = ζ_c ∔ t*·I(Z) with t* = ${fmt(tstar)}. The two digit points differ exactly along the information direction, and the height difference is forced to vanish.`;
      } else {
        const r = Math.sqrt(emin);
        fill.style.width = (100 * clamp(r, 0, 1)).toFixed(1) + "%";
        hv.textContent = fmt(r);
        note.textContent = `Minimum at t* = ΔM/H(Z) = ${fmt(tstar)}. The transverse energy E(t*) = ${fmt(emin)} replaces ‖b−c‖² = 1, so the height bound tightens from Λ to ${fmt(r)}·Λ (${fmt(100 * (1 - r), 1)}% smaller).`;
      }

      // plot
      svg.textContent = "";
      svg.setAttribute("aria-label", `Energy E(t) = 1 − 2t·${fmt(rho, 2)} + t²·${fmt(hz, 2)}; minimum ${fmt(emin)} at t* = ${fmt(tstar)}; current t = ${fmt(t, 2)}, E = ${fmt(et)}.`);
      defs();
      for (let e = -1; e <= 2; e++) svgEl("line", { class: "grid", x1: L, x2: W - R, y1: ys(e), y2: ys(e) }, svg);
      for (let s = 1; s <= TMAX; s++) svgEl("line", { class: "grid", x1: xs(s), x2: xs(s), y1: T, y2: H - B }, svg);
      svgEl("rect", { class: "forbid", x: L, y: ys(0), width: W - L - R, height: ys(YMIN) - ys(0) }, svg);
      svgText("E < 0 · excluded by 0 ≤ d²", { class: "forbid-l", x: W - R - 8, y: ys(YMIN) - 8, "text-anchor": "end" }, svg);
      svgEl("line", { class: "ax", x1: L, x2: W - R, y1: ys(0), y2: ys(0) }, svg);
      svgEl("line", { class: "ax", x1: L, x2: L, y1: T, y2: H - B }, svg);
      for (let s = 0; s <= TMAX; s++) svgText(String(s), { x: xs(s), y: H - B + 18, "text-anchor": "middle" }, svg);
      for (let e = -1; e <= 2; e++) svgText(e < 0 ? "−" + Math.abs(e) : String(e), { x: L - 8, y: ys(e) + 4, "text-anchor": "end" }, svg);
      svgText("t", { class: "lbl-axis", x: W - R, y: H - B + 34, "text-anchor": "end" }, svg);
      svgText("E(t) = d²", { class: "lbl-axis", x: L + 8, y: T + 16 }, svg);

      const plot = svgEl("g", { "clip-path": "url(#ex-clip)" }, svg);
      const N = 240, pts = [];
      for (let i = 0; i <= N; i++) { const s = (TMAX * i) / N; pts.push([s, E(s)]); }
      const yc = (e) => ys(clamp(e, YMIN - 1, YMAX + 1));
      svgEl("path", { class: "curve", d: pts.map((p, i) => (i ? "L" : "M") + xs(p[0]).toFixed(2) + " " + yc(p[1]).toFixed(2)).join("") }, plot);
      // the part of the curve the law forbids
      let bad = "", open = false;
      for (const p of pts) {
        if (p[1] < 0) { bad += (open ? "L" : "M") + xs(p[0]).toFixed(2) + " " + yc(p[1]).toFixed(2); open = true; } else open = false;
      }
      if (bad) svgEl("path", { class: "curve-bad", d: bad }, plot);

      // minimiser t*, transverse energy
      if (tstar <= TMAX) {
        const xt = xs(tstar), ye = ys(clamp(emin, YMIN, YMAX));
        svgEl("line", { class: "guide", x1: xt, x2: xt, y1: T, y2: H - B }, svg);
        if (emin > eqTol) {
          svgEl("line", { class: "tv", x1: xt, x2: xt, y1: ys(0), y2: ye }, svg);
          svgText(`E(t*) = ${fmt(emin)}`, { class: "tv-l", x: xt + (xt > W - 190 ? -8 : 8), y: (ys(0) + ye) / 2 + 4, "text-anchor": xt > W - 190 ? "end" : "start" }, svg);
        }
        svgEl("circle", { class: "star", cx: xt, cy: ye, r: 6 }, svg);
        svgText(`t* = ${fmt(tstar, 2)}`, { class: "star-l", x: Math.max(xt, L + 125), y: T + 14, "text-anchor": xt > W - 70 ? "end" : "middle" }, svg);
      } else {
        svgText(`t* = ${fmt(tstar, 2)} →`, { class: "star-l", x: W - R - 6, y: T + 14, "text-anchor": "end" }, svg);
      }

      // current t
      const xc = xs(t), yv = ys(clamp(et, YMIN, YMAX));
      svgEl("line", { class: "cur-drop", x1: xc, x2: xc, y1: ys(0), y2: yv }, svg);
      svgEl("circle", { class: "cur", cx: xc, cy: yv, r: 6.5 }, svg);
      const right = xc < W - 150;
      svgText(et > YMAX ? `E = ${fmt(et, 2)} ↑` : `E(${fmt(t, 2)}) = ${fmt(et)}`, { class: "cur-l", x: xc + (right ? 12 : -12), y: clamp(yv - 12, T + 30, H - B - 6), "text-anchor": right ? "start" : "end" }, svg);
    }

    // ---- curved mode: the tripod cone
    const G = [[1, -1, -1], [-1, 1, -1], [-1, -1, 1]];
    function drawTripod() {
      const w = wIn.map((i) => num(i, 1));
      let q = 0;
      for (let i = 0; i < 3; i++) for (let j = 0; j < 3; j++) q += w[i] * G[i][j] * w[j];
      w.forEach((v, i) => { const o = out("ex-w" + (i + 1) + "-out"); if (o) o.textContent = fmt(v, 2); });
      out("ro-q").textContent = fmt(q);
      signClass(out("ro-q"), q, 1e-9);
      const ws = w.map((v) => fmt(v, 2).replace("−", "-"));
      tex(out("ex-gram"), `G_{\\mathrm{tripod}} = \\begin{pmatrix} 1 & -1 & -1 \\\\ -1 & 1 & -1 \\\\ -1 & -1 & 1 \\end{pmatrix}, \\qquad w = (${ws.join(",\\,")})`, true);

      const note = out("ex-tri-note");
      note.classList.remove("bad", "eq");
      const isOne = w.every((v) => Math.abs(v - w[0]) < 1e-9) && Math.abs(w[0]) > 1e-9;
      if (q < -1e-9) {
        note.classList.add("bad");
        note.textContent = `Q(w) = ${fmt(q)} < 0. Any Gram matrix of vectors in an inner-product space is positive semidefinite, so this pairing comes from no Hilbert space${isOne ? "; along w = 1 the form is a multiple of the compiled 1ᵀG1 = −3" : ""}. The Bessel argument needs exactly what HasFullNorm supplies.`;
      } else if (Math.abs(q) <= 1e-9) {
        note.classList.add("eq");
        note.textContent = "Q(w) = 0: a null direction. The form is not yet negative here, but push toward w = 1 and it is.";
      } else {
        note.textContent = `Q(w) = ${fmt(q)} ≥ 0 on this w. Positivity fails only along directions close to w = 1, where Q = −3·w₁².`;
      }

      svg.textContent = "";
      svg.setAttribute("aria-label", `Tripod cone with weights (${w.map((v) => fmt(v, 2)).join(", ")}); Q(w) = ${fmt(q)}.`);
      defs();
      const ax = 200, ay = 186, len = 132, unit = 58;
      const dirs = [-90, 150, 30].map((a) => [Math.cos((a * Math.PI) / 180), Math.sin((a * Math.PI) / 180)]);
      const cols = ["#67e8f9", "#c4a1ff", "#ffd166"];
      svgText("tripod cone: three half-lines, one apex", { x: 24, y: H - 34 }, svg);
      svgText("⟨xᵢ, xᵢ⟩ = +1 · ⟨xᵢ, xⱼ⟩ = −1 (i ≠ j)", { x: 24, y: H - 14 }, svg);
      dirs.forEach((d, i) => {
        svgEl("line", { class: "ray", x1: ax, y1: ay, x2: ax + d[0] * len, y2: ay + d[1] * len }, svg);
        svgEl("circle", { cx: ax + d[0] * unit, cy: ay + d[1] * unit, r: 2.5, fill: "rgba(245,241,232,0.55)" }, svg);
        const r = Math.abs(w[i]) * unit;
        if (r > 0.5) svgEl("circle", { class: "ray-pt", cx: ax + d[0] * r, cy: ay + d[1] * r, r: 7, fill: w[i] < 0 ? "rgba(255,107,139,0.25)" : "rgba(7,6,15,0.9)", stroke: w[i] < 0 ? "#ff6b8b" : cols[i] }, svg);
        const lx = ax + d[0] * (len + 16), ly = ay + d[1] * (len + 16);
        svgText(`x${"₁₂₃"[i]}`, { class: "ray-l", x: lx, y: ly + 5, "text-anchor": "middle" }, svg);
        if (i === 0) svgText(`w₁ = ${fmt(w[0], 2)}`, { x: ax + 14, y: ay - len + 14, fill: cols[0] }, svg);
        else svgText(`w${"₁₂₃"[i]} = ${fmt(w[i], 2)}`, { x: lx, y: ly + 22, "text-anchor": "middle", fill: cols[i] }, svg);
      });
      svgEl("circle", { class: "apex", cx: ax, cy: ay, r: 5 }, svg);

      // Q(w) gauge
      const QMIN = -12, QMAX = 20, gx = 470, gw = 64, gt = 50, gb = H - 54;
      const qy = (v) => gt + ((QMAX - v) / (QMAX - QMIN)) * (gb - gt);
      svgText("Q(w) = wᵀ G w", { x: gx + gw / 2, y: 32, "text-anchor": "middle" }, svg);
      svgEl("rect", { class: "q-pos", x: gx, y: qy(QMAX), width: gw, height: qy(0) - qy(QMAX), opacity: 0.35 }, svg);
      svgEl("rect", { class: "q-neg", x: gx, y: qy(0), width: gw, height: qy(QMIN) - qy(0), opacity: 0.35 }, svg);
      const qc = clamp(q, QMIN, QMAX);
      svgEl("rect", { class: q < 0 ? "q-neg" : "q-pos", x: gx + 14, y: Math.min(qy(0), qy(qc)), width: gw - 28, height: Math.max(1.5, Math.abs(qy(qc) - qy(0))), stroke: q < 0 ? "#ff6b8b" : "#9be564", "stroke-width": 1.5 }, svg);
      svgEl("line", { class: "ax", x1: gx - 10, x2: gx + gw + 10, y1: qy(0), y2: qy(0) }, svg);
      [QMAX, 10, 0, -3, QMIN].forEach((v) => {
        svgEl("line", { class: "grid", x1: gx + gw, x2: gx + gw + 6, y1: qy(v), y2: qy(v) }, svg);
        svgText(v === -3 ? "−3 = 1ᵀG1" : fmt(v, 0), { x: gx + gw + 10, y: qy(v) + 4, fill: v === -3 ? "#ff6b8b" : undefined }, svg);
      });
      svgText("PSD ⇔ Q ≥ 0 for all w", { class: "forbid-l", x: gx + gw / 2, y: H - 22, "text-anchor": "middle" }, svg);
      svgText(fmt(q, 2), { class: "cur-l", x: gx - 12, y: qy(qc) + 4, "text-anchor": "end" }, svg);
    }

    function draw() { if (fullnorm && !fullnorm.checked) drawTripod(); else drawLaw(); }

    function setMode(full) {
      if (fullnorm) fullnorm.checked = full;
      const show = (id, on) => { const n = $("#" + id); if (n) n.hidden = !on; };
      show("ex-fn", full); show("ex-lede-fn", full);
      show("ex-tri", !full); show("ex-lede-tri", !full);
      draw();
    }

    [tIn, rhoIn, hIn].concat(wIn).forEach((i) => i && i.addEventListener("input", draw));
    if (fullnorm) fullnorm.addEventListener("change", () => setMode(fullnorm.checked));

    $$("#ex-fn [data-preset]").forEach((b) => b.addEventListener("click", () => {
      const p = b.dataset.preset;
      if (p === "equal") { setRange(rhoIn, 1.1); setRange(hIn, 1.21); }
      else if (p === "forbid") { setRange(rhoIn, 1.3); setRange(hIn, 0.8); }
      setRange(tIn, num(rhoIn, 0.8) / Math.max(num(hIn, 1.2), 1e-6));
      drawLaw();
    }));
    $$("#ex-tri [data-w]").forEach((b) => b.addEventListener("click", () => {
      b.dataset.w.split(",").map(Number).forEach((v, i) => setRange(wIn[i], v));
      drawTripod();
    }));
    // any link marked data-tripod switches Figure 1 to the curved cone (the anchor itself scrolls)
    document.addEventListener("click", (ev) => {
      const a = ev.target && ev.target.closest ? ev.target.closest("[data-tripod]") : null;
      if (!a) return;
      setRange(wIn[0], 1); setRange(wIn[1], 1); setRange(wIn[2], 1);
      setMode(false);
    });

    setMode(!fullnorm || fullnorm.checked);
  }

  // ---------------------------------------------------------------- Figure 2: four acts and the erasure boundary
  const UP = "https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/";
  const CO = "https://github.com/Foundation-0/math0/blob/52b5075b3be968ebadcf29a41eed6a861234a290/studies/abc-curvature-rigidity/lean/";
  const link = (href, label) => `<a href="${href}"><code>${label}</code></a>`;

  const STAGES = [
    {
      id: "seed", c: "var(--independent)", k: "ACT I", t: "Seed", s: ["Strassen ⇄ Cantor", "New/Seed/*"], chips: ["Shellsort", "Pratt", "+¼ mod 1"], erased: true,
      kick: "Act I · Seed · erased downstream", title: "Strassen duality against Cantor diagonalisation",
      rows: [
        ["Lean anchors", `${link(UP + "Seed/Tensor/Duality.lean#L244", "Seed/Tensor/Duality.lean:244")} (<code>rel_of_forall_lt</code>) · <code>Sort.lean:14-16</code>`],
        ["Contributes", `<ul><li>Strassen duality gives the semantic-to-syntactic reflection principle, from Hahn–Banach via minimal subfunctionals.</li><li>Diagonalisation obstructs the reduction through a two-reduction loop whose local values differ by $+1/4 \\bmod 1$, a $2\\times$ margin over the $1/8$ tolerance.</li><li>An $O(t^2)$ Pratt Shellsort on ribbons of genus $\\le 2^k\\rho$ lets nodes compare port multisets using local communication only.</li></ul>`],
        ["Output", "Together these imply the existence of a non-tree functional, <code>hasNonTreeFunctional</code>."],
        ["Vanishes", "Shellsort, Pratt passes and <code>+1/4 mod 1</code> appear zero times in <code>Model/</code>, <code>Lift/</code>, <code>Zeta/</code> and <code>Vojta/</code>."],
      ],
    },
    {
      id: "boundary", c: "var(--misformal)", boundary: true, k: "", t: "Erasure boundary",
      kick: "Erasure boundary", title: "The main import and conversion",
      rows: [
        ["Lean anchors", `${link(UP + "Model/Geodesic/Main.lean#L3", "Model/Geodesic/Main.lean:3")}, the main downstream import of <code>New.Seed.*</code> (other files in this directory also import <code>New.Seed.Tensor.Duality</code>) · ${link(UP + "Model/Geodesic/Main.lean#L135", "Main.lean:135")}, the conversion`],
        ["Crosses", "One fact: a non-tree functional exists. Line 135 turns <code>hasNonTreeFunctional</code> into the curved, homogeneous, Liouville-obeying structure that everything downstream uses."],
        ["Vanishes", "The sorting network, diagonal loop, ribbons and ports are absent from downstream statements; the subsequent theory concerns the resulting geometric structure."],
      ],
    },
    {
      id: "model", c: "var(--first)", k: "ACT II", t: "Model", s: ["curved CAT(0) cone", "Model/Geodesic/*"], chips: ["κ > 0", "1/√κ", "ν = 1+t²"],
      kick: "Act II · Model", title: "The curved CAT(0) cone",
      rows: [
        ["Lean anchors", `${link(UP + "Model/Geodesic/Main.lean#L135", "Model/Geodesic/Main.lean:135")} · cone axiom <code>inner_add_inner_le</code>`],
        ["Contributes", "<ul><li>Renormalisation extracts $\\kappa > 0$ and rescales by $1/\\sqrt{\\kappa}$ to the unique quadratic fixed point $\\nu(t,1) = 1 + t^2 + o(t^2)$; the sorting algorithm is not part of the resulting model.</li><li>Midpoint superadditivity: the defect $D(x,y,z) \\ge 0$ that the master law cancels.</li></ul>"],
        ["Crosses", "A complete homogeneous $\\mathrm{CAT}(0)$ cone with a superadditive pairing. Its pairing need not be positive semidefinite; the shared full-norm hypothesis supplies the relevant Gram structure."],
      ],
    },
    {
      id: "lift", c: "var(--review)", k: "ACT III", t: "Lift", s: ["≈490 shared modules", "Lift/FullNorm/*"], chips: ["DigitPoints", "Interpolation"],
      kick: "Act III · Lift", title: "The full-norm bridge and the master law",
      rows: [
        ["Lean anchors", `${link(UP + "Lift/FullNorm/Rules.lean", "New/Lift/FullNorm/Rules.lean")} · <code>HasFullNorm.inner_digitPoint_of_le</code> · ${link(CO + "UniversalCurvatureRigidity.lean#L33", "universal_curvature_rigidity")}`],
        ["Contributes", "<ul><li>All roughly 490 modules below <code>Rules.lean</code> are shared by the Zeta and Vojta developments: zero Zeta-only files, zero Vojta-only files.</li><li>The bridge evaluates the pairing as $I(b,c)$, which turns the cone into $d^2 = \\|b-c\\|^2_{\\mathrm{Haar}} - 2t\\,\\Delta M + t^2 H(Z)$.</li><li>The absorption bound $\\langle a,b\\rangle_{d\\mu/\\mu} \\le \\langle \\zeta(a,V), y\\rangle_C$ sits at the common ancestor of <code>DigitPoints.lean</code> and <code>Interpolation.lean</code>.</li></ul>"],
        ["Required hypothesis", `Drop <code>HasFullNorm</code> and the tripod cone gives $\\mathbf{1}^\\top G\\mathbf{1} = -3 < 0$. <a href="#explorer" data-tripod="1">Show it in Figure 1 ↑</a>`],
      ],
    },
    {
      id: "branches", c: "var(--new)", k: "ACT IV", t: "Branches", s: ["shared law,", "specific inputs"], chips: ["Zeta/RH", "Vojta/abc", "Mordell", "Artin L"],
      kick: "Act IV · Branches", title: "Shared geometry and arithmetic inputs",
      rows: Array.from(document.querySelectorAll("#scope tbody tr"), (row) => {
        const [branch, shared, extra] = row.cells;
        return [branch.innerHTML, `From the law: ${shared.innerHTML}. Additional inputs: ${extra.innerHTML}.`];
      }),
    },
  ];

  function initSpine() {
    const svg = $("#spine-svg"), detail = $("#spine-detail"), wrap = $(".spine-svg-wrap");
    if (!svg || !detail) return;
    let selected = "boundary", mode = "";
    const CH = 7.2; // approximate mono advance at 12.5px
    const chipW = (s) => Math.round(s.length * CH + 12);

    function layoutChips(chips, x0, y0, width) {
      const out = [];
      let x = x0, y = y0;
      for (const c of chips) {
        const w = chipW(c);
        if (x > x0 && x + w > x0 + width) { x = x0; y += 27; }
        out.push({ c, x, y, w });
        x += w + 6;
      }
      return { chips: out, bottom: chips.length ? y + 22 : y0 };
    }

    function render() {
      const width = (wrap && wrap.clientWidth) || svg.clientWidth || 700;
      const nextMode = width >= 540 ? "row" : "col";
      mode = nextMode;
      svg.textContent = "";
      const defs = svgEl("defs", null, svg);
      const pat = svgEl("pattern", { id: "spine-hatch", width: 8, height: 8, patternUnits: "userSpaceOnUse", patternTransform: "rotate(45)" }, defs);
      svgEl("rect", { width: 8, height: 8, fill: "rgba(255,107,139,0.05)" }, pat);
      svgEl("line", { x1: 0, y1: 0, x2: 0, y2: 8, stroke: "rgba(255,107,139,0.32)", "stroke-width": 2 }, pat);
      const mk = svgEl("marker", { id: "spine-arrow", viewBox: "0 0 10 10", refX: 9, refY: 5, markerWidth: 7, markerHeight: 7, orient: "auto-start-reverse" }, defs);
      svgEl("path", { d: "M0 0L10 5L0 10z", fill: "rgba(245,241,232,0.6)" }, mk);

      // geometry
      const boxes = {};
      const pad = 12;
      if (mode === "row") {
        const xsDef = { seed: [3, 160], boundary: [173, 46], model: [229, 160], lift: [415, 160], branches: [601, 196] };
        let h = 0;
        STAGES.forEach((st) => {
          if (st.boundary) return;
          const [x, w] = xsDef[st.id];
          h = Math.max(h, layoutChips(st.chips, x + pad, 100, w - 2 * pad).bottom + 10);
        });
        const top = 22;
        STAGES.forEach((st) => {
          const [x, w] = xsDef[st.id];
          boxes[st.id] = st.boundary ? { x, y: top - 12, w, h: h + 24 } : { x, y: top, w, h };
        });
        svg.setAttribute("viewBox", `0 0 800 ${top + h + 16}`);
      } else {
        const x = 8, w = 344;
        let y = 8;
        STAGES.forEach((st) => {
          if (st.boundary) { y += 6; boxes[st.id] = { x, y, w, h: 48 }; y += 48 + 18; return; }
          const h = layoutChips(st.chips, x + pad, 100, w - 2 * pad).bottom + 10;
          boxes[st.id] = { x, y, w, h };
          y += h + (st.id === "seed" ? 12 : 30);
        });
        svg.setAttribute("viewBox", `0 0 360 ${y - 30 + 10}`);
      }

      // edges (drawn first so nodes sit on top)
      const order = STAGES.map((s) => s.id);
      const edges = [];
      for (let i = 0; i < order.length - 1; i++) {
        const a = boxes[order[i]], b = boxes[order[i + 1]];
        let d;
        if (mode === "row") { const y = boxes.seed.y + boxes.seed.h / 2; d = `M${a.x + a.w} ${y}L${b.x - 2} ${y}`; }
        else { const x = a.x + a.w / 2; d = `M${x} ${a.y + a.h}L${x} ${b.y - 2}`; }
        edges.push({ from: order[i], to: order[i + 1], el: svgEl("path", { class: "edge", d, "marker-end": "url(#spine-arrow)" }, svg) });
      }

      const nodes = {};
      STAGES.forEach((st, idx) => {
        const b = boxes[st.id];
        const g = svgEl("g", { class: "node" + (st.boundary ? " boundary" : ""), tabindex: 0, role: "button", "data-stage": st.id, "aria-label": `${st.kick}: ${st.title}`, style: `--c: ${st.c}` }, svg);
        if (st.boundary) {
          svgEl("rect", { class: "band", x: b.x, y: b.y, width: b.w, height: b.h }, g);
          if (mode === "row") {
            svgEl("line", { class: "band-line", x1: b.x, x2: b.x, y1: b.y, y2: b.y + b.h }, g);
            svgEl("line", { class: "band-line", x1: b.x + b.w, x2: b.x + b.w, y1: b.y, y2: b.y + b.h }, g);
            const cx = b.x + b.w / 2, cy = b.y + b.h / 2;
            svgText("ERASURE BOUNDARY", { class: "band-t", x: cx - 6, y: cy, "text-anchor": "middle", transform: `rotate(-90 ${cx - 6} ${cy})` }, g);
            svgText("Main.lean:3 · 135", { class: "band-t", x: cx + 14, y: cy, "text-anchor": "middle", transform: `rotate(-90 ${cx + 14} ${cy})` }, g);
          } else {
            svgEl("line", { class: "band-line", x1: b.x, x2: b.x + b.w, y1: b.y, y2: b.y }, g);
            svgEl("line", { class: "band-line", x1: b.x, x2: b.x + b.w, y1: b.y + b.h, y2: b.y + b.h }, g);
            svgText("ERASURE BOUNDARY · Main.lean:3, 135", { class: "band-t", x: b.x + b.w / 2, y: b.y + b.h / 2 + 4, "text-anchor": "middle" }, g);
          }
        } else {
          svgEl("rect", { class: "box", x: b.x, y: b.y, width: b.w, height: b.h, rx: 3 }, g);
          svgText(st.k, { class: "k", x: b.x + pad, y: b.y + 22 }, g);
          svgText(st.t, { class: "t", x: b.x + pad, y: b.y + 48 }, g);
          st.s.forEach((line, i) => svgText(line, { class: "s", x: b.x + pad, y: b.y + 70 + 17 * i }, g));
          const cg = svgEl("g", st.erased ? { class: "erased" } : null, g);
          layoutChips(st.chips, b.x + pad, b.y + 100 - 2, b.w - 2 * pad).chips.forEach((c) => {
            svgEl("rect", { class: "chip-r", x: c.x, y: c.y, width: c.w, height: 21, rx: 10.5 }, cg);
            svgText(c.c, { class: "chip-t", x: c.x + c.w / 2, y: c.y + 15, "text-anchor": "middle" }, cg);
            if (st.erased) svgEl("line", { x1: c.x + 5, x2: c.x + c.w - 5, y1: c.y + 11, y2: c.y + 11, stroke: "rgba(255,107,139,0.7)", "stroke-width": 1.2 }, cg);
          });
        }
        g.addEventListener("click", () => select(st.id, false));
        g.addEventListener("keydown", (ev) => {
          let to = null;
          if (ev.key === "Enter" || ev.key === " ") { ev.preventDefault(); select(st.id, false); return; }
          if (ev.key === "ArrowRight" || ev.key === "ArrowDown") to = order[Math.min(order.length - 1, idx + 1)];
          if (ev.key === "ArrowLeft" || ev.key === "ArrowUp") to = order[Math.max(0, idx - 1)];
          if (ev.key === "Home") to = order[0];
          if (ev.key === "End") to = order[order.length - 1];
          if (to) { ev.preventDefault(); select(to, true); }
        });
        nodes[st.id] = g;
      });

      function paint() {
        for (const id in nodes) {
          nodes[id].classList.toggle("on", id === selected);
          nodes[id].setAttribute("aria-pressed", id === selected ? "true" : "false");
        }
        edges.forEach((e) => e.el.classList.toggle("hot", e.from === selected || e.to === selected));
      }
      render.paint = paint;
      render.nodes = nodes;
      paint();
    }

    function select(id, focus) {
      const st = STAGES.find((s) => s.id === id);
      if (!st) return;
      selected = id;
      if (render.paint) render.paint();
      if (focus && render.nodes && render.nodes[id]) render.nodes[id].focus();
      detail.style.setProperty("--c", st.c);
      detail.innerHTML = `<p class="k">${st.kick}</p><h4>${st.title}</h4><dl>${st.rows.map((r) => `<dt>${r[0]}</dt><dd>${r[1]}</dd>`).join("")}</dl>`;
      renderMath(detail);
    }

    render();
    select(selected, false);
    let raf = 0;
    window.addEventListener("resize", () => {
      cancelAnimationFrame(raf);
      raf = requestAnimationFrame(() => {
        const width = (wrap && wrap.clientWidth) || 700;
        if ((width >= 540 ? "row" : "col") !== mode) { render(); }
      });
    });
  }

  // ---------------------------------------------------------------- progress bar, contents rail, scroll-spy
  function initChrome() {
    const bar = $("#progress"), toc = $("#toc");
    const ids = ["picture", "master-law", "consequences", "scope", "foundation", "unlocks", "ledger"];
    const sections = ids.map((id) => document.getElementById(id)).filter(Boolean);
    const tocLinks = $$("#toc a[href^='#']");
    const navLinks = $$("#nav .links a[href^='#']");

    const wide = window.matchMedia ? window.matchMedia("(min-width: 1140px)") : null;
    function syncToc() { if (toc && wide) toc.open = wide.matches; }
    if (wide) {
      syncToc();
      if (wide.addEventListener) wide.addEventListener("change", syncToc);
      else if (wide.addListener) wide.addListener(syncToc);
    }
    tocLinks.forEach((a) => a.addEventListener("click", () => { if (toc && wide && !wide.matches) toc.open = false; }));

    let current = "";
    function spy() {
      const doc = document.documentElement;
      const max = Math.max(1, doc.scrollHeight - window.innerHeight);
      if (bar) bar.style.transform = `scaleX(${clamp(window.scrollY / max, 0, 1).toFixed(4)})`;
      const line = Math.min(window.innerHeight * 0.35, 220);
      let id = "";
      for (const s of sections) if (s.getBoundingClientRect().top <= line) id = s.id;
      if (window.scrollY >= max - 2 && sections.length) id = sections[sections.length - 1].id;
      if (id === current) return;
      current = id;
      tocLinks.forEach((a) => {
        const on = a.getAttribute("href") === "#" + id;
        a.classList.toggle("on", on);
        if (on) a.setAttribute("aria-current", "true"); else a.removeAttribute("aria-current");
      });
      navLinks.forEach((a) => a.classList.toggle("on", a.getAttribute("href") === "#" + id));
    }
    let ticking = false;
    const onScroll = () => { if (!ticking) { ticking = true; requestAnimationFrame(() => { ticking = false; spy(); }); } };
    window.addEventListener("scroll", onScroll, { passive: true });
    window.addEventListener("resize", onScroll);
    spy();
  }

  function boot() {
    renderMath(document.body);
    initChrome();
    const pending = new Map([[$("#explorer"), initExplorer], [$("#spine"), initSpine]]);
    const observer = window.IntersectionObserver && new IntersectionObserver((entries) => {
      for (const entry of entries) if (entry.isIntersecting) start(entry.target);
    }, { rootMargin: "160px 0px" });
    function start(figure) {
      const init = pending.get(figure);
      if (!init) return;
      pending.delete(figure);
      observer?.unobserve(figure);
      try { init(); } catch (error) { console.error(error); }
    }
    for (const figure of pending.keys()) {
      if (!observer) start(figure);
      else {
        observer.observe(figure);
        figure.addEventListener("focusin", () => start(figure), { once: true });
      }
    }
    // The link below the tripod proof must also work on the first visit to the figure.
    document.addEventListener("click", (event) => {
      if (event.target.closest("[data-tripod]")) start($("#explorer"));
    }, true);
    window.addEventListener("beforeprint", () => { for (const figure of pending.keys()) start(figure); }, { once: true });
  }
  if (document.readyState === "loading") document.addEventListener("DOMContentLoaded", boot);
  else boot();
})();
