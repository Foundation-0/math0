/* math0 · main.js — renders site/data.json (built by scripts/build_site.py). */
(function () {
  "use strict";
  const G = window.M0G;
  const $ = (s, el) => (el || document).querySelector(s);
  const reduce = window.matchMedia("(prefers-reduced-motion: reduce)").matches;
  const fmt = (n) => Number(n).toLocaleString("en-US");
  const esc = (s) => String(s == null ? "" : s).replace(/[&<>"']/g, (c) => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;" }[c]));
  const CLS = {
    new: { glyph: "∃!", name: "New result", long: "conjecture settled; no earlier resolution found", color: "#ffd166" },
    first: { glyph: "⊢", name: "First formal proof", long: "of a known result", color: "#67e8f9" },
    independent: { glyph: "≅", name: "Independent formal proof", long: "another Lean proof already exists", color: "#c4a1ff" },
    misformal: { glyph: "≠", name: "Misformalization found", long: "the formal statement does not match the problem", color: "#ff6b8b" },
  };

  // ---------------------------------------------------------------- KaTeX
  function tex(el, src, display) {
    if (src == null) src = el.getAttribute("data-tex");
    if (!src) return;
    if (window.katex) {
      try { window.katex.render(src, el, { throwOnError: false, displayMode: !!display, output: "html" }); return; } catch (e) { /* fall through */ }
    }
    el.textContent = src;
    el.classList.add("raw");
  }
  const renderAllTex = (root) => (root || document).querySelectorAll(".tex[data-tex]").forEach((el) => tex(el));

  // ---------------------------------------------------------------- number oracle
  function primeQ(n) { if (n < 2) return false; for (let d = 2; d * d <= n; d++) if (n % d === 0) return false; return true; }
  function factor(n) {
    const f = []; let m = n;
    for (let d = 2; d * d <= m; d++) { let e = 0; while (m % d === 0) { m /= d; e++; } if (e) f.push([d, e]); }
    if (m > 1) f.push([m, 1]);
    return f;
  }
  function facts(n) {
    const out = [];
    const ds = String(n).split("").map(Number), k = ds.length;
    if (k > 1 && ds.reduce((s, d) => s + d ** k, 0) === n) out.push(ds.map((d) => `${d}<sup>${k}</sup>`).join(" + ") + " &nbsp;(narcissistic)");
    let s = 0, f = 1;
    for (let m = 1; m <= 12; m++) { f *= m; s += f; if (s === n && m > 2) out.push(`1! + 2! + ⋯ + ${m}!`); if (s > n) break; }
    const t = Math.round((Math.sqrt(8 * n + 1) - 1) / 2);
    if (t > 2 && (t * (t + 1)) / 2 === n) out.push(`T<sub>${t}</sub> = 1 + 2 + ⋯ + ${t}`);
    let a = 1, b = 1, idx = 2;
    while (b < n) { [a, b] = [b, a + b]; idx++; }
    if (b === n && n > 3) out.push(`F<sub>${idx}</sub>, a Fibonacci number`);
    let sq = 0;
    for (let m = 1; sq < n; m++) { sq += m * m; if (sq === n && m > 2) out.push(`1<sup>2</sup> + 2<sup>2</sup> + ⋯ + ${m}<sup>2</sup>`); }
    if (primeQ(n)) {
      out.push(`prime`);
      const l = Math.log2(n + 1); if (Number.isInteger(l) && n > 2) out.push(`2<sup>${l}</sup> − 1, a Mersenne prime`);
      const fl = Math.log2(n - 1); if (Number.isInteger(fl) && n > 2) out.push(`2<sup>${fl}</sup> + 1, a Fermat prime`);
    }
    const r = Math.round(Math.sqrt(n)); if (r * r === n && n > 3) out.push(`${r}<sup>2</sup>`);
    const c = Math.round(Math.cbrt(n)); if (c * c * c === n && n > 7) out.push(`${c}<sup>3</sup>`);
    for (let x = 1; 2 * x * x <= n; x++) { const y = Math.round(Math.sqrt(n - x * x)); if (y * y + x * x === n && y >= x) { out.push(`${x}<sup>2</sup> + ${y}<sup>2</sup>`); break; } }
    const bin = n.toString(2);
    if (n < 1 << 20 && bin.length > 3 && bin === bin.split("").reverse().join("")) out.push(`${bin}<sub>2</sub>, a binary palindrome`);
    const fac = factor(n);
    if (fac.length > 1 || (fac[0] && fac[0][1] > 1)) out.push(fac.map(([p, e]) => (e > 1 ? `${p}<sup>${e}</sup>` : p)).join(" · "));
    if (n < 1 << 20) out.push(`${bin}<sub>2</sub>`);
    return out;
  }

  // the reader turned the background off (plain.js)
  const bgOff = () => document.documentElement.classList.contains("plain");

  // ---------------------------------------------------------------- floating formulae
  const FORMULAE = [
    "e^{i\\pi}+1=0", "\\int_{-\\infty}^{\\infty}e^{-x^2}\\,dx=\\sqrt{\\pi}", "\\sum_{n=1}^{\\infty}\\frac{1}{n^2}=\\frac{\\pi^2}{6}",
    "\\zeta(s)=\\prod_{p}\\frac{1}{1-p^{-s}}", "f(a)=\\frac{1}{2\\pi i}\\oint_\\gamma\\frac{f(z)}{z-a}\\,dz", "\\int_M d\\omega=\\int_{\\partial M}\\omega",
    "\\hat f(\\xi)=\\int_{\\mathbb R} f(x)\\,e^{-2\\pi i x\\xi}\\,dx", "V-E+F=2", "\\chi(M)=\\frac{1}{2\\pi}\\int_M K\\,dA",
    "\\varphi=1+\\cfrac{1}{1+\\cfrac{1}{1+\\cdots}}", "\\prod_{n\\ge1}(1-q^n)=\\sum_{k\\in\\mathbb Z}(-1)^k q^{k(3k-1)/2}",
    "\\sum_{n\\ge0}p(n)\\,q^n=\\prod_{k\\ge1}\\frac{1}{1-q^k}", "\\Big(\\frac{p}{q}\\Big)\\Big(\\frac{q}{p}\\Big)=(-1)^{\\frac{p-1}{2}\\frac{q-1}{2}}",
    "W_{\\mathcal C}(x,y)=\\frac{1}{|\\mathcal C^{\\perp}|}\\,W_{\\mathcal C^{\\perp}}(x+y,\\,x-y)", "\\det e^{A}=e^{\\operatorname{tr}A}",
    "\\binom{n}{k}=\\binom{n-1}{k-1}+\\binom{n-1}{k}", "\\lim_{n\\to\\infty}\\Big(1+\\frac1n\\Big)^n=e", "\\Gamma(\\tfrac12)=\\sqrt\\pi",
    "A=i+\\frac{b}{2}-1", "C_n=\\frac{1}{n+1}\\binom{2n}{n}", "\\det\\begin{pmatrix}A&B\\\\C&D\\end{pmatrix}=\\det A\\,\\det(D-CA^{-1}B)",
    "|\\langle u,v\\rangle|^2\\le\\langle u,u\\rangle\\langle v,v\\rangle", "p_A(A)=0", "\\frac{1}{\\pi}=\\frac{2\\sqrt2}{9801}\\sum_{k\\ge0}\\frac{(4k)!\\,(1103+26390k)}{(k!)^4\\,396^{4k}}",
    "\\vdash\\ \\forall n\\in\\mathbb N,\\ n+0=n", "a^2+b^2=c^2", "\\sum_{k=0}^{n}\\binom nk=2^n", "x_{n+1}=r\\,x_n(1-x_n)",
  ];
  function floatingFormulae() {
    const host = $("#formulae");
    const R = G.rng(1729);
    // placed by the golden ratio, so neighbours in height start far apart in width
    const items = FORMULAE.map((f, i) => {
      const el = document.createElement("div");
      el.className = "fx";
      tex(el, f);
      host.appendChild(el);
      return { el, x: ((i * 0.618034) % 1) * 88, base: (i + R() * 0.6) / FORMULAE.length, speed: 0.04 + R() * 0.22, size: 18 + R() * 26, rot: (R() - 0.5) * 20, w: (R() - 0.5) * 0.02 };
    });
    items.forEach((it) => { it.el.style.left = it.x + "vw"; it.el.style.fontSize = it.size + "px"; });
    let t = 0;
    let queued = 0;
    const queue = () => { if (!queued && !bgOff()) queued = requestAnimationFrame(tick); };
    window.addEventListener("m0plain", queue);
    function tick() {
      queued = 0;
      if (bgOff()) return;
      const H = window.innerHeight + 300, y0 = window.scrollY;
      if (!reduce) t += 0.016;
      items.forEach((it) => {
        let y = (it.base * H - y0 * it.speed) % H;
        if (y < 0) y += H;
        it.el.style.transform = `translate3d(0, ${(y - 150).toFixed(1)}px, 0) rotate(${(it.rot + Math.sin(t * 0.3 + it.base * 9) * 4).toFixed(2)}deg)`;
      });
      queue();
    }
    tick();
  }

  // ---------------------------------------------------------------- hero polytope
  function heroPolytope() {
    const cv = $("#poly"), ctx = cv.getContext("2d"), label = $("#poly-label");
    let which = Math.max(0, G.polytopes4.findIndex((P) => P.name === cv.dataset.start)), t = 0, visible = true, last = performance.now(), mx = 0, my = 0;
    const dpr = Math.min(2, window.devicePixelRatio || 1);
    function size() { cv.width = cv.clientWidth * dpr; cv.height = cv.clientHeight * dpr; }
    function setLabel() {
      const P = G.polytopes4[which];
      label.innerHTML = `<b>${esc(P.schlafli)}</b> ${esc(P.name)} · ${P.V.length} vertices · ${P.E.length} edges · ${esc(P.group)} · <u>click to change</u>`;
    }
    const next = () => { which = (which + 1) % G.polytopes4.length; setLabel(); };
    cv.addEventListener("click", next);
    label.addEventListener("click", next);
    window.addEventListener("resize", size);
    window.addEventListener("pointermove", (e) => { mx = e.clientX / window.innerWidth - 0.5; my = e.clientY / window.innerHeight - 0.5; }, { passive: true });
    new IntersectionObserver((es) => { visible = es[0].isIntersecting; }).observe(cv);
    size(); setLabel();
    window.addEventListener("m0plain", () => { if (!bgOff()) size(); }); // hidden, it had no size
    function draw(now) {
      const dt = Math.min(0.05, (now - last) / 1000); last = now;
      if (visible) {
        if (!reduce) t += dt;
        const P = G.polytopes4[which], W = cv.width, H = cv.height, s = Math.min(W, H) * 0.82;
        ctx.clearRect(0, 0, W, H);
        ctx.globalCompositeOperation = "lighter";
        const pts = P.V.map((v) => {
          const r = G.rot4(v, t * 0.21, t * 0.13 + my * 0.8, t * 0.05 + mx * 0.8);
          const k = 1 / (2.3 - r[3]);
          let [x, y, z] = G.rot3([r[0] * k, r[1] * k, r[2] * k], t * 0.07, 0.35);
          const q = 2.6 / (3.2 - z);
          return [W / 2 + x * s * q, H / 2 + y * s * q, r[3], z];
        });
        ctx.lineWidth = 1.1 * dpr;
        P.E.forEach(([i, j]) => {
          const a = pts[i], b = pts[j], w = (a[2] + b[2]) / 2, z = (a[3] + b[3]) / 2;
          const hue = (190 + w * 140 + t * 12) % 360;
          ctx.strokeStyle = `hsla(${hue.toFixed(0)},95%,${(62 + w * 12).toFixed(0)}%,${(0.22 + 0.32 * (z + 1) / 2).toFixed(3)})`;
          ctx.beginPath(); ctx.moveTo(a[0], a[1]); ctx.lineTo(b[0], b[1]); ctx.stroke();
        });
        pts.forEach((p) => {
          ctx.fillStyle = `hsla(${((40 + p[2] * 90 + t * 12) % 360).toFixed(0)},100%,75%,0.75)`;
          ctx.beginPath(); ctx.arc(p[0], p[1], (1.4 + (p[2] + 1)) * dpr, 0, Math.PI * 2); ctx.fill();
        });
        ctx.globalCompositeOperation = "source-over";
      }
      requestAnimationFrame(draw);
    }
    requestAnimationFrame(draw);
  }

  // ---------------------------------------------------------------- stats
  function stats(D) {
    const S = D.stats, Rv = D.review || {};
    const tiles = $("#headliners[data-headliners]") ? [
      [S.new, "new results in the Lean catalogue (assessed as routine)", 0],
      [S.results, "Lean-verified results in the catalogue", 0],
    ] : [
      [S.results, "Lean-verified results", Rv.results, "results"],
      [S.new, "conjectures settled (new results)", 0, "results"],
      [S.theorems, "Lean theorems & lemmas", 0, "kernel"],
      [S.lean_lines, "lines of Lean", 0, "kernel"],
      [S.cert_records, "certificate records", 0, "certs"],
      [S.studies, "exact studies", Rv.studies, "studies"],
      [Rv.prs || 0, "pull requests in review", 0, "blackboard"],
    ];
    const host = $("#stats");
    host.innerHTML = tiles.map(([n, l, plus, to]) => `<${to ? `a href="#${to}"` : "div"} class="stat" data-n="${n}"><div class="n">0</div><div class="l">${esc(l)}${plus ? ` <span class="plus">+${plus} in review</span>` : ""}</div><div class="id"></div></${to ? "a" : "div"}>`).join("");
    host.querySelectorAll(".stat").forEach((el, i) => {
      const n = +el.dataset.n, F = facts(n), idEl = $(".id", el), nEl = $(".n", el);
      let k = 0;
      const show = () => { idEl.innerHTML = F.length ? `${fmt(n)} = ${F[k % F.length]}` : ""; };
      const io = new IntersectionObserver((es) => {
        if (!es[0].isIntersecting) return;
        io.disconnect();
        const t0 = performance.now(), dur = reduce ? 1 : 1400 + i * 120;
        (function up(now) {
          const p = Math.min(1, (now - t0) / dur), e = 1 - Math.pow(1 - p, 4);
          nEl.textContent = fmt(Math.round(n * e));
          if (p < 1) requestAnimationFrame(up);
        })(t0);
        show();
        if (F.length > 1 && !reduce) setInterval(() => { idEl.classList.add("fade"); setTimeout(() => { k++; show(); idEl.classList.remove("fade"); }, 500); }, 4200 + i * 330);
      });
      io.observe(el);
    });
  }

  // ---------------------------------------------------------------- the headliners (homepage)
  // records.json "featured": a short hand-picked list shown as one astrolabe-like wheel. Each
  // medallion draws its own figure (js/figures.js); a click puts that figure in the hub and the
  // full account in the panel. Built to fit one desktop screen, so the builder caps the list.
  const PR_WORD = { merged: "merged", open: "in review", closed: "closed" };
  const prTagHTML = (p) => {
    const what = p.label || (p.repo === "Foundation-0/math0" ? "PR" : p.repo.split("/")[1]);
    return `<a class="pr-tag ${esc(p.state)}" href="https://github.com/${esc(p.repo)}/pull/${p.number}" target="_blank" rel="noopener" title="${esc(p.repo)}#${p.number}">${esc(PR_WORD[p.state] || p.state)} · ${esc(what)} #${p.number}</a>`;
  };
  const proseHTML = (s) => String(s == null ? "" : s).split(/\$([^$]+)\$/).map((part, i) => (i % 2 ? `<span class="tex" data-tex="${esc(part)}"></span>` : esc(part))).join("");
  const plain = (s) => String(s == null ? "" : s).replace(/\$/g, "");

  function featured(D) {
    const KIND = {
      solved: ["Problem solved", "#ffd166"], refuted: ["Disproved", "#ff6b8b"], progress: ["Part settled", "#ff9f5a"],
      record: ["Provisional record", "#67e8f9"], theorem: ["New theorem", "#c4a1ff"],
    };
    // a pick whose every pull request was closed unmerged drops out on the next build
    const F = ((D.records && D.records.featured) || []).filter((f) => !(f.prs && f.prs.length && f.prs.every((p) => p.state === "closed")));
    const sec = $("#headliners"), wheel = $("#hl-wheel"), panel = $("#hl-panel");
    if (!F.length || !window.M0F) { sec.querySelector(".hl").remove(); return; }
    const n = F.length, col = (f) => (KIND[f.kind] || KIND.solved)[1];
    const status = (f) => (!f.prs || !f.prs.length ? "" : f.prs.some((p) => p.state === "open") ? "in review" : "merged");
    const RING = 34, NODE = n <= 8 ? 18 : n <= 10 ? 15.5 : 13.5, HUB = 2 * (RING - NODE / 2 - 3.5);
    wheel.style.setProperty("--node", NODE + "%");
    wheel.style.setProperty("--hub", HUB + "%");
    const ang = (i) => -Math.PI / 2 + (2 * Math.PI * i) / n;

    // decoration: rings, rim ticks and spokes, in the astrolabe's manner (viewBox units: 1% = 10)
    let g = `<g class="spin"><circle class="ring" r="478"/><circle class="ring" r="462"/>`;
    for (let k = 0; k < 360; k += 3) {
      const a = (k * Math.PI) / 180, l = k % 45 === 0 ? 16 : k % 15 === 0 ? 9 : 4;
      g += `<line class="tick" x1="${(478 * Math.cos(a)).toFixed(1)}" y1="${(478 * Math.sin(a)).toFixed(1)}" x2="${((478 - l) * Math.cos(a)).toFixed(1)}" y2="${((478 - l) * Math.sin(a)).toFixed(1)}"/>`;
    }
    g += `</g><circle class="ring dash" r="${RING * 10}"/><circle class="ring" r="${(HUB / 2) * 10 + 6}"/>`;
    F.forEach((f, i) => {
      const a = ang(i), r0 = (HUB / 2) * 10 + 6, r1 = (RING - NODE / 2) * 10 - 4;
      g += `<line class="spoke" data-i="${i}" x1="${(r0 * Math.cos(a)).toFixed(1)}" y1="${(r0 * Math.sin(a)).toFixed(1)}" x2="${(r1 * Math.cos(a)).toFixed(1)}" y2="${(r1 * Math.sin(a)).toFixed(1)}" stroke="${col(f)}"/>`;
    });
    const nodes = F.map((f, i) => {
      const a = ang(i), x = 50 + RING * Math.cos(a), y = 50 + RING * Math.sin(a), side = Math.cos(a) > 0.5 ? " right" : Math.cos(a) < -0.5 ? " left" : Math.sin(a) < 0 ? " up" : "";
      return `<button class="hl-node${side}${status(f) === "in review" ? " review" : ""}" type="button" data-i="${i}" style="left:${x.toFixed(2)}%;top:${y.toFixed(2)}%;--c:${col(f)}" aria-label="${esc(plain(f.name))}. ${esc(plain(f.headline))}">
        <span class="disc"><canvas aria-hidden="true"></canvas></span>
        <span class="lbl"><span class="nm">${proseHTML(f.name)}</span><span class="tg">${esc(f.tag || "")}</span></span></button>`;
    }).join("");
    wheel.innerHTML = `<svg class="hl-deco" viewBox="-500 -500 1000 1000" aria-hidden="true">${g}</svg>
      <button class="hl-hub" type="button" aria-label="Show all headliners"><canvas aria-hidden="true"></canvas>
      <span class="hub-idle"><span class="hub-n">${n}</span><span class="hub-w">headliners</span><span class="hub-h">pick one</span></span></button>${nodes}`;

    const kinds = Object.keys(KIND).filter((k) => F.some((f) => f.kind === k));
    const intro = () => `<div class="hl-k">math<sub>0</sub> · ${n} headliners</div>
      <h3 class="hl-title">The results that settle something</h3>
      <p>Each medallion is one result, drawn as a picture of its own mathematics. Click one to see what it settles, what was known before, how the proof works and how it is checked.</p>
      <ul class="hl-list">${F.map((f, i) => `<li><button type="button" data-i="${i}" style="--c:${col(f)}"><i></i>${proseHTML(f.name)}<span>${esc(f.tag || "")}</span></button></li>`).join("")}</ul>
      <div class="hl-legend">${kinds.map((k) => `<span style="--c:${KIND[k][1]}"><i></i>${KIND[k][0]}</span>`).join("")}<span class="rv"><i></i>in review</span></div>`;
    const detail = (i) => {
      const f = F[i], st = status(f), prev = F[(i - 1 + n) % n], next = F[(i + 1) % n];
      const part = (h, s) => (s ? `<h5>${h}</h5>` + String(s).split(/\n\s*\n/).map((x) => `<p>${proseHTML(x)}</p>`).join("") : "");
      const link = (l) => `<a class="lk" href="${esc(l.url)}"${/^https:/.test(l.url) ? ' target="_blank" rel="noopener"' : ""}>${proseHTML(l.label)} ↗</a>`;
      return `<div class="hl-top"><span class="hl-k" style="color:${col(f)}">${KIND[f.kind] ? KIND[f.kind][0] : ""}${f.tag ? ` · ${esc(f.tag)}` : ""}</span>
        ${st ? `<span class="hl-st ${st === "merged" ? "ok" : "rv"}">${st}</span>` : ""}<button type="button" class="hl-x" aria-label="Back to all headliners">×</button></div>
        <h3 class="hl-title">${proseHTML(f.name)}</h3>
        <p class="hl-head">${proseHTML(f.headline)}</p>
        <div class="hl-claim" style="border-color:${col(f)}" data-tex="${esc(f.claim)}"></div>
        ${part("What it settles", f.breakthrough)}${part("Before", f.before)}${part("How the proof works", f.method)}${part("How it is checked", f.proof)}
        <div class="rec-foot">${(f.links || []).map(link).join("")}${(f.prs || []).map(prTagHTML).join("")}</div>
        <div class="hl-nav"><button type="button" data-go="${(i - 1 + n) % n}">← ${proseHTML(prev.name)}</button><button type="button" data-go="${(i + 1) % n}">${proseHTML(next.name)} →</button></div>`;
    };

    let cur = -1;
    const nodeEls = [...wheel.querySelectorAll(".hl-node")], spokes = [...wheel.querySelectorAll(".spoke")];
    function pick(i, focus) {
      cur = i;
      wheel.classList.toggle("picked", i >= 0);
      nodeEls.forEach((el, j) => { el.classList.toggle("on", j === i); el.setAttribute("aria-pressed", j === i ? "true" : "false"); });
      spokes.forEach((el, j) => el.classList.toggle("on", j === i));
      panel.innerHTML = i >= 0 ? detail(i) : intro();
      panel.scrollTop = 0;
      renderAllTex(panel);
      const cl = $(".hl-claim", panel);
      if (cl) tex(cl, null, true);
      const id = i >= 0 ? "#hl-" + F[i].id : "#headliners";
      if (location.hash !== id && (i >= 0 || location.hash.startsWith("#hl-"))) history.replaceState(null, "", id);
      if (focus && i >= 0 && matchMedia("(max-width: 860px)").matches) panel.scrollIntoView({ block: "start" });
    }
    wheel.addEventListener("click", (e) => {
      const nd = e.target.closest(".hl-node");
      if (nd) pick(+nd.dataset.i === cur ? -1 : +nd.dataset.i, true);
      else if (e.target.closest(".hl-hub")) pick(-1);
    });
    panel.addEventListener("click", (e) => {
      const b = e.target.closest("button"); if (!b) return;
      if (b.classList.contains("hl-x")) pick(-1);
      else if (b.dataset.go != null) pick(+b.dataset.go);
      else if (b.dataset.i != null) pick(+b.dataset.i, true);
    });
    sec.addEventListener("keydown", (e) => {
      if (e.key === "Escape" && cur >= 0) { pick(-1); nodeEls[0].focus(); }
      else if ((e.key === "ArrowRight" || e.key === "ArrowLeft") && cur >= 0 && !e.target.closest("input")) {
        pick((cur + (e.key === "ArrowRight" ? 1 : n - 1)) % n); e.preventDefault();
      }
    });
    const fromHash = () => { const k = F.findIndex((f) => "#hl-" + f.id === location.hash); if (k >= 0) { pick(k); sec.scrollIntoView(); } return k; };
    if (fromHash() < 0) pick(-1);
    window.addEventListener("hashchange", fromHash);

    // drawing: one loop, only while the section is on screen; sizes follow the wheel
    const hubCv = $(".hl-hub canvas", wheel), cvs = nodeEls.map((el) => $("canvas", el));
    const fit = () => {
      const dpr = Math.min(2, window.devicePixelRatio || 1);
      [hubCv, ...cvs].forEach((cv) => { const w = Math.round(cv.clientWidth * dpr); if (w && cv.width !== w) { cv.width = w; cv.height = w; } });
    };
    new ResizeObserver(fit).observe(wheel);
    fit();
    let live = false, t = 7, last = performance.now(), frame = 0;
    new IntersectionObserver((es) => { live = es[0].isIntersecting; }).observe(wheel);
    const cols = F.map(col);
    const paint = () => {
      cvs.forEach((cv, i) => window.M0F.draw(F[i].figure, cv, t + i * 1.7, cols[i], false));
      if (cur >= 0) window.M0F.draw(F[cur].figure, hubCv, t, cols[cur], true);
      else window.M0F.idle(hubCv, t, n, cols);
    };
    (function loop(now) {
      const dt = Math.min(0.05, (now - last) / 1000); last = now;
      if (live && !document.hidden) {
        if (!reduce) t += dt;
        if (!reduce || frame % 30 === 0) paint();
        frame++;
      }
      requestAnimationFrame(loop);
    })(last);
  }

  // The full shelves of theorems and settled problems, on the catalogue page.
  function headliners(D) {
    const data = D.records?.headliners || {};
    const shelves = [
      ["theorems", "Theorems from Math0", "Results developed here. Evidence labels distinguish written proofs from Lean-checked results and identify partial formalizations. Manuscripts have not been peer reviewed; literature priority is not implied.", "Source and context"],
      ["solves", "Problems settled", "Proofs and counterexamples to stated questions, plus exact cases with their open remainder marked. Math0 formalized the OEIS statements in-house; an independent assessor rated those results routine. The manuscripts have not been peer reviewed.", "Original problem"],
    ];
    const host = $("#picks"), SHOW = 9;
    if (!host) return;
    host.innerHTML = shelves.map(([key, title, intro, source]) => `<div class="shelf" id="${key}">
      <h3 class="shelf-h">${title}<span class="cnt">${(data[key] || []).length}</span></h3>
      <p class="shelf-lede">${intro}</p><div class="exhibits">${(data[key] || []).map((r, i) => `<article class="exhibit"${i < SHOW ? "" : " hidden"}>
      <div class="no">Nº ${i + 1}</div><h4>${esc(r.title)}</h4>
      <div class="f tex" data-tex="${esc(r.tex)}"></div><p>${esc(r.text)}</p>
      <div class="rec-foot"><span class="ev">${esc(r.evidence)}</span>
      <a class="lk" href="${esc(r.problem)}">${source} ↗</a>
      <a class="lk" href="${esc(r.url)}">Proof and verification ↗</a>
      ${r.writeup ? `<a class="lk" href="${esc(r.writeup)}">Interactive writeup ↗</a>` : ""}</div></article>`).join("")}</div>
      ${(data[key] || []).length > SHOW ? `<div class="more"><button class="btn" type="button">show all ${data[key].length}</button></div>` : ""}</div>`).join("");
    host.addEventListener("click", (e) => {
      const b = e.target.closest(".more .btn"); if (!b) return;
      const rest = b.closest(".shelf").querySelectorAll(".exhibit[hidden]");
      rest.forEach((x) => { x.hidden = false; });
      $("a", rest[0]).focus({ preventScroll: true });
      b.parentElement.remove();
    });
    renderAllTex(host);
  }

  // ---------------------------------------------------------------- hall of records (site/records.json)
  // A laurel wreath: two mirrored branches of leaves along a circle, drawn in currentColor.
  function laurel() {
    const cx = 60, cy = 58, R = 43, N = 8, a0 = 104, a1 = 246;
    const P = (deg, r) => [cx + r * Math.cos((deg * Math.PI) / 180), cy + r * Math.sin((deg * Math.PI) / 180)];
    const leaf = (x, y, deg, s) => `<ellipse rx="${(7.2 * s).toFixed(2)}" ry="${(2.7 * s).toFixed(2)}" transform="translate(${x.toFixed(2)} ${y.toFixed(2)}) rotate(${deg.toFixed(1)})"/>`;
    const along = (deg, dir, d, s) => { const [x, y] = P(deg, R), r = (dir * Math.PI) / 180; return leaf(x + Math.cos(r) * d * s, y + Math.sin(r) * d * s, dir, s); };
    let leaves = "";
    for (let i = 0; i < N; i++) {
      const t = i / (N - 1), deg = a0 + t * (a1 - a0), s = 1 - 0.32 * t, tan = deg + 90;
      leaves += along(deg, tan - 38, 6.4, s) + along(deg, tan + 38, 6.4, s); // outer leaf, inner leaf
    }
    leaves += along(a1, a1 + 90, 6, 0.6); // the tip
    const [x0, y0] = P(a0, R), [x1, y1] = P(a1, R);
    const branch = `<path class="stem" d="M${x0.toFixed(2)} ${y0.toFixed(2)}A${R} ${R} 0 0 1 ${x1.toFixed(2)} ${y1.toFixed(2)}"/>${leaves}`;
    return `<svg viewBox="0 0 120 120" aria-hidden="true"><g>${branch}</g><g transform="translate(120 0) scale(-1 1)">${branch}</g>` +
      `<path class="rib" d="M50 100Q60 105 66 116M70 100Q60 105 54 116"/></svg>`;
  }

  function hall(D) {
    const R = D.records, sec = $("#records");
    if (!R) { // an older data.json: drop the section and its links
      sec.remove();
      document.querySelectorAll('a[href="#records"]').forEach((a) => { if (a.closest("#sections")) a.remove(); else a.href = "#results"; });
      return;
    }
    const WORDS = ["No", "One", "Two", "Three", "Four", "Five", "Six", "Seven", "Eight", "Nine", "Ten", "Eleven", "Twelve", "Thirteen", "Fourteen", "Fifteen"];
    const word = (n) => WORDS[n] || String(n);
    const ST = { merged: "merged", open: "in review", closed: "closed" };
    const prTag = (p) => {
      const what = p.label || (p.repo === "Foundation-0/math0" ? "PR" : p.repo.split("/")[1]);
      return `<a class="pr-tag ${esc(p.state)}" href="https://github.com/${esc(p.repo)}/pull/${p.number}" target="_blank" rel="noopener" title="${esc(p.repo)}#${p.number}">${esc(ST[p.state] || p.state)} · ${esc(what)} #${p.number}</a>`;
    };
    // Plain text, with $...$ for inline TeX.
    const prose = (s) => String(s == null ? "" : s).split(/\$([^$]+)\$/).map((part, i) => (i % 2 ? `<span class="tex" data-tex="${esc(part)}"></span>` : esc(part))).join("");
    const ext = (url, label) => `<a class="lk" href="${esc(url)}" target="_blank" rel="noopener">${esc(label)} ↗</a>`;
    const wreath = laurel();
    const plaque = (r) => `<article class="plaque g-${esc(r.group)}${r.since ? " since" : ""}" id="rec-${esc(r.id)}">
        <div class="wreath">${wreath}<span class="badge tex" data-tex="${esc(r.badge)}"></span></div>
        <div class="pb"><div class="kind">${esc(r.evidence)}</div><h4>${esc(r.title)}</h4>
        <div class="claim tex" data-tex="${esc(r.claim)}"></div>
        ${r.was ? `<div class="was">before: <span class="tex" data-tex="${esc(r.was)}"></span>${r.was_by ? ` <span class="by">· ${esc(r.was_by)}</span>` : ""}</div>` : ""}
        <p>${prose(r.text)}</p>${r.since ? `<p class="since"><b>Since improved.</b> ${prose(r.since)}</p>` : ""}
        <div class="rec-foot">${ext(r.url, "proof")}${(r.links || []).map((l) => ext(l.url, l.label)).join("")}${r.prs.map(prTag).join("")}</div></div></article>`;
    const exhibit = (s, i) => `<article class="exhibit"><div class="no">Nº ${i + 1}</div><h4>${esc(s.title)}</h4>
        <div class="f tex" data-tex="${esc(s.tex)}"></div><p>${prose(s.text)}</p>
        <div class="rec-foot"><span class="ev">${esc(s.evidence)}</span>${ext(s.url, "files")}${s.prs.map(prTag).join("")}</div></article>`;
    const tileState = (p) => (p.prs.every((x) => x.state === "merged") ? "merged" : p.prs.some((x) => x.state === "open") ? "open" : "closed");

    const groups = Object.keys(R.groups).map((g) => [g, R.groups[g], R.records.filter((r) => r.group === g)]).filter((x) => x[2].length);
    let h = groups.map(([g, G, list]) => `<div class="shelf"><h3 class="shelf-h">${esc(G.title)}<span class="cnt">${list.length}</span></h3>
        ${G.lede ? `<p class="shelf-lede">${esc(G.lede)}</p>` : ""}<div class="plaques">${list.map(plaque).join("")}</div></div>`).join("");
    h += `<div class="shelf"><h3 class="shelf-h">${word(R.showcase.length)} to show first</h3>
        <p class="shelf-lede">The project's tracking issue picks these as the first results to show a visitor. Not all of them are records, and each says how far its proof is checked.</p>
        <div class="exhibits">${R.showcase.map(exhibit).join("")}</div></div>`;
    h += `<div class="shelf"><h3 class="shelf-h">More progress on Erdős problems<span class="cnt">${R.progress.length}</span></h3>
        <p class="shelf-lede">Partial results, finite ranges closed and independent checks. Hover or focus a number to read the result, and click it to open the proof. A dashed medal is still in review.</p>
        <div class="medals" id="medals">${R.progress.map((p, i) => `<a class="medal${tileState(p) === "merged" ? "" : " in-review"}${p.n.length > 4 ? " long" : ""}" href="${esc(p.url)}" target="_blank" rel="noopener" data-i="${i}" aria-label="Erdős ${esc(p.n)}: ${esc(p.text.replace(/\$/g, ""))}"><span class="h">#</span>${esc(p.n)}</a>`).join("")}</div>
        <div class="medal-card" id="medal-card" aria-live="polite"></div></div>`;
    $("#hall").innerHTML = h;

    const nRec = R.records.length, nCon = R.records.filter((r) => r.group === "constants").length;
    $("#records-lede").innerHTML = `${nRec} records from this repository: new best bounds, exact values and corrected statements, ${nCon} of them entered in Terence Tao's table of optimization constants. ` +
      `Below them are ${R.showcase.length} results to show first, ${R.progress.length} further results on Erdős problems` +
      (R.headliners ? `, and the full lists of <a href="#theorems">${R.headliners.theorems.length} theorems</a> and <a href="#solves">${R.headliners.solves.length} problems settled</a>` : "") +
      `. Each plaque gives the previous best, the new result, how it is checked and where the proof is. ` +
      `Written ${esc(R.asof)}. These tables move fast, and a plaque says so when a later result has beaten it.`;
    $("#records-fine").innerHTML = `Taken from the tracking issues ${(R.sources || []).map((u) => `<a href="${esc(u)}" target="_blank" rel="noopener">#${esc(u.split("/").pop())}</a>`).join(" and ")}. ` +
      `Each pull request tag shows its state at the last rebuild of this page. These are research results, not peer-reviewed publications.`;

    const card = $("#medal-card");
    const show = (i) => {
      const p = R.progress[i];
      card.innerHTML = `<h4>Erdős #${esc(p.n)} ${p.prs.map(prTag).join(" ")}</h4><p>${prose(p.text)}</p>`;
      renderAllTex(card);
      $("#medals").querySelectorAll(".medal").forEach((m) => m.classList.toggle("on", +m.dataset.i === i));
    };
    $("#medals").addEventListener("pointerover", (e) => { const m = e.target.closest(".medal"); if (m) show(+m.dataset.i); });
    $("#medals").addEventListener("focusin", (e) => { const m = e.target.closest(".medal"); if (m) show(+m.dataset.i); });
    show(0);
    renderAllTex(sec);
  }

  // ---------------------------------------------------------------- dividers
  function dividers() {
    let uid = 0;
    document.querySelectorAll(".divider").forEach((div) => {
      const name = div.dataset.curve, L = G.lsystems[name];
      const pts = G.lcurve(name), [x, y, w, h] = G.bounds(pts), pad = 2;
      const id = "grad" + uid++;
      div.innerHTML = `<svg viewBox="${x - pad} ${y - pad} ${w + 2 * pad} ${h + 2 * pad}" preserveAspectRatio="xMidYMid meet" aria-hidden="true">
        <defs><linearGradient id="${id}" x1="0" x2="1"><stop offset="0" stop-color="#ffd166"/><stop offset=".33" stop-color="#ff6b8b"/><stop offset=".66" stop-color="#c4a1ff"/><stop offset="1" stop-color="#67e8f9"/></linearGradient></defs>
        <path d="${G.pathFrom(pts)}" stroke="url(#${id})" pathLength="1" stroke-dasharray="1" stroke-dashoffset="1"/></svg>
        <div class="cap">${esc(L.label)} · <span class="tex" data-tex="${esc(L.tex)}"></span></div>`;
      const svg = $("svg", div), path = $("path", div);
      const sw = () => path.setAttribute("stroke-width", ((w + 2 * pad) / Math.max(1, svg.clientWidth)) * Math.max(1.2, Math.min(2, 96 / Math.max(1, svg.clientHeight) * 1.4)));
      sw(); window.addEventListener("resize", sw);
      // With a non-scaling stroke Chrome measures the dash in screen pixels, so the one-dash trick
      // leaves gaps once the curve is wider on screen than in its own units. Drop the dash after drawing.
      const solid = () => { path.style.strokeDasharray = "none"; };
      new IntersectionObserver((es, io) => {
        if (!es[0].isIntersecting) return;
        path.setAttribute("stroke-dashoffset", "0"); path.style.strokeDashoffset = "0"; io.disconnect();
        path.addEventListener("transitionend", solid, { once: true });
        setTimeout(solid, 3600);
      }, { threshold: 0.3 }).observe(div);
      tex($(".tex", div));
    });
  }

  // ---------------------------------------------------------------- results
  function results(D) {
    const S = D.stats, all = D.results.map((r, i) => Object.assign({ no: i + 1 }, r));
    tex($("#results-tex"), `\\#\\{\\,\\varphi \\;:\\; \\mathsf{Lean}\\vdash\\varphi\\,\\} \\;=\\; ${S.results} \\;=\\; ${S.new}+${S.first}+${S.independent}+${S.misformal}`);
    $("#legend").innerHTML = Object.entries(CLS).map(([k, c]) => {
      const sg = G.sigil(G.hash("legend" + k), k);
      return `<span class="li c-${k}"><svg viewBox="0 0 100 100"><path d="${sg.d}" fill="none" stroke="${c.color}" stroke-width="1.6"/></svg><i style="color:${c.color}">${c.glyph}</i> ${esc(c.name)} <span class="dim">· ${esc(c.long)}</span></span>`;
    }).join("");
    const review = all.filter((r) => r.pr).length;
    const filters = [["all", "∀", "All", all.length, "#f5f1e8"]].concat(Object.entries(CLS).map(([k, c]) => [k, c.glyph, c.name, all.filter((r) => r.cls === k).length, c.color]));
    if (review) filters.push(["review", "◌", "In review", review, "#9be564"]);
    const FIRST = 24;
    let cur = "all", q = "", limit = FIRST;
    $("#filters").innerHTML = filters.map(([k, g, n, c, col]) => `<button class="chip${k === cur ? " on" : ""}" data-k="${k}" style="--c:${col}" role="tab"><span class="k">${g}</span>${esc(n)}<span class="cnt">${c}</span></button>`).join("");
    $("#filters").addEventListener("click", (e) => {
      const b = e.target.closest(".chip"); if (!b) return;
      cur = b.dataset.k; limit = FIRST;
      $("#filters").querySelectorAll(".chip").forEach((x) => x.classList.toggle("on", x === b));
      draw();
    });
    $("#q").addEventListener("input", (e) => { q = e.target.value.trim().toLowerCase(); limit = FIRST; draw(); });
    $("#more").addEventListener("click", () => { limit = Infinity; draw(); });
    const modeWord = (m) => (/refute/.test(m) ? "¬ refutes" : "proves");
    function card(r) {
      const sg = G.sigil(G.hash(r.slug), r.cls), c = CLS[r.cls] || CLS.new;
      const rv = r.pr ? r.pr.map((p) => `<span class="review-tag">in review · #${p.number}</span>`).join(" ") : "";
      return `<a class="card c-${r.cls}${r.pr ? " in-review" : ""}" href="${esc(r.url)}" target="_blank" rel="noopener" title="${esc(sg.label)}">
        <svg class="sig" viewBox="0 0 100 100" aria-hidden="true"><path d="${sg.d}"/></svg>
        <div><div class="no">#${String(r.no).padStart(3, "0")} · ${esc(modeWord(r.mode))}</div><div class="t">${esc(r.title)}</div>
        <div class="meta">${esc(r.source)}${r.area ? " · " + esc(r.area) : ""}${r.paper ? " · paper" : ""} ${rv}</div></div>
        <span class="glyph">${c.glyph}</span><div class="decl">${esc(r.decl)}</div></a>`;
    }
    function draw() {
      const list = all.filter((r) => (cur === "all" || r.cls === cur || (cur === "review" && r.pr)) &&
        (!q || (r.title + " " + r.source + " " + r.area + " " + r.decl + " " + r.slug).toLowerCase().includes(q)));
      const shown = list.slice(0, limit);
      $("#cards").innerHTML = shown.length ? shown.map(card).join("") : `<div class="empty">∅ — no result matches <code>${esc(q)}</code></div>`;
      const btn = $("#more");
      btn.hidden = list.length <= shown.length;
      btn.innerHTML = `show all ${list.length} &nbsp;<span class="dim">(Σ the remaining ${list.length - shown.length})</span>`;
    }
    draw();
  }

  // ---------------------------------------------------------------- kernel: packages + marquee
  function kernel(D) {
    const S = D.stats, Rv = D.review || {};
    $("#kernel-lede").innerHTML = `${fmt(S.theorems)} theorems and lemmas in ${fmt(S.lean_lines)} lines of Lean across ${fmt(S.lean_files)} files. Below are the main Mathlib project and ${S.packages - 1} standalone libraries, many of them pure-<code>Init</code> with no Mathlib at all${Rv.packages ? `, plus ${Rv.packages} in review` : ""}. Each card spins a uniform polyhedron.`;
    const hl = (s) => esc(s).replace(/^(theorem|lemma)\b/, '<span class="kw">$1</span>').replace(/(∀|∃|↔|→|≤|≥|≠|¬|∧|∨)/g, '<span class="kw">$1</span>');
    const th = D.theorems || [];
    const rows = [0, 1, 2].map((r) => th.filter((_, i) => i % 3 === r));
    $("#marquee").innerHTML = rows.map((row, i) => {
      const inner = row.map((s) => `<span>${hl(s)}</span>`).join("");
      return `<div class="row" style="--d:${150 + i * 40}s">${inner}${inner}</div>`;
    }).join("");
    const host = $("#pkgs");
    host.innerHTML = D.packages.map((p, i) => {
      const P = G.polyhedra[i % G.polyhedra.length];
      const rv = p.pr ? p.pr.map((x) => ` <span class="review-tag">in review · #${x.number}</span>`).join("") : "";
      const pend = p.pending ? p.pending.map((n) => ` <span class="pending-tag">Δ #${n}</span>`).join("") : "";
      return `<a class="pkg${i === 0 ? " main" : ""}${p.pr ? " in-review" : ""}" href="${esc(p.url)}" target="_blank" rel="noopener">
        <div><canvas data-i="${i % G.polyhedra.length}" width="240" height="240"></canvas><div class="solid">${esc(P.name)}<br>${esc(P.conf)}</div></div>
        <div><h3>${esc(p.name)}${rv}${pend}</h3><p class="d">${esc(p.desc)}</p>
        <div class="nums"><span><b>${fmt(p.theorems)}</b> theorems</span><span><b>${fmt(p.lines)}</b> lines</span><span><b>${fmt(p.files)}</b> files</span></div></div>
        ${p.sample ? `<div class="thm">${hl(p.sample)} := …</div>` : ""}</a>`;
    }).join("");
    const live = new Set();
    const io = new IntersectionObserver((es) => es.forEach((e) => (e.isIntersecting ? live.add(e.target) : live.delete(e.target))));
    host.querySelectorAll("canvas").forEach((c) => io.observe(c));
    let t = 0, last = performance.now();
    (function spin(now) {
      const dt = Math.min(0.05, (now - last) / 1000); last = now;
      if (!reduce) t += dt;
      live.forEach((cv) => {
        const P = G.polyhedra[+cv.dataset.i], ctx = cv.getContext("2d"), W = cv.width, s = W * 0.5;
        ctx.clearRect(0, 0, W, W);
        ctx.globalCompositeOperation = "lighter";
        const pts = P.V.map((v) => { const [x, y, z] = G.rot3(v, t * 0.5 + +cv.dataset.i, 0.45 + Math.sin(t * 0.3) * 0.3); const q = 2.4 / (3.2 - z); return [W / 2 + x * s * q, W / 2 + y * s * q, z]; });
        ctx.lineWidth = 2;
        P.E.forEach(([i, j]) => {
          const a = pts[i], b = pts[j], z = (a[2] + b[2]) / 2;
          ctx.strokeStyle = `hsla(${(180 + z * 60 + +cv.dataset.i * 27 + t * 15) % 360},90%,65%,${0.35 + 0.45 * (z + 1) / 2})`;
          ctx.beginPath(); ctx.moveTo(a[0], a[1]); ctx.lineTo(b[0], b[1]); ctx.stroke();
        });
        ctx.globalCompositeOperation = "source-over";
      });
      requestAnimationFrame(spin);
    })(last);
  }

  // ---------------------------------------------------------------- certificate astrolabe
  function astrolabe(D) {
    const S = D.stats, Rv = D.review || {};
    $("#certs-lede").innerHTML = `${S.cert_families} certificate families in ${S.cert_domains} domains, holding ${fmt(S.cert_records)} machine-readable records${Rv.cert_families ? ` (plus ${Rv.cert_families} families in review)` : ""}. Where possible, two checkers that share no code must agree. Hover the rim; click a family to open it.`;
    const svg = $("#astro"), info = $("#astro-info");
    const doms = D.certs, nd = doms.length;
    const hues = doms.map((_, i) => `hsl(${Math.round((i * 360) / nd + 40) % 360},90%,66%)`);
    const leaves = [];
    doms.forEach((d, di) => d.families.forEach((f) => leaves.push({ f, di })));
    const slots = leaves.length + nd * 1.5;
    let pos = 0.75;
    const RL = 310, RD = 196;
    leaves.forEach((L, i) => { if (i && leaves[i - 1].di !== L.di) pos += 1.5; L.a = (pos / slots) * Math.PI * 2 - Math.PI / 2; pos++; });
    const domA = doms.map((_, di) => { const ls = leaves.filter((l) => l.di === di); return ls.length ? (ls[0].a + ls[ls.length - 1].a) / 2 : 0; });
    const P = (r, a) => [r * Math.cos(a), r * Math.sin(a)];
    let h = "";
    // decorative astrolabe rings
    h += `<g class="spin">`;
    [RL - 18, RL + 4, 520, 540].forEach((r) => (h += `<circle class="ring" r="${r}"/>`));
    for (let k = 0; k < 360; k += 2) {
      const a = (k * Math.PI) / 180, l = k % 30 === 0 ? 14 : k % 10 === 0 ? 8 : 4;
      const [x1, y1] = P(540, a), [x2, y2] = P(540 - l, a);
      h += `<line class="tick" x1="${x1.toFixed(1)}" y1="${y1.toFixed(1)}" x2="${x2.toFixed(1)}" y2="${y2.toFixed(1)}"/>`;
      if (k % 30 === 0) { const [tx, ty] = P(506, a); h += `<text x="${tx.toFixed(1)}" y="${ty.toFixed(1)}" font-size="12" text-anchor="middle" dominant-baseline="middle" opacity=".55" transform="rotate(${k + 90} ${tx.toFixed(1)} ${ty.toFixed(1)})">${k}°</text>`; }
    }
    h += `</g>`;
    // domain sector arcs
    doms.forEach((d, di) => {
      const ls = leaves.filter((l) => l.di === di); if (!ls.length) return;
      const a0 = ls[0].a - 0.02, a1 = ls[ls.length - 1].a + 0.02, r = RL - 18;
      const [x0, y0] = P(r, a0), [x1, y1] = P(r, a1);
      h += `<path d="M${x0.toFixed(1)} ${y0.toFixed(1)}A${r} ${r} 0 ${a1 - a0 > Math.PI ? 1 : 0} 1 ${x1.toFixed(1)} ${y1.toFixed(1)}" stroke="${hues[di]}" stroke-width="5" fill="none" opacity=".85"/>`;
    });
    // star polygon {n/k} through the domain nodes
    let step = Math.max(1, Math.floor((nd - 1) / 2)); while (step > 1 && G.gcd(nd, step) !== 1) step--;
    const visited = []; let cur = 0;
    for (let k = 0; k <= nd; k++) { visited.push(P(RD, domA[cur])); cur = (cur + step) % nd; }
    h += `<path d="${G.pathFrom(visited)}" fill="none" stroke="rgba(255,255,255,.28)" stroke-width="1"/>`;
    h += `<circle class="ring" r="${RD}" stroke-dasharray="3 5"/>`;
    // links
    leaves.forEach((L, i) => {
      const [x0, y0] = P(RD, domA[L.di]), [x1, y1] = P(RL - 30, L.a), [c0x, c0y] = P(RD + 90, domA[L.di]), [c1x, c1y] = P(RL - 100, L.a);
      h += `<path class="link" data-i="${i}" d="M${x0.toFixed(1)} ${y0.toFixed(1)}C${c0x.toFixed(1)} ${c0y.toFixed(1)} ${c1x.toFixed(1)} ${c1y.toFixed(1)} ${x1.toFixed(1)} ${y1.toFixed(1)}" stroke="${hues[L.di]}"/>`;
    });
    doms.forEach((d, di) => { const [x, y] = P(RD, domA[di]); h += `<line x1="0" y1="0" x2="${x.toFixed(1)}" y2="${y.toFixed(1)}" stroke="${hues[di]}" opacity=".5"/>`; });
    // leaves
    leaves.forEach((L, i) => {
      const deg = (L.a * 180) / Math.PI, flip = Math.cos(L.a) < 0;
      const [x, y] = P(RL - 30, L.a), [tx, ty] = P(RL + 14, L.a);
      const r = 2.5 + Math.min(6, Math.log10(1 + L.f.records) * 1.4);
      let name = L.f.name; if (name.length > 30) name = name.slice(0, 29) + "…";
      h += `<g class="leaf${L.f.pr ? " review" : ""}" data-i="${i}"><circle cx="${x.toFixed(1)}" cy="${y.toFixed(1)}" r="${r.toFixed(1)}" fill="${L.f.pr ? "none" : hues[L.di]}" stroke="${hues[L.di]}"/>
        <text x="${tx.toFixed(1)}" y="${ty.toFixed(1)}" dominant-baseline="middle" text-anchor="${flip ? "end" : "start"}" transform="rotate(${flip ? deg + 180 : deg} ${tx.toFixed(1)} ${ty.toFixed(1)})">${esc(name)}</text></g>`;
    });
    // domain nodes
    doms.forEach((d, di) => {
      const a = domA[di], [x, y] = P(RD, a), [lx, ly] = P(RD - 16, a), flip = Math.cos(a) < 0, deg = (a * 180) / Math.PI;
      h += `<g class="dom" data-d="${di}" style="cursor:pointer"><circle cx="${x.toFixed(1)}" cy="${y.toFixed(1)}" r="7" fill="${hues[di]}"/>
        <text class="dom-label" x="${lx.toFixed(1)}" y="${ly.toFixed(1)}" text-anchor="${flip ? "start" : "end"}" dominant-baseline="middle" fill="${hues[di]}" transform="rotate(${flip ? deg + 180 : deg} ${lx.toFixed(1)} ${ly.toFixed(1)})">${esc(d.name)}</text></g>`;
    });
    h += `<circle r="44" fill="rgba(7,6,15,.85)" stroke="rgba(255,255,255,.25)"/><text x="-2" y="4" text-anchor="middle" dominant-baseline="middle" font-size="26" font-style="italic">math<tspan font-size="16" dy="6" fill="#ffd166">0</tspan></text>`;
    svg.innerHTML = h;
    const links = svg.querySelectorAll(".link");
    function showLeaf(i) {
      const L = leaves[i], f = L.f, d = doms[L.di];
      links.forEach((l) => l.classList.toggle("hot", +l.dataset.i === i));
      info.innerHTML = `<div class="k">${esc(d.name)}</div><h4>${esc(f.name)}</h4><div style="font-size:14px;color:#d6cfe4">${esc(f.title)}</div>
        ${f.records ? `<div class="big">${fmt(f.records)}</div><div class="k">certificate records</div>` : ""}
        ${f.pr ? f.pr.map((p) => `<span class="review-tag">in review · #${p.number}</span>`).join(" ") : ""}${f.pending ? f.pending.map((n) => ` <span class="pending-tag">Δ #${n}</span>`).join("") : ""}
        <div class="k" style="margin-top:8px">click the name to open certs/${esc(d.dir)}/${esc(f.dir)}</div>`;
    }
    function showDom(di) {
      const d = doms[di], rec = d.families.reduce((s, f) => s + f.records, 0);
      links.forEach((l) => l.classList.toggle("hot", leaves[+l.dataset.i].di === di));
      info.innerHTML = `<div class="k">domain</div><h4 style="color:${hues[di]}">${esc(d.name)}</h4><div class="big">${d.families.length}</div><div class="k">families · ${fmt(rec)} records</div>
        <ul>${d.families.slice(0, 9).map((f) => `<li>${esc(f.name)}</li>`).join("")}${d.families.length > 9 ? `<li>… and ${d.families.length - 9} more</li>` : ""}</ul>`;
    }
    svg.addEventListener("pointerover", (e) => {
      const lf = e.target.closest(".leaf"), dm = e.target.closest(".dom");
      if (lf) showLeaf(+lf.dataset.i); else if (dm) showDom(+dm.dataset.d);
    });
    svg.addEventListener("click", (e) => {
      const lf = e.target.closest(".leaf");
      if (lf) window.open(leaves[+lf.dataset.i].f.url, "_blank", "noopener");
    });
    showDom(doms.reduce((b, d, i) => (d.families.length > doms[b].families.length ? i : b), 0));
  }

  // ---------------------------------------------------------------- periodic table of studies
  function periodic(D) {
    const S = D.stats, Rv = D.review || {};
    const CAT = { lean: ["Lean + exact ℚ", "#c4a1ff"], exact: ["exact ℚ / ℤ", "#67e8f9"], track: ["tracks", "#ffd166"], expedition: ["expeditions & audits", "#ff6b8b"] };
    $("#studies-lede").innerHTML = `${S.studies} studies in exact rational and integer arithmetic, no floating point${Rv.studies ? `, plus ${Rv.studies} in open pull requests (green underline)` : ""}. Atomic numbers are alphabetical and the mass is in KiB. Hover an element; click to open it.`;
    $("#ptable-legend").innerHTML = Object.values(CAT).map(([n, c]) => `<span><i style="--c:${c}"></i>${esc(n)}</span>`).join("") + (Rv.studies ? `<span><i style="--c:#9be564"></i>in review</span>` : "");
    const card = $("#element-card");
    const host = $("#ptable");
    host.innerHTML = D.studies.map((s, i) => {
      const c = CAT[s.cat] ? CAT[s.cat][1] : "#67e8f9";
      const mass = s.kb != null ? s.kb : s.files;
      return `<a class="el${s.pr ? " in-review" : ""}" href="${esc(s.url)}" target="_blank" rel="noopener" style="--c:${c}" data-i="${i}" title="${esc(s.title)}">
        <span class="z">${i + 1}</span><span class="mass">${fmt(mass)}</span><span class="sym">${esc(s.symbol)}</span><span class="nm">${esc(s.short)}</span>${s.pr ? '<span class="rv"></span>' : ""}</a>`;
    }).join("");
    function show(i) {
      const s = D.studies[i];
      const tags = (s.pr ? s.pr.map((p) => ` <span class="review-tag">in review · #${p.number}</span>`).join("") : "") + (s.pending ? s.pending.map((n) => ` <span class="pending-tag">Δ #${n} pending</span>`).join("") : "");
      card.innerHTML = `<div class="big">${esc(s.symbol)}</div><div><h4>${i + 1} · ${esc(s.title)}${tags}</h4><p>${esc(s.lede || "")} <span class="dim">· ${s.files} files${s.kb != null ? ` · ${fmt(s.kb)} KiB` : ""}</span></p></div>`;
    }
    host.addEventListener("pointerover", (e) => { const el = e.target.closest(".el"); if (el) show(+el.dataset.i); });
    host.addEventListener("focusin", (e) => { const el = e.target.closest(".el"); if (el) show(+el.dataset.i); });
    show(Math.max(0, D.studies.findIndex((s) => s.dir === "stepanov")));
  }

  // ---------------------------------------------------------------- frontier
  function frontier(D) {
    const Rv = D.review || {};
    const tags = (x) => (x.pr ? x.pr.map((p) => ` <span class="review-tag">in review · #${p.number}</span>`).join("") : "") + (x.pending ? x.pending.map((n) => ` <span class="pending-tag">Δ #${n}</span>`).join("") : "");
    $("#projects").innerHTML = D.projects.map((p) => `<a class="project ${esc(p.kind)}${p.pr ? " in-review" : ""}" href="${esc(p.url)}" target="_blank" rel="noopener">
      <div class="kind">${esc(p.kind)} · ${esc(p.dir)}</div><h3>${esc(p.title)}${tags(p)}</h3>
      ${p.tex ? `<div class="f tex" data-tex="${esc(p.tex)}"></div>` : ""}${p.desc ? `<p>${esc(p.desc)}</p>` : ""}</a>`).join("");
    renderAllTex($("#projects"));

    const prs = D.prs || [];
    const held = prs.filter((p) => p.status === "final fixes").length;
    $("#bb-lede").innerHTML = prs.length
      ? `${prs.length} open pull requests. Their folders already appear above with an <span class="review-tag">in review</span> tag; once a PR merges, the next build removes the tag. Changes to existing folders are marked <span class="pending-tag">Δ</span>.` +
        (held ? ` ${held} of them are checked and wait only on final fixes and polish (CI jobs, wording, citations) before merging.` : "")
      : `No open pull requests right now: everything on this page is merged.`;
    const BOX = {
      math: ["Math checked", "A reviewer re-derived or re-computed the mathematics and found it correct."],
      repro: ["Computations reproduce", "A reviewer re-ran the exact verifiers and got the same certificates, byte for byte."],
      lean: ["Lean proof checked", "A reviewer confirmed the Lean 4 proofs build and use only the standard axioms."],
    };
    const STATUS = {
      "final fixes": "checked · held for final fixes and polish",
      "awaiting review": "awaiting review",
      "in review": "in review",
      "approved": "approved · merging soon",
      "draft": "draft",
    };
    const boxes = (p) => {
      if (p.kind === "site") return `<div class="checks"><span class="st">site or tooling change</span></div>`;
      if (p.kind === "statements") return `<div class="checks"><span class="st">unproved statements · no proofs claimed</span></div>`;
      const c = p.checks || {};
      return `<div class="checks">${Object.keys(BOX).filter((k) => k in c).map((k) =>
        `<span class="box${c[k] ? " on" : ""}" title="${esc(BOX[k][1])}"><i>${c[k] ? "☑" : "☐"}</i>${esc(BOX[k][0])}</span>`).join("")}
        <span class="st${p.status === "final fixes" ? " held" : ""}">${esc(STATUS[p.status] || p.status || "")}</span></div>`;
    };
    const PRS = 18, more = $("#prs-more");
    $("#prs").innerHTML = prs.map((p, i) => {
      const what = p.adds.map((a) => "+ " + a).concat(p.changes.map((c) => "Δ " + c), (p.other || []).map((o) => "+ " + o));
      return `<li${i < PRS ? "" : " hidden"}><a href="${esc(p.url)}" target="_blank" rel="noopener"><span class="num">#${p.number}</span>${esc(p.title)}</a>${p.draft ? '<span class="draft">draft</span>' : ""}
        ${what.length ? `<span class="adds">${what.map(esc).join(" · ")}</span>` : ""}${boxes(p)}</li>`;
    }).join("");

    more.hidden = prs.length <= PRS;
    more.textContent = `show all ${prs.length}`;
    more.addEventListener("click", () => {
      $("#prs").querySelectorAll("li[hidden]").forEach((li, i) => { li.hidden = false; if (!i) $("a", li).focus({ preventScroll: true }); });
      more.hidden = true;
    });

    const st = D.statements, os = $("#open-statements");
    if (!st) { os.remove(); return; }
    os.innerHTML = `<h4>Open targets · ${st.names.length} unproved statements${tags(st)}</h4>
      <p>${esc(st.lede)} Each file ends in <span class="sorry">:= sorry</span>: these are targets, not results, and none of them is counted as a theorem on this page. <a href="${esc(st.url)}" target="_blank" rel="noopener">Browse the statements ↗</a></p>
      <div class="cloud">${st.names.map((n) => `<span>${esc(n)}</span>`).join("")}</div>`;
    if (!prs.length && !st) $("#blackboard").remove();
  }

  // ---------------------------------------------------------------- writeups (homepage; blog/posts.json)
  function writeups() {
    const host = $("#wr-list"), sec = $("#writeups");
    if (!host) return;
    const drop = () => { sec.previousElementSibling.remove(); sec.remove(); };
    fetch("blog/posts.json", { cache: "no-cache" }).then((r) => { if (!r.ok) throw new Error(r.status); return r.json(); }).then((posts) => {
      if (!posts.length) return drop();
      host.innerHTML = posts.slice(0, 4).map((p, i) => {
        const fam = ["new", "first", "independent"][i % 3], sg = G.sigil(G.hash(p.slug), fam);
        return `<article class="wr c-${fam}"><svg class="sig" viewBox="0 0 100 100" aria-hidden="true"><path d="${sg.d}"/></svg>
          <div><p class="meta">${esc(p.category_label)} · ${esc(p.date_text)} · ${p.minutes} min read${p.status === "draft" ? ' <span class="draft-tag">draft</span>' : ""}</p>
          <h3><a href="${esc(p.url)}">${p.title_html}</a></h3></div></article>`;
      }).join("");
    }).catch(drop);
  }

  // ---------------------------------------------------------------- scroll: worlds, nav, HUD
  function scrollWorlds() {
    let els = Array.from(document.querySelectorAll("[data-scene]"));
    const navs = Array.from(document.querySelectorAll("#nav .links a[href^='#'], #sections a"));
    const bg = window.M0BG;
    let here = null;
    const ss = (a, b, x) => { const t = Math.min(1, Math.max(0, (x - a) / (b - a))); return t * t * (3 - 2 * t); };
    function update() {
      els = els.filter((el) => el.isConnected);
      const mid = window.innerHeight * 0.5;
      for (let i = 0; i < els.length; i++) {
        const r = els[i].getBoundingClientRect();
        if (r.top <= mid && r.bottom > mid) {
          const sc = +els[i].dataset.scene, nx = els[i + 1] ? +els[i + 1].dataset.scene : sc;
          const local = (mid - r.top) / r.height, k = ss(0.82, 1.0, local);
          const dim = +els[i].dataset.dim, ndim = els[i + 1] ? +els[i + 1].dataset.dim : dim;
          if (bg) { bg.target = sc + (nx - sc) * k; bg.dimTarget = dim + (ndim - dim) * k; }
          const id = els[i].id;
          if (id !== here) {
            here = id;
            navs.forEach((a) => {
              const on = a.getAttribute("href") === "#" + id, bar = a.parentElement;
              a.classList.toggle("on", on);
              if (on) a.setAttribute("aria-current", "true"); else a.removeAttribute("aria-current");
              if (on && bar.scrollWidth > bar.clientWidth) bar.scrollTo({ left: a.offsetLeft - (bar.clientWidth - a.offsetWidth) / 2, behavior: "smooth" });
            });
          }
          break;
        }
      }
    }
    window.addEventListener("scroll", update, { passive: true });
    window.addEventListener("resize", update);
    update();
    if (!bg) return;
    const w = $("#hud-world"), f = $("#hud-f"), z = $("#hud-z");
    setInterval(() => {
      const n = bg.names[Math.round(bg.scene)] || bg.names[0];
      w.textContent = "world · " + n[0];
      f.textContent = n[1];
      const [x, y] = bg.mouse;
      z.textContent = `cursor  z = ${x.toFixed(3)} ${y < 0 ? "−" : "+"} ${Math.abs(y).toFixed(3)}i`;
    }, 120);
  }

  // A link to a section is followed before the sections have their content, so go there again once
  // they do, and once more when the fonts settle, unless the reader has moved by then.
  function land() {
    const id = decodeURIComponent(location.hash.slice(1)), el = id && !id.startsWith("hl-") && document.getElementById(id);
    if (!el) return;
    let moved = false;
    ["wheel", "touchstart", "keydown", "pointerdown"].forEach((t) => window.addEventListener(t, () => { moved = true; }, { once: true, passive: true }));
    const go = () => { if (!moved) el.scrollIntoView({ behavior: "instant", block: "start" }); };
    go();
    document.fonts.ready.then(() => requestAnimationFrame(go));
  }

  // ---------------------------------------------------------------- boot
  function boot(D) {
    const repo = D.repo || "https://github.com/Foundation-0/math0";
    $("#gh-link").href = repo; $("#foot-gh").href = repo;
    stats(D);
    if ($("#headliners[data-headliners]")) {
      try { featured(D); } catch (e) { console.error("headliners:", e); }
    } else {
      try { headliners(D); } catch (e) { console.error("theorems and solves:", e); }
      try { hall(D); } catch (e) { console.error("hall of records:", e); }
      results(D); kernel(D); astrolabe(D); periodic(D); frontier(D);
    }
    land();
    const sha = (D.commit || "").slice(0, 7);
    $("#build").innerHTML = `built ${esc(D.generated)}${sha ? ` from <a href="${esc(repo)}/commit/${esc(D.commit)}">${esc(sha)}</a>` : ""} · data: catalog.json, the tree, and ${(D.prs || []).length} open PRs · <a href="repo/">repo</a>`;
  }

  document.addEventListener("DOMContentLoaded", () => {
    if ($("#headliners[data-headliners]") && /^(#(?:records|hall|theorems|solves|results|kernel|certs|studies|frontier|blackboard|open-statements)$|#rec-)/.test(location.hash)) {
      location.replace("catalog.html" + location.hash);
      return;
    }
    renderAllTex();
    floatingFormulae();
    heroPolytope();
    dividers();
    writeups();
    scrollWorlds();
    fetch("data.json", { cache: "no-cache" })
      .then((r) => { if (!r.ok) throw new Error(r.status); return r.json(); })
      .then(boot)
      .catch((e) => {
        console.error(e);
        $("#stats").innerHTML = `<div class="stat"><div class="l">data.json is missing. Run <code>python scripts/build_site.py</code> first.</div></div>`;
      });
  });
})();
