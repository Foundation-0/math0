/* math0 · blog.js: the blog pages. Maths, sigils, the background world, reading progress and the contents rail.
   The figures inside a post run on their own, from heroes.js. */
(function () {
  "use strict";
  const G = window.M0G, bg = window.M0BG, body = document.body;
  const each = (sel, f) => document.querySelectorAll(sel).forEach(f);

  each("svg.sig[data-slug]", (svg) => {
    const path = document.createElementNS("http://www.w3.org/2000/svg", "path");
    path.setAttribute("d", G.sigil(G.hash(svg.dataset.slug), svg.dataset.family).d);
    svg.appendChild(path);
  });

  const dim = +body.dataset.dim, rest = +body.dataset.rest || 0, bar = document.getElementById("progress");
  if (bg) { bg.scene = bg.target = +body.dataset.scene; bg.dim = 0; bg.dimTarget = dim; bg.rest = rest; }

  const links = [...document.querySelectorAll(".toc a")];
  const heads = links.map((a) => document.getElementById(decodeURIComponent(a.hash.slice(1))));
  let here = -2, scheduled = false;
  function update() {
    const y = window.scrollY, room = document.documentElement.scrollHeight - window.innerHeight;
    scheduled = false;
    let k = -1;
    heads.forEach((h, i) => { if (h && h.getBoundingClientRect().top < 140) k = i; });
    if (bar) bar.style.transform = `scaleX(${room > 0 ? Math.min(1, y / room) : 0})`;
    // the world is bright behind the title and sinks to near black behind the text
    if (bg && rest) bg.dimTarget = rest + (dim - rest) * Math.max(0, 1 - y / (window.innerHeight * 0.55));
    if (k !== here) {
      here = k;
      links.forEach((a, i) => { if (i === k) a.setAttribute("aria-current", "true"); else a.removeAttribute("aria-current"); });
    }
  }
  function schedule() {
    if (scheduled) return;
    scheduled = true;
    requestAnimationFrame(update);
  }
  window.addEventListener("scroll", schedule, { passive: true });
  window.addEventListener("resize", schedule);

  document.addEventListener("DOMContentLoaded", () => {
    if (window.katex) each(".tex[data-tex]", (el) => window.katex.render(el.dataset.tex, el, { displayMode: el.classList.contains("block"), throwOnError: false }));
    // an inline formula too long for a narrow column becomes a line of its own that scrolls
    each(".prose .tex:not(.block)", (el) => {
      const room = el.closest("p, li, td, th, h2, h3, blockquote, figcaption") || el.parentElement;
      if ([...el.querySelectorAll(".base")].some((b) => b.offsetWidth > room.clientWidth) && !el.closest("table")) el.classList.add("block");
    });
    // maths wider than the column scrolls on its own, so the keyboard has to be able to reach it
    const reach = () => each(".tex.block", (el) => { if (el.scrollWidth > el.clientWidth + 1) el.tabIndex = 0; });
    reach();
    if (document.fonts) document.fonts.ready.then(reach);
    schedule();
  });
})();
