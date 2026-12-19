// The Repo page (site/repo/): a working view for contributors and maintainers, rendered from
// site/repo.json, which scripts/build_site.py writes next to the public data.json.
//
// Five views behind hash routes: #queue (default), #merged, #people, #coverage, #guide.
// #pr-<n> opens the queue with that pull request expanded. Queue filters live in the hash
// (#queue?q=…&lane=…&kind=…&flag=…&sort=…), so a filtered view can be linked.
(function () {
  "use strict";
  const $ = (s, el = document) => el.querySelector(s);
  const $$ = (s, el = document) => [...el.querySelectorAll(s)];
  const esc = (s) => String(s == null ? "" : s).replace(/[&<>"']/g, (c) => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;" }[c]));
  const fmt = (n) => (n == null ? "–" : Number(n).toLocaleString("en-US"));
  const plural = (n, one, many) => `${fmt(n)} ${n === 1 ? one : many || one + "s"}`;
  const now = new Date();
  const days = (d) => (d ? Math.max(0, Math.floor((now - new Date(d + "T00:00:00Z")) / 864e5)) : null);
  const ago = (n) => (n == null ? "–" : n === 0 ? "today" : n === 1 ? "yesterday" : `${n}d ago`);
  const ext = { target: "_blank", rel: "noopener" };
  const extAttr = `target="${ext.target}" rel="${ext.rel}"`;

  // Each next step belongs to whoever has to act on it. Order: the order to work through them.
  const LANES = [
    { k: "maint", name: "Maintainers", c: "var(--maint)" },
    { k: "review", name: "Reviewers", c: "var(--review)" },
    { k: "author", name: "Authors", c: "var(--author)" },
    { k: "wait", name: "Waiting", c: "var(--wait)" },
  ];
  const STEPS = {
    "ready to merge": { lane: "maint", d: "Approved, and CI passes at the head commit." },
    "maintainer call": { lane: "maint", d: "A change request needs a maintainer decision or a licence answer." },
    "needs review": { lane: "review", d: "No review yet." },
    "needs re-review": { lane: "review", d: "The author has pushed since every standing change request." },
    "needs verdict": { lane: "review", d: "Reviewed, but no review approves or requests changes." },
    "fix CI": { lane: "author", d: "Approved, but CI fails at the head commit." },
    "author fixes": { lane: "author", d: "Changes were requested on the current head." },
    "author: draft": { lane: "author", d: "Still a draft." },
    "waiting on CI": { lane: "wait", d: "Approved; CI is still running at the head commit." },
    "waiting on another PR": { lane: "wait", d: "A change request names another open PR that has to land first." },
  };
  const STEP_ORDER = Object.keys(STEPS);
  const laneOf = (next) => (STEPS[next] || { lane: "wait" }).lane;
  const laneColor = (k) => (LANES.find((l) => l.k === k) || LANES[3]).c;
  const BOX = { math: ["M", "Math checked"], repro: ["R", "Computations reproduce"], lean: ["L", "Lean proof checked"] };
  const VERDICT = { approved: "Approved", changes: "Changes requested", commented: "Commented", dismissed: "Dismissed" };
  const VERDICT_REVIEW = { approved: "approving", changes: "change-request", commented: "comment" };
  const KINDS = [["all", "All"], ["math", "Math"], ["statements", "Statements"], ["site", "Site & tooling"]];
  const FLAGS = [
    ["cifail", "CI failing at head", "var(--bad)", (p) => p.ci && p.ci.state === "failing"],
    ["stale", "idle 7+ days", "var(--chg)", (p) => p.idle >= 7],
    ["fixes", "held for final fixes", "var(--ok)", (p) => p.status === "final fixes"],
    ["suggest", "polish only? a maintainer can confirm", "var(--author)", (p) => p.polish && p.polish.suggest],
  ];

  // a sigil for each pull request, drawn from its number the way the public site draws one for each result:
  // a hypotrochoid for mathematics, a rose for statements, a Lissajous figure for site and tooling
  const G = window.M0G;
  const SHAPE = { math: "new", statements: "first", site: "independent" };
  const sigils = {};
  const sigil = (p) => {
    if (!G) return "<span></span>";
    const d = sigils[p.number] || (sigils[p.number] = G.sigil(G.hash("pr#" + p.number), SHAPE[p.kind] || "new").d);
    return `<svg class="sgl" viewBox="0 0 100 100" aria-hidden="true"><path d="${d}"/></svg>`;
  };

  // TeX lines under the headings: KaTeX when it has loaded, the plain-text fallback otherwise
  const tex = (el, src, plain) => {
    if (!el) return;
    if (src != null) { el.dataset.tex = src; el.textContent = plain; }
    if (!window.katex || !el.dataset.tex) return;
    try { window.katex.render(el.dataset.tex, el, { throwOnError: false }); el.classList.remove("raw"); } catch (e) { /* keep the fallback */ }
  };
  window.addEventListener("load", () => $$("[data-tex]").forEach((el) => tex(el)));
  const hex = { maint: "#ffd166", review: "#67e8f9", author: "#c4a1ff", wait: "#9d97b2" };

  // the backdrop fades in once its one frame is drawn
  requestAnimationFrame(() => requestAnimationFrame(() => { const bg = $("#bg"); if (bg) bg.classList.add("on"); }));

  let D = null;
  const built = { queue: false, merged: false, people: false, coverage: false, guide: false };

  // avatars: GitHub's image, falling back to the initial underneath when it does not load
  const avatar = (login, cls = "", title = "") =>
    `<span class="av ${cls}"${title ? ` title="${esc(title)}"` : ""}>${esc((login || "").replace(/[^a-z0-9]/gi, "").charAt(0) || "·")}${login ? `<img src="https://github.com/${encodeURIComponent(login)}.png?size=64" alt="" loading="lazy" decoding="async">` : ""}</span>`;
  document.addEventListener("error", (e) => { if (e.target.tagName === "IMG" && e.target.parentNode.classList.contains("av")) e.target.remove(); }, true);

  fetch("../repo.json", { cache: "no-cache" })
    .then((r) => { if (!r.ok) throw new Error(r.status); return r.json(); })
    .then((data) => { D = data; boot(); })
    .catch(() => {
      $("#load").innerHTML = `<div class="empty">No <code>repo.json</code> here. Run <code>python scripts/build_site.py</code> to write it, then serve <code>site/</code>.</div>`;
    });

  // ------------------------------------------------------------------ shell & routing
  function boot() {
    $("#load").remove();
    const sha = (D.commit || "").slice(0, 7);
    const g = D.generated ? new Date(D.generated.replace(" UTC", "Z").replace(" ", "T")) : null;
    const rel = g && !isNaN(g) ? relTime(g) : esc(D.generated);
    $("#built").innerHTML = `<span title="${esc(D.generated)}">Built ${rel}</span>${sha ? ` · <a href="${esc(D.repo)}/commit/${esc(D.commit)}" ${extAttr}>${esc(sha)}</a>` : ""}`;
    $("#foot").innerHTML = `math0 · repo view · built ${esc(D.generated)}${sha ? ` from <a href="${esc(D.repo)}/commit/${esc(D.commit)}" ${extAttr}>${esc(sha)}</a>` : ""} · <a href="../">public site</a> · <a href="${esc(D.repo)}" ${extAttr}>GitHub</a>`;
    $("#gh").href = D.repo;
    $("#n-queue").textContent = (D.prs || []).length;
    $("#n-merged").textContent = (D.merged || []).length;
    $$("[data-tex]").forEach((el) => tex(el));
    window.addEventListener("hashchange", route);
    document.addEventListener("keydown", (e) => {
      if (e.key === "/" && !/INPUT|TEXTAREA|SELECT/.test(document.activeElement.tagName)) {
        const v = $(".view:not([hidden]) .search input");
        if (v) { e.preventDefault(); v.focus(); v.select(); }
      }
    });
    route();
  }

  function relTime(t) {
    const m = Math.round((now - t) / 6e4);
    if (m < 2) return "just now";
    if (m < 60) return `${m} min ago`;
    const h = Math.round(m / 60);
    if (h < 24) return `${h}h ago`;
    return `${Math.round(h / 24)}d ago`;
  }

  function parseHash() {
    const h = decodeURIComponent(location.hash.slice(1));
    if (/^pr-\d+$/.test(h)) return { view: "queue", pr: +h.slice(3), params: new URLSearchParams() };
    if (/^g-/.test(h)) return { view: "guide", anchor: h, params: new URLSearchParams() };
    const [v, qs] = h.split("?");
    return { view: built.hasOwnProperty(v) ? v : "queue", params: new URLSearchParams(qs || "") };
  }

  let current = null;
  function route() {
    const r = parseHash();
    $$(".view").forEach((s) => (s.hidden = s.dataset.view !== r.view));
    $$(".tabs a").forEach((a) => (a.dataset.view === r.view ? a.setAttribute("aria-current", "page") : a.removeAttribute("aria-current")));
    const fresh = !built[r.view];
    if (fresh) { ({ queue: queueView, merged: mergedView, people: peopleView, coverage: coverageView, guide: guideView })[r.view](r.params); built[r.view] = true; }
    else if (r.view === "queue" && !r.pr) r.params.toString() ? queueApply(r.params) : set({});
    if (r.pr) focusPR(r.pr);
    else if (r.anchor) { const el = document.getElementById(r.anchor); if (el) el.scrollIntoView(); }
    else if (current !== r.view) window.scrollTo(0, 0);
    document.title = `math0 · Repo · ${r.view[0].toUpperCase() + r.view.slice(1)}`;
    current = r.view;
  }

  // ------------------------------------------------------------------ queue
  let Q = null;
  function queueView(params) {
    const prs = (D.prs || []).map((p) => Object.assign({ age: days(p.created), idle: days(p.updated) }, p));
    Q = { prs, lane: "", kind: "all", flag: "", q: "", sort: "next", open: new Set() };

    // lanes: who has to act
    const byLane = Object.fromEntries(LANES.map((l) => [l.k, prs.filter((p) => laneOf(p.next) === l.k)]));
    $("#lanes").innerHTML = LANES.map((l) => {
      const list = byLane[l.k];
      const parts = [...new Set([...STEP_ORDER, ...list.map((p) => p.next)])]
        .map((s) => [s, list.filter((p) => p.next === s).length]).filter(([, n]) => n);
      return `<button class="lane" type="button" data-k="${l.k}" style="--c:${l.c}" aria-pressed="false"${list.length ? "" : " disabled"}>
        <span class="who"><span class="dot"></span>${esc(l.name)}${l.k === "wait" ? "" : "’ move"}</span>
        <div class="big">${list.length}</div>
        <div class="parts">${parts.length ? parts.map(([s, n]) => `<span><b>${n}</b> ${esc(s)}</span>`).join("") : "<span>nothing here</span>"}</div>
      </button>`;
    }).join("");
    const n = LANES.map((l) => byLane[l.k].length);
    tex($("#queue-tex"),
      `\\#\\{\\text{open PRs}\\} \\;=\\; ${prs.length} \\;=\\; ${LANES.map((l, i) => `{\\color{${hex[l.k]}}${n[i]}}`).join(" + ")}`,
      `#{open PRs} = ${prs.length} = ${n.join(" + ")}`);
    $("#lanes").addEventListener("click", (e) => { const b = e.target.closest(".lane"); if (b && !b.disabled) set({ lane: Q.lane === b.dataset.k ? "" : b.dataset.k }); });

    // kinds
    const kinds = KINDS.map(([k, l]) => [k, l, k === "all" ? prs.length : prs.filter((p) => p.kind === k).length]).filter((k) => k[2]);
    $("#kinds").innerHTML = kinds.length > 2 ? kinds.map(([k, l, n]) => `<button type="button" data-k="${k}" aria-pressed="${k === "all"}">${esc(l)}<span class="c">${n}</span></button>`).join("") : "";
    $("#kinds").addEventListener("click", (e) => { const b = e.target.closest("button"); if (b) set({ kind: b.dataset.k }); });

    // flags worth attention, shown only when something is flagged
    $("#flags").innerHTML = FLAGS.map(([k, l, c, f]) => [k, l, c, prs.filter(f).length]).filter((x) => x[3])
      .map(([k, l, c, n]) => `<button type="button" class="flag" data-k="${k}" style="--c:${c}" aria-pressed="false"><i></i><b>${n}</b> ${esc(l)}</button>`).join("");
    $("#flags").addEventListener("click", (e) => { const b = e.target.closest(".flag"); if (b) set({ flag: Q.flag === b.dataset.k ? "" : b.dataset.k }); });

    $("#q").addEventListener("input", (e) => set({ q: e.target.value.trim() }, true));
    $("#q").addEventListener("keydown", (e) => { if (e.key === "Escape") { e.target.value = ""; set({ q: "" }); } });
    $("#sort").addEventListener("change", (e) => set({ sort: e.target.value }));
    $("#expand-all").addEventListener("click", () => {
      const vis = visible();
      const allOpen = vis.length && vis.every((p) => Q.open.has(p.number));
      vis.forEach((p) => (allOpen ? Q.open.delete(p.number) : Q.open.add(p.number)));
      draw();
    });

    // one listener for every row: the head toggles its details, links and the tag links keep working
    $("#prs").addEventListener("click", (e) => {
      const dep = e.target.closest("a.tag.dep");
      if (dep) { e.preventDefault(); focusPR(+dep.dataset.n); return; }
      if (e.target.closest("a") || (window.getSelection && String(window.getSelection()).length)) return;
      const head = e.target.closest(".pr-head");
      if (!head) return;
      const n = +head.parentNode.dataset.n;
      Q.open.has(n) ? Q.open.delete(n) : Q.open.add(n);
      toggleRow(head.parentNode, Q.open.has(n));
    });

    queueApply(params);
  }

  // a linked view starts from the defaults, then takes what the hash names
  function queueApply(params) {
    const upd = { lane: "", kind: "all", flag: "", q: "", sort: "next" };
    Object.keys(upd).forEach((k) => { if (params.has(k)) upd[k] = params.get(k); });
    set(upd, false, true);
  }

  function set(upd, typing, fromHash) {
    Object.assign(Q, upd);
    if (!LANES.some((l) => l.k === Q.lane)) Q.lane = "";
    if (!KINDS.some(([k]) => k === Q.kind)) Q.kind = "all";
    if (!FLAGS.some(([k]) => k === Q.flag)) Q.flag = "";
    if (!["next", "updated", "idle", "age", "size"].includes(Q.sort)) Q.sort = "next";
    $$("#lanes .lane").forEach((b) => b.setAttribute("aria-pressed", b.dataset.k === Q.lane));
    $$("#kinds button").forEach((b) => b.setAttribute("aria-pressed", b.dataset.k === Q.kind));
    $$("#flags .flag").forEach((b) => b.setAttribute("aria-pressed", b.dataset.k === Q.flag));
    if (!typing) $("#q").value = Q.q;
    $("#sort").value = Q.sort;
    if (!fromHash) {
      const p = new URLSearchParams();
      if (Q.q) p.set("q", Q.q);
      if (Q.lane) p.set("lane", Q.lane);
      if (Q.kind !== "all") p.set("kind", Q.kind);
      if (Q.flag) p.set("flag", Q.flag);
      if (Q.sort !== "next") p.set("sort", Q.sort);
      history.replaceState(null, "", "#queue" + (p.toString() ? "?" + p : ""));
    }
    draw();
  }

  function visible() {
    const q = Q.q.toLowerCase();
    const flag = FLAGS.find(([k]) => k === Q.flag);
    return Q.prs.filter((p) => {
      if (Q.lane && laneOf(p.next) !== Q.lane) return false;
      if (Q.kind !== "all" && p.kind !== Q.kind) return false;
      if (flag && !flag[3](p)) return false;
      if (!q) return true;
      const rv = p.review || {};
      return ["#" + p.number, p.title, p.author, p.next, p.status, p.kind, ...(p.adds || []), ...(p.changes || []), ...(p.other || []),
        ...(p.labels || []), ...(rv.blockers || []), ...(rv.problems || []), ...(rv.people || []).map((x) => x.login), rv.held, rv.checked]
        .join(" ").toLowerCase().includes(q);
    });
  }

  const SORT = {
    next: (a, b) => (b.idle ?? 0) - (a.idle ?? 0) || a.number - b.number,
    updated: (a, b) => (a.idle ?? 0) - (b.idle ?? 0) || b.number - a.number,
    idle: (a, b) => (b.idle ?? 0) - (a.idle ?? 0),
    age: (a, b) => (b.age ?? 0) - (a.age ?? 0) || a.number - b.number,
    size: (a, b) => ((b.size || {}).additions || 0) - ((a.size || {}).additions || 0),
  };

  function draw() {
    const list = visible().sort(SORT[Q.sort]);
    const n = list.length, total = Q.prs.length;
    $("#queue-sub").textContent = n === total
      ? "Grouped by what each needs next, coloured by whose move it is. Click a row for its reviews."
      : `Showing ${n} of ${plural(total, "open pull request")}.`;
    const allOpen = n && list.every((p) => Q.open.has(p.number));
    $("#expand-all").textContent = allOpen ? "Collapse all" : "Expand all";
    if (!n) {
      $("#prs").innerHTML = `<div class="empty">No open pull request matches. <button class="btn" type="button" id="clear">Clear filters</button></div>`;
      $("#clear").onclick = () => set({ lane: "", kind: "all", flag: "", q: "" });
      return;
    }
    if (Q.sort === "next") {
      const steps = [...new Set([...STEP_ORDER, ...list.map((p) => p.next)])];
      $("#prs").innerHTML = steps.map((s) => {
        const g = list.filter((p) => p.next === s);
        if (!g.length) return "";
        return `<section class="group" style="--c:${laneColor(laneOf(s))}">
          <header><span class="dot"></span><h2>${esc(s)}</h2><span class="cnt">${g.length}</span><p>${esc((STEPS[s] || {}).d || "")}</p></header>
          <div class="rows brk">${g.map((p) => row(p, false)).join("")}</div></section>`;
      }).join("");
    } else {
      $("#prs").innerHTML = `<div class="rows brk">${list.map((p) => row(p, true)).join("")}</div>`;
    }
  }

  function toggleRow(el, open) {
    el.classList.toggle("open", open);
    $(".pr-body", el).hidden = !open;
    $(".chev", el).setAttribute("aria-expanded", open);
    const vis = visible();
    $("#expand-all").textContent = vis.length && vis.every((p) => Q.open.has(p.number)) ? "Collapse all" : "Expand all";
  }

  function focusPR(n) {
    if (!Q.prs.some((p) => p.number === n)) return;
    if (!visible().some((p) => p.number === n)) set({ lane: "", kind: "all", flag: "", q: "" });
    Q.open.add(n);
    const el = document.getElementById("pr-" + n);
    if (!el) return;
    toggleRow(el, true);
    el.scrollIntoView({ block: "start" });
    el.classList.remove("flash"); void el.offsetWidth; el.classList.add("flash");
  }

  // --- one pull request
  function checksCell(p) {
    if (p.kind !== "math") return `<span class="ck-none" title="${p.kind === "statements" ? "Unproved statements: no boxes" : "Site or tooling: no boxes"}">—</span>`;
    return `<span class="checks">${Object.keys(BOX).filter((k) => p.checks && k in p.checks)
      .map((k) => `<span class="ck${p.checks[k] ? " on" : ""}" title="${BOX[k][1]}: ${p.checks[k] ? "yes" : "not yet"}" aria-label="${BOX[k][1]}: ${p.checks[k] ? "yes" : "not yet"}">${BOX[k][0]}</span>`).join("")}</span>`;
  }
  function ciCell(ci) {
    if (!ci) return `<span class="ci none" title="CI state unknown">unknown</span>`;
    if (!ci.total) return `<span class="ci none" title="No check runs at the head commit">no runs</span>`;
    const t = `${ci.passed} passed${ci.failed ? `, ${ci.failed} failed` : ""}${ci.pending ? `, ${ci.pending} running` : ""}${ci.skipped ? `, ${ci.skipped} skipped` : ""} of ${ci.total}${(ci.failing || []).length ? ` · failing: ${ci.failing.join(", ")}` : ""}`;
    const label = ci.state === "failing" ? `${ci.failed} failing` : ci.state === "pending" ? `${ci.pending} running` : `${ci.passed}/${ci.total}`;
    return `<span class="ci ${esc(ci.state)}" title="${esc(t)}">${esc(label)}</span>`;
  }
  const stale = (r) => !r.at_head && r.verdict !== "dismissed";
  function revsCell(rv) {
    const ppl = rv.people || [];
    if (!ppl.length) return `<span class="revs"><span class="none">none yet</span></span>`;
    const shown = ppl.slice(0, 4);
    return `<span class="revs">${shown.map((r) => avatar(r.login, `${r.verdict}${stale(r) ? " stale" : ""}`,
      `${r.login} · ${(VERDICT[r.verdict] || r.verdict).toLowerCase()} · ${r.date}${r.at_head ? " · at head" : " · on an earlier commit"}`)).join("")}${ppl.length > 4 ? `<span class="more">+${ppl.length - 4}</span>` : ""}</span>`;
  }
  function tagsHTML(p) {
    const rv = p.review || {}, problems = rv.problems || [];
    return [...new Set([...problems, ...(rv.blockers || [])])].map((b) => problems.includes(b)
      ? `<span class="tag bad" title="A current review or comment reports this as an open problem">${esc(b)}</span>`
      : `<span class="tag" title="Open item in a standing change request">${esc(b)}</span>`).join("")
      + (p.depends || []).map((n) => `<a class="tag dep" href="#pr-${n}" data-n="${n}" title="Waits on #${n}">needs #${n}</a>`).join("")
      + (p.labels || []).map((l) => `<span class="tag label" title="Label">${esc(l)}</span>`).join("");
  }

  function row(p, flat) {
    const rv = p.review || {}, sz = p.size || {}, lane = laneOf(p.next), open = Q.open.has(p.number);
    const tags = tagsHTML(p);
    const meta = [
      flat ? `<span class="next-pill">${esc(p.next)}</span>` : "",
      `<span class="au">${esc(p.author)}</span>`,
      `<span title="opened ${esc(p.created)}">opened ${ago(p.age)}</span>`,
      sz.additions != null ? `<span><span class="add">+${fmt(sz.additions)}</span> <span class="del">−${fmt(sz.deletions)}</span></span><span>${plural(sz.changed_files, "file")}</span>` : "",
      p.kind !== "math" ? `<span>${p.kind === "site" ? "site & tooling" : esc(p.kind)}</span>` : "",
    ].join("");
    return `<article class="pr${open ? " open" : ""}" id="pr-${p.number}" data-n="${p.number}" style="--c:${laneColor(lane)}">
      <div class="pr-head">
        ${sigil(p)}
        <div class="pr-main">
          <div class="pr-title"><span class="pr-num">#${p.number}</span><a href="${esc(p.url)}" ${extAttr} title="${esc(p.title)}">${esc(p.title)}</a>${p.draft ? `<span class="draft">Draft</span>` : ""}</div>
          <div class="pr-meta">${meta}</div>
          ${tags ? `<div class="tags">${tags}</div>` : ""}
          ${rv.held ? `<p class="why"><i>◇</i>${esc(rv.held)}</p>` : ""}
        </div>
        <div class="sig">${checksCell(p)}${ciCell(p.ci)}${revsCell(rv)}<span class="upd${p.idle >= 7 ? " old" : ""}" title="last updated ${esc(p.updated)}">${ago(p.idle)}</span></div>
        <button class="chev" type="button" aria-expanded="${open}" aria-controls="d-${p.number}" aria-label="Details for #${p.number}"><svg viewBox="0 0 16 16"><path d="M4 6l4 4 4-4"/></svg></button>
      </div>
      <div class="pr-body" id="d-${p.number}"${open ? "" : " hidden"}>${details(p)}</div>
    </article>`;
  }

  function polishNote(p) {
    const rv = p.review || {}, pol = p.polish || {}, problems = rv.problems || [];
    const why = problems.length ? `a review or comment reports an open problem (${esc(problems.join(", "))})`
      : !(p.checks && p.checks.math) ? "Math checked is not ticked" : p.kind !== "math" ? "only math PRs can show it" : "";
    if (p.status === "final fixes") return ["ok", `<code>held:polish</code> applied ${esc(pol.at)}${pol.by ? " by " + esc(pol.by) : ""}: the public page shows "checked · held for final fixes and polish".`];
    if (pol.fresh && why) return ["warn", `<code>held:polish</code> is set, but the public page shows "in review": ${why}.`];
    if (pol.by_author) return ["warn", `<code>held:polish</code> was applied by the PR's author, so it does not count. Someone else should apply it if only polish is left.`];
    if (pol.label && !pol.fresh) return ["warn", `<code>held:polish</code> was applied ${pol.at ? esc(pol.at) + ", " : ""}before the latest change request (or in the same second), so it no longer counts. Remove it and add it again if only polish is left.`];
    if (pol.suggest) return ["hint", `The change requests read as polish only. If a maintainer agrees, adding the <code>held:polish</code> label shows "checked · held for final fixes and polish" on the public page.`];
    return null;
  }

  function details(p) {
    const rv = p.review || {}, ci = p.ci, problems = rv.problems || [], sz = p.size || {};
    const note = polishNote(p);
    const quotes = rv.checked || rv.held ? `<h3>From the latest review</h3><ul class="quote">
        ${rv.checked ? `<li class="ok"><span>✓</span><div>${esc(rv.checked)}</div></li>` : ""}
        ${rv.held ? `<li class="hold"><span>◇</span><div>${esc(rv.held)}</div></li>` : ""}
        <li class="src"><span></span><div>Quoted from <a href="${esc(rv.url)}" ${extAttr}>${esc(rv.by)}'s ${esc(VERDICT_REVIEW[rv.verdict] || "")} review of ${esc(rv.date)}</a>${rv.at_head ? ", at the current head" : ", written before the latest commits"}${rv.state === "changes" && rv.verdict !== "changes" ? ". Other reviewers' change requests are still open: see below." : "."}</div></li></ul>` : "";
    const ppl = rv.people || [];
    const reviews = `<h3>Reviews</h3>${ppl.length ? `<ul class="rlist">${ppl.map((r) => `<li>${avatar(r.login, `${r.verdict}${stale(r) ? " stale" : ""}`)}
        <div><span class="nm">${esc(r.login)}</span><span class="vd ${esc(r.verdict)}">${esc(VERDICT[r.verdict] || r.verdict)}</span></div>
        <span class="when">${r.at_head ? "at head" : r.verdict === "dismissed" ? "" : "⟳ earlier commit"} · <a href="${esc(r.url)}" ${extAttr}>${esc(r.date)}</a></span></li>`).join("")}</ul>`
      : `<p class="dim">No reviews yet.</p>`}`;
    const boxes = p.kind === "math"
      ? `<div class="boxlist">${Object.keys(BOX).filter((k) => p.checks && k in p.checks).map((k) => `<span class="${p.checks[k] ? "on" : ""}">${BOX[k][1]}</span>`).join("")}</div>`
      : `<p class="dim" style="margin:0">${p.kind === "statements" ? "Unproved statements: no boxes." : "Site or tooling: no boxes."}</p>`;
    const tags = tagsHTML(p);
    const ciTxt = !ci ? "unknown" : !ci.total ? "no runs at the head commit"
      : `${ci.passed} passed${ci.failed ? `, <b style="color:var(--bad)">${ci.failed} failed</b>` : ""}${ci.pending ? `, ${ci.pending} running` : ""}${ci.skipped ? `, ${ci.skipped} skipped` : ""} of ${ci.total}${(ci.failing || []).length ? `<br><span class="dim">failing: ${esc(ci.failing.join(", "))}</span>` : ""}`;
    const facts = [
      ["Next step", `<span style="color:${laneColor(laneOf(p.next))}">${esc(p.next)}</span>`],
      ["Public status", esc(p.status)],
      ["CI at head", ciTxt],
      p.mergeable && p.mergeable !== "unknown" ? ["Merge state", esc(p.mergeable)] : null,
      (p.requested || []).length ? ["Requested", esc(p.requested.join(", "))] : null,
      ["Opened", `${esc(p.created)} <span class="dim">(${ago(p.age)})</span>`],
      ["Updated", `${esc(p.updated)} <span class="dim">(${ago(p.idle)})</span>`],
      sz.additions != null ? ["Size", `+${fmt(sz.additions)} −${fmt(sz.deletions)} in ${plural(sz.changed_files, "file")}`] : null,
    ].filter(Boolean);
    const paths = (p.adds || []).map((a) => ["", "+ " + a]).concat((p.changes || []).map((x) => ["mod", "Δ " + x]), (p.other || []).map((o) => ["", "+ " + o]));
    return `${note ? `<div class="callout ${note[0]}">${note[1]}</div>` : ""}
      <div>${quotes}${reviews}</div>
      <div>
        <h3>Checks</h3>${boxes}
        ${tags ? `<h3>Open items</h3><div class="tags" style="margin:0">${tags}</div>${problems.length ? `<p class="dim" style="font-size:12px;margin:6px 0 0">Red: a current review or comment reports it as an open problem.</p>` : ""}` : ""}
        <h3>Facts</h3><dl class="facts">${facts.map(([k, v]) => `<dt>${k}</dt><dd>${v}</dd>`).join("")}</dl>
        ${paths.length ? `<h3>Folders</h3><ul class="paths">${paths.map(([c, t]) => `<li class="${c}">${esc(t)}</li>`).join("")}</ul>` : ""}
      </div>
      <div class="links"><a href="${esc(p.url)}" ${extAttr}>Conversation ↗</a><a href="${esc(p.url)}/files" ${extAttr}>Files changed ↗</a><a href="${esc(p.url)}/checks" ${extAttr}>Checks ↗</a></div>`;
  }

  // ------------------------------------------------------------------ merged
  function mergedView() {
    const M = (D.merged || []).slice();
    const end = (D.generated || new Date().toISOString()).slice(0, 10);
    const span = [];
    for (let i = 13; i >= 0; i--) span.push(new Date(Date.parse(end + "T00:00:00Z") - i * 864e5).toISOString().slice(0, 10));
    const dayOf = (m) => (m.merged || "").slice(0, 10);
    const label = (d, opts) => new Date(d + "T00:00:00Z").toLocaleDateString("en-GB", Object.assign({ timeZone: "UTC" }, opts));
    let sel = "", who = "", q = "";

    $("#merged-sub").innerHTML = `${plural(M.length, "pull request")} merged into <code>main</code> in the last 14 days. Click a day to see only its merges.`;
    const perDay = (M.length / 14).toFixed(1);
    tex($("#merged-tex"),
      `\\#\\{\\,\\mathrm{PR} \\xrightarrow{\\ \\text{merge}\\ } \\texttt{main}\\,\\}_{\\text{14 days}} \\;=\\; ${M.length} \\;\\approx\\; ${perDay}\\ \\text{a day}`,
      `#{PR → main} over 14 days = ${M.length} ≈ ${perDay} a day`);

    // per-day column chart: one series, so no legend; the peak is labelled, every column has a tooltip
    const counts = span.map((d) => M.filter((m) => dayOf(m) === d).length);
    const max = Math.max(1, ...counts), peak = counts.indexOf(Math.max(...counts));
    $("#cols").innerHTML = span.map((d, i) => `<button type="button" class="col" data-d="${d}" aria-label="${label(d, { weekday: "long", day: "numeric", month: "long" })}: ${plural(counts[i], "merge")}">
        <span class="v">${i === peak && counts[i] ? counts[i] : ""}</span>
        <span class="bar${counts[i] ? "" : " zero"}" style="height:${(counts[i] / max) * 118}px"></span></button>`).join("");
    $("#cols").insertAdjacentHTML("afterend", `<div class="xlab" aria-hidden="true">${span.map((d, i) => `<span><span class="wk">${label(d, { weekday: "narrow" })}</span>${label(d, { day: "numeric" })}${i === 0 || d.slice(8) === "01" ? " " + label(d, { month: "short" }) : ""}</span>`).join("")}</div>`);
    const tip = $("#tip"), card = $(".chart-card");
    $("#cols").addEventListener("mouseover", (e) => {
      const c = e.target.closest(".col"); if (!c) return;
      const i = span.indexOf(c.dataset.d), r = c.getBoundingClientRect(), cr = card.getBoundingClientRect();
      tip.innerHTML = `<b>${plural(counts[i], "merge")}</b> · ${label(c.dataset.d, { weekday: "short", day: "numeric", month: "short" })}`;
      tip.hidden = false;
      const barTop = $(".bar", c).getBoundingClientRect().top;
      tip.style.left = Math.min(Math.max(r.left - cr.left + r.width / 2, 70), cr.width - 70) + "px";
      tip.style.top = barTop - cr.top - 8 + "px";
    });
    $("#cols").addEventListener("mouseleave", () => (tip.hidden = true));
    $("#cols").addEventListener("click", (e) => { const c = e.target.closest(".col"); if (!c) return; sel = sel === c.dataset.d ? "" : c.dataset.d; draw(); });

    const authors = Object.entries(M.reduce((a, m) => ((a[m.author] = (a[m.author] || 0) + 1), a), {})).sort((a, b) => b[1] - a[1]);
    $("#m-authors").innerHTML = authors.length > 1 ? [["", M.length, "Everyone"]].concat(authors.map(([a, n]) => [a, n, a]))
      .map(([a, n, l]) => `<button type="button" data-a="${esc(a)}" aria-pressed="${!a}">${esc(l)}<span class="c">${n}</span></button>`).join("") : "";
    $("#m-authors").addEventListener("click", (e) => { const b = e.target.closest("button"); if (b) { who = b.dataset.a; draw(); } });
    $("#mq").addEventListener("input", (e) => { q = e.target.value.trim().toLowerCase(); draw(); });
    $("#mq").addEventListener("keydown", (e) => { if (e.key === "Escape") { e.target.value = ""; q = ""; draw(); } });

    function draw() {
      $$("#cols .col").forEach((c) => c.classList.toggle("sel", c.dataset.d === sel));
      $("#cols").classList.toggle("has-sel", !!sel);
      $("#chart-hint").textContent = sel ? `Showing ${label(sel, { weekday: "long", day: "numeric", month: "long" })} · click again to show all` : "Click a day to show only it";
      $$("#m-authors button").forEach((b) => b.setAttribute("aria-pressed", b.dataset.a === who));
      const list = M.filter((m) => (!sel || dayOf(m) === sel) && (!who || m.author === who) && (!q || `#${m.number} ${m.title} ${m.author}`.toLowerCase().includes(q)));
      if (!M.length) { $("#merged-list").innerHTML = `<div class="empty">Nothing merged in the last 14 days (or the build could not read closed pull requests).</div>`; return; }
      if (!list.length) { $("#merged-list").innerHTML = `<div class="empty">Nothing matches.</div>`; return; }
      const ds = [...new Set(list.map(dayOf))].sort().reverse();
      $("#merged-list").innerHTML = ds.map((d) => {
        const g = list.filter((m) => dayOf(m) === d);
        return `<section class="day"><header><h2>${label(d, { weekday: "long", day: "numeric", month: "long" })}</h2><span>${plural(g.length, "merged", "merged")}</span></header>
          <ul class="mrows brk">${g.map((m) => `<li><span class="num">#${m.number}</span><a href="${esc(m.url)}" ${extAttr}>${esc(m.title)}</a><span class="mm"><span class="au">${esc(m.author)}</span><span class="t">${esc((m.merged || "").slice(11))} UTC</span></span></li>`).join("")}</ul></section>`;
      }).join("");
    }
    draw();
  }

  // ------------------------------------------------------------------ people
  function peopleView() {
    const P = D.people || [];
    if (!P.length) { $("#people-table").innerHTML = `<tbody><tr><td class="dim">No one yet.</td></tr></tbody>`; return; }
    const maxM = Math.max(1, ...P.map((x) => x.merged_14d));
    const num = (n, cls = "") => `<td class="r${n ? "" : " zero"} ${cls}">${n || 0}</td>`;
    $("#people-table").innerHTML = `<thead><tr><th>Person</th><th class="r">Open PRs</th><th class="r">Merged · 14 days</th><th class="r">Reviewing</th><th class="r">Approved</th><th class="r">Changes requested</th><th class="r" title="Reviews written before the author's latest commits">Out of date</th></tr></thead><tbody>` +
      P.map((x) => `<tr>
        <td><span class="person">${avatar(x.login)}<a href="#queue?q=${encodeURIComponent(x.login)}" title="Show ${esc(x.login)}'s pull requests and reviews in the queue">${esc(x.login)}</a><a class="ext" href="https://github.com/${encodeURIComponent(x.login)}" ${extAttr} aria-label="${esc(x.login)} on GitHub">↗</a></span></td>
        ${num(x.open_prs)}
        <td class="r${x.merged_14d ? "" : " zero"}"><span class="cell-bar"><i style="width:${Math.round((x.merged_14d / maxM) * 80)}px"></i>${x.merged_14d}</span></td>
        ${num(x.reviewing)}${num(x.approved)}${num(x.changes)}${num(x.stale)}</tr>`).join("") + `</tbody>`;
  }

  // ------------------------------------------------------------------ coverage
  function coverageView() {
    const C = D.coverage || [];
    const total = C.length;
    const has = { ci: (c) => c.ci.length > 0, sums: (c) => !!c.sums, readme: (c) => !!c.readme };
    const meter = (l, n, hint) => `<div class="meter"><div class="l">${l}<span>${hint}</span></div>
      <div class="big">${n}<small>of ${total} · ${total ? Math.round((100 * n) / total) : 0}%</small></div>
      <div class="track" role="img" aria-label="${n} of ${total}"><div class="fill" style="width:${total ? (100 * n) / total : 0}%"></div></div></div>`;
    $("#meters").innerHTML = meter("Run by a CI job", C.filter(has.ci).length, "a workflow names the path")
      + meter("Pinned by checksums", C.filter(has.sums).length, "SHA256SUMS present")
      + meter("Has a README", C.filter(has.readme).length, "README.md at the top");
    const gap = (c) => !has.ci(c) || !has.sums(c) || !has.readme(c);
    const gaps = C.filter(gap).length;
    tex($("#coverage-tex"),
      `\\#\\{\\text{folders}\\} \\;=\\; ${total} \\;=\\; {\\color{#9be564}${total - gaps}}\\ \\text{complete} \\;+\\; {\\color{#ff6b8b}${gaps}}\\ \\text{with a gap}`,
      `#{folders} = ${total} = ${total - gaps} complete + ${gaps} with a gap`);
    const F = [["gaps", "Any gap", gap], ["noci", "No CI job", (c) => !has.ci(c)], ["nosums", "No checksums", (c) => !has.sums(c)], ["noreadme", "No README", (c) => !has.readme(c)], ["all", "All", () => true]];
    const tops = [...new Set(C.map((c) => c.path.split("/")[0]))];
    let cur = "gaps", top = "", q = "";
    const draw = () => {
      const f = F.find((x) => x[0] === cur)[2];
      const base = C.filter((c) => (!top || c.path.startsWith(top + "/")) && (!q || c.path.toLowerCase().includes(q)));
      $("#cov-filters").innerHTML = F.map(([k, l, fn]) => `<button type="button" data-k="${k}" aria-pressed="${k === cur}">${l}<span class="c">${base.filter(fn).length}</span></button>`).join("");
      $("#cov-tops").innerHTML = tops.length > 1 ? [["", "Everywhere", C.length]].concat(tops.map((t) => [t, t + "/", C.filter((c) => c.path.startsWith(t + "/")).length]))
        .map(([k, l, n]) => `<button type="button" data-t="${esc(k)}" aria-pressed="${k === top}">${esc(l)}<span class="c">${n}</span></button>`).join("") : "";
      const rows = base.filter(f);
      const yn = (v, what) => (v ? `<span class="yn y" title="${what}: yes">✓</span>` : `<span class="yn n" title="${what}: missing">✗</span>`);
      $("#coverage-table").innerHTML = `<thead><tr><th>Folder</th><th class="c">CI</th><th class="c">Checksums</th><th class="c">README</th><th class="c">Lean</th><th class="r">Files</th><th>Workflows</th></tr></thead><tbody>` +
        (rows.length ? rows.map((c) => {
          const i = c.path.indexOf("/");
          return `<tr><td class="path"><a href="${esc(c.url)}" ${extAttr}><span class="pfx">${esc(c.path.slice(0, i + 1))}</span>${esc(c.path.slice(i + 1))}</a></td>
          <td class="c">${yn(has.ci(c), "CI job")}</td><td class="c">${yn(c.sums, "Checksums")}</td><td class="c">${yn(c.readme, "README")}</td>
          <td class="c">${c.lean ? `<span class="yn y" title="Has Lean files">✓</span>` : `<span class="yn na">–</span>`}</td><td class="r">${c.files}</td>
          <td class="jobs">${esc(c.ci.join(", "))}</td></tr>`;
        }).join("") : `<tr><td colspan="7" class="dim" style="text-align:center;padding:28px">No folder matches.</td></tr>`) + `</tbody>`;
    };
    $("#cov-filters").addEventListener("click", (e) => { const b = e.target.closest("button"); if (b) { cur = b.dataset.k; draw(); } });
    $("#cov-tops").addEventListener("click", (e) => { const b = e.target.closest("button"); if (b) { top = b.dataset.t; draw(); } });
    $("#cq").addEventListener("input", (e) => { q = e.target.value.trim().toLowerCase(); draw(); });
    $("#cq").addEventListener("keydown", (e) => { if (e.key === "Escape") { e.target.value = ""; q = ""; draw(); } });
    draw();
  }

  // ------------------------------------------------------------------ guide: a key built from the same pieces the queue uses
  function guideView() {
    const lanes = LANES.map((l) => `<li style="--c:${l.c}"><span class="lane-dot"></span><span><b>${l.name}</b>
      <span class="steps">${STEP_ORDER.filter((s) => STEPS[s].lane === l.k).join(" · ")}</span></span></li>`).join("");
    const ck = (on, letter) => `<span class="checks"><span class="ck${on ? " on" : ""}">${letter}</span></span>`;
    $("#key").innerHTML = `<div class="key">
      <div><h3>Whose move</h3><ul class="lanes-key">${lanes}</ul></div>
      <div><h3>Checks</h3><ul>
        <li>${ck(true, "M")}<span>Math checked</span></li>
        <li>${ck(true, "R")}<span>Computations reproduce</span></li>
        <li>${ck(true, "L")}<span>Lean proof checked (PRs with Lean files)</span></li>
        <li>${ck(false, "M")}<span>Not ticked yet</span></li>
        <li><span class="ck-none">—</span><span>Statements, site or tooling: no boxes</span></li></ul></div>
      <div><h3>CI at the head commit</h3><ul>
        <li><span class="ci passing">50/51</span><span>Passed, of all runs (skipped included)</span></li>
        <li><span class="ci failing">2 failing</span><span>At least one run failed</span></li>
        <li><span class="ci pending">3 running</span><span>Still running</span></li>
        <li><span class="ci none">no runs</span><span>Nothing ran at the head</span></li></ul></div>
      <div><h3>Reviewers</h3><ul>
        <li>${avatar("", "approved")}<span>Approved</span></li>
        <li>${avatar("", "changes")}<span>Changes requested</span></li>
        <li>${avatar("", "commented")}<span>Commented only</span></li>
        <li>${avatar("", "changes stale")}<span>Faded: verdict given on an earlier commit</span></li></ul></div>
      <div><h3>Tags</h3><ul>
        <li><span class="tag bad">proof gap</span><span>A current review reports an open problem</span></li>
        <li><span class="tag">CI</span><span>Open item in a standing change request</span></li>
        <li><span class="tag dep">needs #97</span><span>Waits on another PR (click to jump)</span></li>
        <li><span class="tag label">label</span><span>A GitHub label on the PR</span></li></ul></div>
      <div><h3>Quotes</h3><ul>
        <li><b style="color:var(--ok)">✓</b><span>A sentence confirming something was checked</span></li>
        <li><b style="color:var(--chg)">◇</b><span>A sentence saying what still holds the PR</span></li>
        <li><span class="upd old">9d ago</span><span>Idle a week or more</span></li></ul></div>
    </div>`;
  }
})();
