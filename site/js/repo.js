// The Repo page (site/repo/): a working view for contributors and maintainers, rendered from
// site/repo.json, which scripts/build_site.py writes next to the public data.json.
(function () {
  "use strict";
  const $ = (s, el = document) => el.querySelector(s);
  const esc = (s) => String(s == null ? "" : s).replace(/[&<>"']/g, (c) => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;" }[c]));
  const fmt = (n) => (n == null ? "–" : Number(n).toLocaleString("en-US"));
  const today = new Date();
  const days = (d) => (d ? Math.max(0, Math.floor((today - new Date(d + "T00:00:00Z")) / 864e5)) : null);

  // next steps, in the order a maintainer would work through them
  const NEXT = [
    ["ready to merge", "#9be564"],
    ["maintainer call", "#ff6b8b"],
    ["needs review", "#67e8f9"],
    ["needs re-review", "#67e8f9"],
    ["fix CI", "#ff6b8b"],
    ["waiting on CI", "#ffd166"],
    ["needs verdict", "#ffd166"],
    ["author fixes", "#ffd166"],
    ["waiting on another PR", "#c4a1ff"],
    ["author: draft", "#9a94a8"],
  ];
  const NEXT_COLOR = Object.fromEntries(NEXT);
  const NEXT_RANK = Object.fromEntries(NEXT.map(([k], i) => [k, i]));
  const BOX = { math: "Math checked", repro: "Computations reproduce", lean: "Lean proof checked" };
  const VERDICT = { approved: "approving", changes: "change-request", commented: "comment" };

  fetch("../repo.json", { cache: "no-cache" })
    .then((r) => { if (!r.ok) throw new Error(r.status); return r.json(); })
    .then(render)
    .catch(() => {
      $("#prs").innerHTML = `<div class="empty">No repo.json here. Run <code>python scripts/build_site.py</code> to write it, then serve <code>site/</code>.</div>`;
    });

  function render(D) {
    const sha = (D.commit || "").slice(0, 7);
    $("#built").innerHTML = `Built ${esc(D.generated)}${sha ? ` from <a href="${esc(D.repo)}/commit/${esc(D.commit)}">${esc(sha)}</a>` : ""}.`;
    $("#foot").innerHTML = `math0 · repo view · built ${esc(D.generated)} · <a href="../">public site</a> · <a href="${esc(D.repo)}">GitHub</a>`;
    $("#gh").href = D.repo;
    queue(D);
    merged(D);
    people(D);
    coverage(D);
  }

  // ------------------------------------------------------------------ queue
  function queue(D) {
    const prs = D.prs.map((p) => Object.assign({ age: days(p.created), idle: days(p.updated) }, p));
    $("#queue-count").textContent = `· ${prs.length} open`;
    const fixes = prs.filter((p) => p.status === "final fixes").length;
    const ciFail = prs.filter((p) => p.ci && p.ci.state === "failing").length;
    const stale = prs.filter((p) => p.idle != null && p.idle >= 7).length;
    const suggest = prs.filter((p) => p.polish && p.polish.suggest).length;
    const tiles = NEXT.filter(([k]) => D.queue[k]).map(([k, c]) => [k, D.queue[k], c, `next: ${k}`])
      .concat([["@fixes", fixes, "#ffd166", "checked, held for final fixes"], ["@suggest", suggest, "#c4a1ff", "polish only? a maintainer can confirm"], ["@cifail", ciFail, "#ff6b8b", "CI failing at head"], ["@stale", stale, "#9a94a8", "idle 7+ days"]]);
    let cur = "all", q = "", sort = "next";
    $("#tiles").innerHTML = tiles.map(([k, n, c, l]) => `<button class="tile" data-k="${esc(k)}" style="--c:${c}"><div class="n">${n}</div><div class="l">${esc(l)}</div></button>`).join("");

    const kinds = [["all", "all", prs.length], ["math", "math", 0], ["statements", "statements", 0], ["site", "site / tooling", 0]];
    kinds.forEach((k) => { if (k[0] !== "all") k[2] = prs.filter((p) => p.kind === k[0]).length; });
    $("#filters").innerHTML = kinds.filter((k) => k[2]).map(([k, l, n]) => `<button class="chip${k === "all" ? " on" : ""}" data-k="${k}">${esc(l)}<span class="cnt">${n}</span></button>`).join("");

    const setCur = (k) => {
      cur = cur === k ? "all" : k;
      document.querySelectorAll("#tiles .tile, #filters .chip").forEach((b) => b.classList.toggle("on", b.dataset.k === cur));
      draw();
    };
    $("#tiles").addEventListener("click", (e) => { const b = e.target.closest(".tile"); if (b) setCur(b.dataset.k); });
    $("#filters").addEventListener("click", (e) => { const b = e.target.closest(".chip"); if (b) setCur(b.dataset.k); });
    $("#q").addEventListener("input", (e) => { q = e.target.value.trim().toLowerCase(); draw(); });
    $("#sort").addEventListener("change", (e) => { sort = e.target.value; draw(); });

    const match = (p) => {
      if (cur === "@fixes" && p.status !== "final fixes") return false;
      if (cur === "@suggest" && !(p.polish && p.polish.suggest)) return false;
      if (cur === "@cifail" && !(p.ci && p.ci.state === "failing")) return false;
      if (cur === "@stale" && !(p.idle >= 7)) return false;
      if (["math", "statements", "site"].includes(cur) && p.kind !== cur) return false;
      if (NEXT_COLOR[cur] && p.next !== cur) return false;
      if (!q) return true;
      const rv = p.review || {};
      const hay = [p.number, p.title, p.author, p.next, p.status, ...(p.adds || []), ...(p.changes || []), ...(p.other || []),
        ...(p.labels || []), ...(rv.blockers || []), ...((rv.people || []).map((x) => x.login)), rv.held, rv.checked].join(" ").toLowerCase();
      return hay.includes(q);
    };
    const SORT = {
      next: (a, b) => (NEXT_RANK[a.next] ?? 99) - (NEXT_RANK[b.next] ?? 99) || (b.idle ?? 0) - (a.idle ?? 0),
      updated: (a, b) => (a.idle ?? 0) - (b.idle ?? 0) || b.number - a.number,
      idle: (a, b) => (b.idle ?? 0) - (a.idle ?? 0),
      age: (a, b) => (b.age ?? 0) - (a.age ?? 0),
      size: (a, b) => ((b.size || {}).additions || 0) - ((a.size || {}).additions || 0),
    };
    function draw() {
      const list = prs.filter(match).sort(SORT[sort]);
      $("#prs").innerHTML = list.length ? list.map(card).join("") : `<div class="empty">No open PR matches.</div>`;
    }
    draw();
  }

  function card(p) {
    const rv = p.review || {}, ci = p.ci || null, c = NEXT_COLOR[p.next] || "#9a94a8";
    const sz = p.size || {};
    const boxes = p.kind === "math"
      ? Object.keys(BOX).filter((k) => p.checks && k in p.checks).map((k) => `<span class="box${p.checks[k] ? " on" : ""}"><i>${p.checks[k] ? "☑" : "☐"}</i>${BOX[k]}</span>`).join("")
      : `<span class="box">${p.kind === "statements" ? "unproved statements · no boxes" : "site or tooling · no boxes"}</span>`;
    const ciTxt = !ci ? `<span class="ci none">CI: unknown</span>` : !ci.total ? `<span class="ci none">CI: no runs at head</span>`
      : `<span class="ci ${ci.state}" title="${esc((ci.failing || []).join(", "))}">CI ${ci.passed}✓ ${ci.failed ? ci.failed + "✗ " : ""}${ci.pending ? ci.pending + "… " : ""}of ${ci.total}${ci.failing && ci.failing.length ? " · failing: " + esc(ci.failing.slice(0, 3).join(", ")) : ""}</span>`;
    const who = (rv.people || []).map((r) => `<a class="who ${r.verdict}${!r.at_head && r.verdict !== "dismissed" ? " stale" : ""}" href="${esc(r.url)}" target="_blank" rel="noopener" title="${esc(r.verdict)} · ${esc(r.date)}${r.at_head ? " · at head" : " · earlier commit"}">${esc(r.login)}</a>`).join("");
    const problems = rv.problems || [];
    // blocker kinds from the change requests, plus problems reported in any standing review (red)
    const tags = [...new Set([...(rv.blockers || []), ...problems])].map((b) => problems.includes(b)
      ? `<span class="tag bad" title="a standing review reports this as an open problem">${esc(b)}</span>`
      : `<span class="tag">${esc(b)}</span>`).join("")
      + (p.depends || []).map((n) => `<a class="tag dep" href="#pr-${n}">needs #${n}</a>`).join("")
      + (p.labels || []).map((l) => `<span class="tag label">${esc(l)}</span>`).join("");
    const quotes = (rv.checked || rv.held) ? `<ul class="quote">
        ${rv.checked ? `<li class="ok"><span>✓</span><div>${esc(rv.checked)}</div></li>` : ""}
        ${rv.held ? `<li class="hold"><span>◇</span><div>${esc(rv.held)}</div></li>` : ""}
        <li class="src"><span> </span><div>both quoted from <a href="${esc(rv.url)}" target="_blank" rel="noopener">${esc(rv.by)}'s ${esc(VERDICT[rv.verdict] || "")} review of ${esc(rv.date)}</a>${rv.at_head ? ", at the current head" : ", written before the latest commits"}${rv.state === "changes" && rv.verdict !== "changes" ? ". Other reviewers' change requests are open: see the names above" : ""}</div></li></ul>` : "";
    const pol = p.polish || {};
    const why = problems.length ? `a review or comment reports an open problem (${esc(problems.join(", "))})`
      : !(p.checks && p.checks.math) ? "Math checked is not ticked" : p.kind !== "math" ? "only math PRs can show it" : "";
    const polish = p.status === "final fixes"
      ? `<div class="polish ok"><code>held:polish</code> applied ${esc(pol.at)}${pol.by ? " by " + esc(pol.by) : ""}: the public page shows "checked · held for final fixes and polish".</div>`
      : pol.fresh && why ? `<div class="polish warn"><code>held:polish</code> is set, but the public page shows "in review": ${why}.</div>`
      : pol.by_author ? `<div class="polish warn"><code>held:polish</code> was applied by the PR's author, so it does not count. Someone else should apply it if only polish is left.</div>`
      : pol.label && !pol.fresh ? `<div class="polish warn"><code>held:polish</code> was applied ${pol.at ? esc(pol.at) + ", " : ""}before the latest change request (or in the same second), so it no longer counts. Remove it and add it again if only polish is left.</div>`
      : pol.suggest ? `<div class="polish hint">The change requests read as polish only. If a maintainer agrees, adding the <code>held:polish</code> label shows "checked · held for final fixes and polish" on the public page.</div>`
      : "";
    const paths = (p.adds || []).map((a) => "+ " + a).concat((p.changes || []).map((x) => "Δ " + x), (p.other || []).map((o) => "+ " + o));
    return `<article class="pr" id="pr-${p.number}" style="--c:${c}">
      <div class="row1"><span class="num">#${p.number}</span><a class="title" href="${esc(p.url)}" target="_blank" rel="noopener">${esc(p.title)}</a><span class="next">${esc(p.next)}</span></div>
      <div class="meta"><span>by <b>${esc(p.author)}</b></span><span>opened ${esc(p.created)} (${p.age}d)</span><span>updated ${p.idle === 0 ? "today" : p.idle + "d ago"}</span>
        ${sz.additions != null ? `<span><span class="add">+${fmt(sz.additions)}</span> <span class="del">−${fmt(sz.deletions)}</span> · ${fmt(sz.changed_files)} files</span>` : ""}
        ${p.mergeable && p.mergeable !== "unknown" ? `<span>merge state: <b>${esc(p.mergeable)}</b></span>` : ""}
        ${(p.requested || []).length ? `<span>requested: ${esc(p.requested.join(", "))}</span>` : ""}</div>
      <div class="row2">${boxes}${ciTxt}${who ? `<span class="rvw">${who}</span>` : `<span class="box">no reviews yet</span>`}${tags}</div>
      ${quotes}
      ${polish}
      ${paths.length ? `<div class="paths">${paths.map(esc).join(" · ")}</div>` : ""}
    </article>`;
  }

  // ------------------------------------------------------------------ merged
  function merged(D) {
    const m = D.merged || [];
    $("#merged-count").textContent = `· ${m.length}`;
    $("#merged-list").innerHTML = m.length ? m.map((x) => `<li><span class="num">#${x.number}</span><a href="${esc(x.url)}" target="_blank" rel="noopener">${esc(x.title)}</a><span class="when">${esc(x.author)} · ${esc(x.merged)}</span></li>`).join("")
      : `<li class="dim">Nothing merged in the last 14 days (or the build could not read closed PRs).</li>`;
  }

  // ------------------------------------------------------------------ people
  function people(D) {
    const P = D.people || [];
    $("#people-table").innerHTML = `<tr><th>who</th><th>open PRs</th><th>merged (14d)</th><th>reviewing</th><th>approved</th><th>changes req.</th><th>out of date</th></tr>` +
      P.map((x) => `<tr><td><a href="https://github.com/${esc(x.login)}" target="_blank" rel="noopener">${esc(x.login)}</a></td><td class="n">${x.open_prs}</td><td class="n">${x.merged_14d}</td><td class="n">${x.reviewing}</td><td class="n">${x.approved}</td><td class="n">${x.changes}</td><td class="n">${x.stale || ""}</td></tr>`).join("");
  }

  // ------------------------------------------------------------------ coverage
  function coverage(D) {
    const C = D.coverage || [];
    const noCI = C.filter((c) => !c.ci.length), noSums = C.filter((c) => !c.sums);
    $("#coverage-count").textContent = `· ${C.length} folders, ${noCI.length} without a CI job, ${noSums.length} without checksums`;
    const F = [["gaps", "any gap", C.filter((c) => !c.ci.length || !c.sums || !c.readme).length], ["noci", "no CI job", noCI.length], ["nosums", "no checksums", noSums.length], ["all", "all", C.length]];
    let cur = "gaps";
    $("#cov-filters").innerHTML = F.map(([k, l, n]) => `<button class="chip${k === cur ? " on" : ""}" data-k="${k}">${esc(l)}<span class="cnt">${n}</span></button>`).join("");
    $("#cov-filters").addEventListener("click", (e) => {
      const b = e.target.closest(".chip"); if (!b) return;
      cur = b.dataset.k;
      $("#cov-filters").querySelectorAll(".chip").forEach((x) => x.classList.toggle("on", x === b));
      draw();
    });
    const yn = (v) => (v ? `<span class="yes">✓</span>` : `<span class="no">✗</span>`);
    function draw() {
      const rows = C.filter((c) => cur === "all" || (cur === "noci" && !c.ci.length) || (cur === "nosums" && !c.sums) || (cur === "gaps" && (!c.ci.length || !c.sums || !c.readme)));
      $("#coverage-table").innerHTML = `<tr><th>folder</th><th>CI</th><th>checksums</th><th>README</th><th>Lean</th><th>files</th><th>workflows</th></tr>` +
        rows.map((c) => `<tr><td><a href="${esc(c.url)}" target="_blank" rel="noopener">${esc(c.path)}</a></td><td>${yn(c.ci.length)}</td><td>${yn(c.sums)}</td><td>${yn(c.readme)}</td><td>${c.lean ? "✓" : `<span class="na">–</span>`}</td><td class="n">${c.files}</td><td class="jobs">${esc(c.ci.join(", "))}</td></tr>`).join("");
    }
    draw();
  }
})();
