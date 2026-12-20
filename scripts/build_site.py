#!/usr/bin/env python3
"""Build site/data.json for the GitHub Pages showcase.

Reads catalog.json, packages/, certs/, studies/, projects/, dec12_engines/ and
statements_only/, plus the folders that open pull requests add (tagged "in review") and each
open PR's code-review status, and the hand-written site/records.json (the Hall of Records, with
the state of each PR it names looked up again), plus reviewed catalogue cards in headliners/,
and writes site/data.json (the public page) and site/repo.json
(the Repo page for maintainers), which the static pages in site/ render from.

Usage (from the repository root):

    python scripts/build_site.py            # writes site/data.json and site/repo.json (reads open PRs via the GitHub API)
    python scripts/build_site.py --no-prs   # offline: only the checked-out tree
    python -m http.server -d site 8000      # preview at http://localhost:8000
"""
from __future__ import annotations

import argparse
import datetime as dt
import hashlib
import json
import os
import random
import re
import subprocess
import sys
import tempfile
import urllib.parse
import urllib.request
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / "site" / "data.json"
REPO_OUT = ROOT / "site" / "repo.json"   # for site/repo/: the maintainers' view
REPO_URL = "https://github.com/Foundation-0/math0"
BRANCH = "main"

CLASS_KEYS = {
    "new-result": "new",
    "known-result-first-formalization": "first",
    "known-result-already-formalized": "independent",
    "misformalization": "misformal",
}

# --------------------------------------------------------------------------- text

TEX_MAP = {
    r"\mathbb{Q}": "ℚ", r"\mathbb{Z}": "ℤ", r"\mathbb{R}": "ℝ", r"\mathbb{C}": "ℂ",
    r"\mathbb{N}": "ℕ", r"\mathbb Q": "ℚ", r"\mathbb Z": "ℤ", r"\mathbb R": "ℝ",
    r"\mathcal{L}": "ℒ", r"\otimes": "⊗", r"\times": "×", r"\leftrightarrow": "↔",
    r"\rightarrow": "→", r"\to": "→", r"\le": "≤", r"\ge": "≥", r"\neq": "≠",
    r"\pi": "π", r"\chi": "χ", r"\eta": "η", r"\alpha": "α", r"\beta": "β",
    r"\lambda": "λ", r"\sigma": "σ", r"\varepsilon": "ε", r"\infty": "∞",
    r"\cdot": "·", r"\sum": "Σ", r"\partial": "∂",
}
SUBS = str.maketrans("0123456789+-=()", "₀₁₂₃₄₅₆₇₈₉₊₋₌₍₎")
SUPS = str.maketrans("0123456789+-=()", "⁰¹²³⁴⁵⁶⁷⁸⁹⁺⁻⁼⁽⁾")


def clean(text: str) -> str:
    """Markdown/TeX fragment -> readable plain text with Unicode math."""
    s = re.sub(r"<!--.*?-->", "", text, flags=re.S)
    s = re.sub(r"!\[[^\]]*\]\([^)]*\)", "", s)
    s = re.sub(r"\[([^\]]+)\]\([^)]*\)", r"\1", s)
    s = s.replace("`", "").replace("**", "").replace("__", "")
    for k in sorted(TEX_MAP, key=len, reverse=True):
        s = s.replace(k, TEX_MAP[k])
    s = re.sub(r"_\{?([0-9+\-=()]+)\}?", lambda m: m.group(1).translate(SUBS), s)
    s = re.sub(r"\^\{?([0-9+\-=()]+)\}?", lambda m: m.group(1).translate(SUPS), s)
    s = re.sub(r"\\(?:mathrm|operatorname|text|mathbf|mathit|mathsf)\{([^}]*)\}", r"\1", s)
    s = re.sub(r"\\[a-zA-Z]+", "", s)
    s = s.replace("$", "").replace("{", "").replace("}", "").replace("\\", "")
    s = re.sub(r"\s+", " ", s)
    return s.strip()


def truncate(s: str, n: int) -> str:
    if len(s) <= n:
        return s
    cut = s[: n - 1]
    if " " in cut:
        cut = cut[: cut.rfind(" ")]
    return cut.rstrip(",;:—- ") + "…"


def read(p: Path) -> str:
    try:
        return p.read_text(encoding="utf-8", errors="replace")
    except OSError:
        return ""


def md_title_and_lede(d: Path) -> tuple[str | None, str | None]:
    """First H1 (or any heading) and first prose paragraph from a folder's markdown."""
    candidates = [d / "README.md"] + sorted(p for p in d.glob("*.md") if p.name != "README.md")
    for p in candidates:
        txt = read(p)
        if not txt:
            continue
        lines = txt.splitlines()
        title, lede, idx = None, None, None
        for i, ln in enumerate(lines):
            m = re.match(r"^#{1,2}\s+(.*)", ln)
            if m and m.group(1).strip():
                title, idx = m.group(1).strip(), i
                break
        if title is None:
            continue
        para: list[str] = []
        for ln in lines[idx + 1 :]:
            st = ln.strip()
            if not st:
                if para:
                    break
                continue
            if st.startswith(("#", "|", "```", "<", "- ", "* ", "!", ">")) and not para:
                if st.startswith("#"):
                    break
                continue
            para.append(st)
        lede = " ".join(para) if para else None
        return title, lede
    return None, None


def pretty_slug(slug: str) -> str:
    return re.sub(r"[-_]+", " ", slug).strip()


# --------------------------------------------------------------------------- lean

THM_RE = re.compile(r"^(?:theorem|lemma)\s+(\S+)\s*(.*?):=\s*(?:by.*|rfl|.*)?$")
SPECIAL = set("∀∃≤≥≠∣∑∏√⊢↔→∘⊗∈∉⊆∩∪ℕℤℚℝℂπ^·¬∧∨λ")


def lean_files(base: Path):
    for p in base.rglob("*.lean"):
        if ".lake" in p.parts or "statements_only" in p.parts or ".git" in p.parts:
            continue
        yield p


def one_line_theorems(text: str):
    for ln in text.splitlines():
        if not ln.startswith(("theorem ", "lemma ")):
            continue
        if ":=" not in ln:
            continue
        stmt = ln.split(":=")[0].strip()
        if 38 <= len(stmt) <= 118 and stmt.count("(") == stmt.count(")"):
            yield stmt


def score_thm(s: str) -> float:
    return sum(c in SPECIAL for c in s) * 2 + min(len(s), 100) / 25


def lean_stats(base: Path):
    files = list(lean_files(base))
    lines = thms = 0
    samples: list[str] = []
    for p in files:
        t = read(p)
        lines += t.count("\n")
        thms += len(re.findall(r"^\s*(?:private\s+|protected\s+)?(?:theorem|lemma)\s", t, re.M))
        samples.extend(one_line_theorems(t))
    return files, lines, thms, samples


# --------------------------------------------------------------------------- sections


def build_results():
    cat = json.loads(read(ROOT / "catalog.json"))
    out = []
    for r in cat["results"]:
        slug = r["slug"]
        rd = ROOT / "results" / slug
        out.append(
            {
                "slug": slug,
                "title": r["title"],
                "cls": CLASS_KEYS.get(r.get("classification", ""), "other"),
                "area": r.get("area", ""),
                "source": r.get("source", ""),
                "source_url": r.get("source_url", ""),
                "date": r.get("date", ""),
                "decl": r.get("our_decl", ""),
                "mode": r.get("mode", ""),
                "paper": (rd / "paper.pdf").exists(),
                "depth": (r.get("assessment") or {}).get("depth", ""),
                "url": f"{REPO_URL}/blob/{BRANCH}/results/{slug}/README.md"
                if (rd / "README.md").exists()
                else f"{REPO_URL}/blob/{BRANCH}/{r.get('lean_file', '')}",
            }
        )
    out.sort(key=lambda x: (["new", "first", "independent", "misformal", "other"].index(x["cls"]), x["title"].lower()))
    return out


def package_entry(d: Path, all_samples_sink: list[str] | None = None, url_root: str | None = None):
    title, lede = md_title_and_lede(d)
    files, lines, thms, samples = lean_stats(d)
    if all_samples_sink is not None:
        all_samples_sink.extend(samples)
    name = clean(title or d.name)
    name = re.sub(r"^(Verification Receipt|Attribution):\s*", "", name)
    if name.lower() in {"attribution", "license"}:
        name = d.name
    name = re.split(r"\s+\((?:Pure|`?Pure)|:\s", name)[0].strip()
    rng = random.Random(d.name)
    best = sorted(samples, key=score_thm, reverse=True)[:12]
    desc = clean(lede or "")
    if desc.startswith("Copyright"):
        desc = ""
    return {
        "dir": d.name,
        "name": truncate(name, 70),
        "desc": truncate(desc, 230),
        "theorems": thms,
        "lines": lines,
        "files": len(files),
        "sample": rng.choice(best) if best else "",
        "url": url_root or f"{REPO_URL}/tree/{BRANCH}/packages/{d.name}",
    }


def count_jsonl(d: Path) -> int:
    n = 0
    for p in d.rglob("*.jsonl"):
        try:
            with p.open("rb") as fh:
                n += sum(1 for ln in fh if ln.strip())
        except OSError:
            pass
    return n


# --------------------------------------------------------------------------- open pull requests
#
# Work in open PRs is shown in its normal section, tagged "in review". When a PR merges, the
# push to main rebuilds the page from the merged tree and the tag simply disappears, so the page
# never needs a manual update. Folders are keyed by these top-level directories (and depth).

FOLDER_DEPTH = {"studies": 1, "packages": 1, "dec12_engines": 1, "projects": 1, "certs": 2, "statements_only": 0, "results": 1}
# paths that say nothing about the mathematics a PR carries; left out of its "other files" list
NOISE_PREFIXES = (".github/", "catalog.json", "CONTENTS.md", "RESULTS.md", "AREAS.md", "README.md", ".gitignore")
API = "https://api.github.com"
OWNER_REPO = "Foundation-0/math0"


def folder_key(path: str) -> str | None:
    parts = path.split("/")
    depth = FOLDER_DEPTH.get(parts[0])
    if depth is None or len(parts) < depth + 2:
        return None
    return "/".join(parts[: depth + 1])


def _api(url: str, raw: bool = False):
    headers = {
        "Accept": "application/vnd.github.raw" if raw else "application/vnd.github+json",
        "User-Agent": "math0-site-builder",
        "X-GitHub-Api-Version": "2022-11-28",
    }
    tok = os.environ.get("GITHUB_TOKEN") or os.environ.get("GH_TOKEN")
    if tok:
        headers["Authorization"] = f"Bearer {tok}"
    req = urllib.request.Request(url, headers=headers)
    with urllib.request.urlopen(req, timeout=30) as r:
        body = r.read()
    return body if raw else json.loads(body)


# --------------------------------------------------------------------------- reviews
#
# Every open PR carries code reviews that say why it is not merged yet. The page shows, for each PR,
# the reviewers' verdicts plus two sentences lifted from the most recent review: what the reviewer
# checked and found sound, and what still holds the PR back. Nothing is paraphrased; the sentences
# are the reviewer's own, and the card links to the full review.

REVIEW_HEADER = re.compile(
    r"^(?:first review|re-?review|review of my own pr|checked (?:at )?head|verdict|inline comments)\b", re.I)
STRONG_HOLD = re.compile(
    r"\b(?:block(?:s|er|ers|ing)?|remain(?:s|ing)?|still|one item|two items|needs? a maintainer|"
    r"before merge|holds? (?:the|this) (?:pr|merge)|un(?:addressed|resolved|fixed)|"
    r"not (?:yet )?(?:been )?(?:addressed|fixed|resolved|done|in place))\b", re.I)
WEAK_HOLD = re.compile(
    r"\b(?:needs?|missing|no ci|no workflow|does not|do not|cannot|fails?|never defined|overstat\w*|"
    r"contradicts?|redistribution|absent)\b", re.I)
RESOLVED = re.compile(
    r"\b(?:fixed|fixing|corrected|repaired|addressed|resolved|in good shape|checks? out|in place|is done|are done|"
    r"clos(?:es|ed) (?:the|that|this) gap)\b", re.I)
CONFIRM_WORDS = (
    r"pass(?:es|ed)?|checks? out|reproduc\w*|regenerat\w*|match(?:es|ed)?|green|verif(?:y|ies|ied)|"
    r"correct|clean|byte for byte|byte-identical|bit-identical|re-?deriv\w*|confirm\w*|sound|honest|ready|"
    r"recomput\w*|fixed|addressed|in place|good shape|is done|zero failures|0 failures|matching|reproducible")
CONFIRMS = re.compile(rf"\b(?:{CONFIRM_WORDS})\b", re.I)
# "is not correct", "did not reproduce", "fails to match", "never passes": a confirmation word, negated
NEGATED_CONFIRM = re.compile(
    rf"\b(?:not|never|cannot|no longer|nor|fails? to|failed to|unable to)\s+(?:[\w-]+\s+){{0,2}}?(?:{CONFIRM_WORDS})\b",
    re.I)
NOT_A_FINDING = re.compile(r"^(?:please|github rejects|treat this|with |once |if )|\b(?:would|should|could)\b", re.I)
SAYS_CHANGES = re.compile(r"verdict:?\s*\**\s*(?:request(?:ed)? changes|changes requested)", re.I)


# abbreviations, and capital initials ("J. Smith"); a lone small letter ("mod p.") ends a sentence
ABBREV_END = re.compile(
    r"(?:\b(?i:e\.g|i\.e|etc|vs|cf|al|fig|figs|eq|eqs|thm|lem|prop|cor|sec|approx|resp|ref|refs|pp|vol)\.|"
    r"(?:^|\s)[A-Z]\.)$")


def _sentences(body: str) -> list[str]:
    lines = [ln for ln in body.splitlines() if not ln.lstrip().startswith(">")]  # drop quoted footers
    txt = clean("\n".join(lines))
    txt = re.sub(r"\s+", " ", txt)
    # split after . ! ? and a space, so "checks out. vp_int returns 999" is two sentences; then rejoin
    # splits that follow an abbreviation ("e.g.", "Eq.") or an initial ("J. Smith")
    out: list[str] = []
    for part in re.split(r"(?<=[.!?])\s+(?=\S)", txt):
        if out and ABBREV_END.search(out[-1]):
            out[-1] += " " + part
        else:
            out.append(part)
    return [p.strip() for p in out if p.strip()]


def _review_sentences(body: str) -> list[str]:
    out = []
    for st in _sentences(body):
        st2 = re.sub(r"^.*?—\s*\**changes requested\**\.?\s*", "", st, flags=re.I) if "—" in st else st
        if not st2 or REVIEW_HEADER.match(st2) or re.fullmatch(r"[\w\s`—-]*changes requested\.?", st2, re.I):
            continue
        out.append(st2)
    return out


def _norm(st: str) -> str:
    """Spell contractions out, so "isn't fixed" and "is not fixed" read the same."""
    st = st.replace("\u2019", "'")
    st = re.sub(r"\bcan't\b", "cannot", st, flags=re.I)
    st = re.sub(r"\bwon't\b", "will not", st, flags=re.I)
    return re.sub(r"n't\b", " not", st, flags=re.I)


# A sentence often carries two findings: "the sentinel is fixed, but the invalid step is not".
# Each finding is read on its own clause, split at semicolons, colons, dashes, brackets and joining
# words. Commas alone do not split, so "the invalid step, flagged last round, is now fixed" stays one.
CLAUSE_SPLIT = re.compile(
    r"\s*[;:()\u2014\u2013]\s*|\s+-\s+|,?\s+\b(?:and|but|though|although|however|whereas|while|yet|"
    r"except|plus|whilst|instead)\b\s+", re.I)
# Words that keep a fix word from reporting a fix: negations ("not fixed", "unaddressed"), requests
# ("needs to be fixed", "must be addressed", "once fixed"), and partial fixes ("only partly fixed").
STILL_OPEN = re.compile(
    r"\b(?:not|never|no|nor|cannot|un(?:fixed|addressed|resolved|done|changed)|still|remain\w*|yet|"
    r"should|must|need(?:s|ed)?|has to|have to|to be|until|unless|once|if|when|whether|before|will|would|"
    r"could|can|partial\w*|partly|only|incomplete\w*|half|but|though|although|however|except)\b", re.I)


def _clauses(st: str) -> list[str]:
    return [c for c in CLAUSE_SPLIT.split(_norm(st)) if c and c.strip()]


def _reports_fixed(text: str) -> bool:
    """True when the text says a problem has been fixed, and nothing in it says otherwise."""
    text = _norm(text)
    return RESOLVED.search(text) is not None and STILL_OPEN.search(text) is None


# "No blocker remains", "nothing is left": a remaining-word that reports nothing remaining
NOTHING_LEFT = re.compile(
    r"\b(?:no|nothing|none)\b(?:\s+[\w-]+){0,3}?\s+(?:remains?|remaining|is left|are left|outstanding)\b", re.I)


def _is_hold(st: str, strong: bool) -> bool:
    """Some clause asks for a change and does not report that change made."""
    rx = STRONG_HOLD if strong else WEAK_HOLD
    return any(rx.search(NOTHING_LEFT.sub(" ", c)) and not _reports_fixed(c) for c in _clauses(st))


# "No sorry remains" and "found no counterexample" name a problem only to say it is absent. These
# phrases are removed before looking for problems, unless the sentence carves out an exception
# ("no sorry except in Aux.lean", "no gap in the main proof; one still sits in Lemma 3").
_ABSENT = (r"(?:sorry|sorrys|sorries|admits?|axioms?|native_decide|counterexamples?|errors?|gaps?|flaws?|"
           r"mistakes?|problems?|issues?|defects?|holes?|mismatch\w*|failures?|sentinels?|bugs?|asserts?|"
           r"placeholders?|unsafe|implemented_by|partial def)")
NO_PROBLEM = re.compile(
    rf"\b(?:no|zero|without(?: any)?|free of(?: any)?|finds no|found no|nothing like)\s+(?:[\w-]+\s+){{0,2}}?"
    rf"{_ABSENT}(?:\s*(?:/|,|\bor\b|\band\b|\bnor\b)\s*(?:no\s+)?{_ABSENT})*\b|"
    r"\b(?:sorry|axiom|error|gap)-free\b|\bnothing (?:is )?(?:wrong|missing|false|invalid|incorrect)\b", re.I)
CARVES_OUT = re.compile(
    r"\b(?:except|apart from|other than|save for|besides|aside from|outside of|still|but (?:one|two|three|a|an|"
    r"the one|for|in|at)|though (?:one|two|a|an)|(?:one|two|three|some|a few) (?:remain|are left|is left))\b", re.I)


# "No workflow runs the verifier" and "the verifier is never run in CI" ask for a CI job (polish);
# they say nothing about whether the verifier works. Only the words naming the CI gap are removed.
CI_GAP = re.compile(
    r"\b(?:ci|workflows?|(?:queued |path-scoped |ci )?jobs?|github actions|the pipeline)\s+(?:[\w-]+\s+){0,3}?"
    r"(?:runs?|running|executes?|invokes?|calls?)\b|"
    r"\b(?:not|never) (?:be |been |being )?(?:run|executed|built|compiled|checked|type-?checked|tested) "
    r"(?:in|by|under|on|from) (?:the |a |any )?(?:ci|workflows?|github actions|jobs?)\b", re.I)


# Text in double quotes is someone else's wording (the PR's claim, or a suggested label), not a finding
QUOTED = re.compile(r"\"[^\"]{1,200}\"|\u201c[^\u201d]{1,200}\u201d")


def _without_non_problems(st: str) -> str:
    """The sentence with CI-gap wording and "no sorry"-style absences removed (see above)."""
    n = CI_GAP.sub(" ", QUOTED.sub(" ", _norm(st)))
    if not CARVES_OUT.search(n):
        n = NOTHING_LEFT.sub(" ", NO_PROBLEM.sub(" ", n))
    return n


def open_problems(st: str) -> set[str]:
    """Kinds of substantive problem (proof gap, reproducibility, verifier code, Lean claims) that a
    sentence reports and does not report fixed. Read clause by clause, and also as a whole so that
    a phrase spanning a split point is still seen. Errs toward finding a problem."""
    n = _without_non_problems(st)
    pieces = [c for c in CLAUSE_SPLIT.split(n) if c and c.strip()]
    if not _reports_fixed(n):
        pieces.append(n)
    return {kind for kind, rx in SUBSTANTIVE for c in pieces if rx.search(c) and not _reports_fixed(c)}


def _is_confirmation(st: str) -> bool:
    n = _norm(st)
    return (not NOT_A_FINDING.search(n) and CONFIRMS.search(n) is not None
            and not NEGATED_CONFIRM.search(n) and not open_problems(n)
            and not re.search(r"\b(?:did not|does not|not finish|no automated)\b", n, re.I)
            and (_reports_fixed(n) or not (_is_hold(n, True) or _is_hold(n, False))))


def summarize_review(body: str) -> tuple[str, str]:
    """(what checks out, what holds the PR) as the reviewer's own sentences."""
    sents = _review_sentences(body)
    checked, held = "", ""
    # a doubted proof step outranks every other open item
    hold_i = next((i for i, st in enumerate(sents)
                   if not st.lower().startswith("nit") and "proof gap" in open_problems(st)), None)
    if hold_i is None:
        hold_i = next((i for i, st in enumerate(sents) if _is_hold(st, True)), None)
    if hold_i is None:
        hold_i = next((i for i, st in enumerate(sents) if _is_hold(st, False)), None)
    good = [st for i, st in enumerate(sents) if i != hold_i and _is_confirmation(st)]
    if good:
        checked = good[0]
        if len(checked) < 70 and len(good) > 1:
            checked += " " + good[1]
    if hold_i is not None:
        held = sents[hold_i]
        if len(held) < 80 and hold_i + 1 < len(sents):  # "One blocker remains." -> add what it is
            held += " " + sents[hold_i + 1]
    return truncate(checked, 260), truncate(held, 300)


# What reviewers confirmed, sorted into the three checks the public page shows. A box is ticked
# only when some reviewer's latest review has a sentence that confirms it and none of that
# reviewer's sentences casts doubt on the same thing. Labels on the PR override the inference:
# verified:math / verified:lean / verified:repro tick a box, unverified:<same> clears it.
MATH_TOPIC = re.compile(
    r"\b(?:arithmetic|computations?|computed|proofs?|characteri[sz]ation|identit(?:y|ies)|recomput\w*|"
    r"re-?deriv\w*|derivations?|witness(?:es)?|minima|counts?|values|bounds?|certification|"
    r"mathematics|math|scope table|inequalities|construction|recurrence|coefficients?|figures|tables?|brackets?)\b", re.I)
REPRO_TOPIC = re.compile(
    r"\b(?:verifiers?|reproduc\w*|byte for byte|byte-identical|bit-identical|regenerat\w*|replays?|"
    r"sha256sums|sha256sum|checksums?|hashes|failures|exit 0|checks? pass|PASS)\b", re.I)
LEAN_OK = re.compile(
    r"(?:lean (?:build|audit|kernel|check|axiom audit)\w*[^.]*?\b(?:pass\w*|green|clean|builds?|succeed\w*|"
    r"in place|runs?)\b|axiom (?:log|audit|lists?|prints?)[^.]*?(?:\[\]|empty|propext)|"
    r"(?:theorems?|declarations?)[^.]*?(?:report|print)s? \[\]|lean audit|kernel check with|"
    r"no sorry|including the lean)", re.I)
LEAN_DOUBT = re.compile(
    r"\b(?:by eye|proves nothing|not formali[sz]ed|does not ship|do not exist|no ci build|"
    r"not compile|kernel-certified|conflict|unchecked|sorry files|not built|not machine-checked)\b", re.I)


# a reported problem of each kind clears the box it would cast doubt on
DOUBTS = {"proof gap": "math", "reproducibility": "repro", "verifier code": "repro", "Lean claims": "lean"}


def confirmed_checks(reviews: list[dict], findings: list[dict] | None = None) -> dict[str, bool]:
    """Boxes ticked by the standing reviews. A box is ticked when some standing review confirms it,
    and cleared when any current finding (default: the standing reviews; see current_findings)
    reports an open problem of that kind."""
    got = {"math": False, "lean": False, "repro": False}
    doubt = set()
    for r in reviews:
        for st in _review_sentences(r.get("body") or ""):
            if not _is_confirmation(st):
                continue
            if MATH_TOPIC.search(st):
                got["math"] = True
            if REPRO_TOPIC.search(st):
                got["repro"] = True
            if LEAN_OK.search(st):
                got["lean"] = True
    for r in reviews if findings is None else findings:
        for st in _review_sentences(_findings_text(r)):
            if LEAN_DOUBT.search(st) and re.search(r"\blean\b|axiom|kernel|formali", st, re.I):
                doubt.add("lean")
            if not st.lower().startswith(("nit", "non-blocking")):
                doubt |= {DOUBTS[k] for k in open_problems(st)}
    if "lean" in doubt:
        got["lean"] = False
    if got["lean"] and "math" not in doubt:  # a kernel-checked proof is checked mathematics
        got["math"] = True
    for k in doubt:
        got[k] = False
    return got


def apply_labels(checks: dict[str, bool], labels: list[str]) -> dict[str, bool]:
    for k in list(checks):
        if f"verified:{k}" in labels:
            checks[k] = True
        if f"unverified:{k}" in labels:
            checks[k] = False
    return checks


def _findings_text(r: dict) -> str:
    """A review's text plus the inline comments filed with it, which often carry the findings."""
    return "\n\n".join([r.get("body") or ""] + list(r.get("_inline") or []))


def _is_bot(user: dict) -> bool:
    return user.get("type") == "Bot" or user.get("login", "").endswith("[bot]")


def current_findings(reviews: list[dict], comments: list[dict], standing: dict[str, str],
                     since: str, author: str) -> list[dict]:
    """Everything that can still report a problem, as review-shaped dicts.

    That is each reviewer's standing review and everything they posted at or after it (comment
    reviews, inline comments filed alone, conversation comments), plus anything anyone posted after
    the latest standing change request. A later comment does not change a verdict, but it can report
    a problem, and a problem reported after a maintainer applies held:polish must still veto it.
    The PR author's own posts are left out: their replies quote the findings they answer."""
    out = []
    for r in list(reviews) + list(comments):
        user = r.get("user") or {}
        login, when = user.get("login", "?"), r.get("submitted_at") or ""
        if _is_bot(user) or login == author or r.get("state") in ("PENDING", "DISMISSED"):
            continue
        if (login in standing and when >= standing[login]) or (since and when > since):
            out.append(r)
    return out


def review_status(reviews: list[dict], head_sha: str, pr_url: str, author: str = "",
                  comments: list[dict] = ()) -> dict:
    """Each reviewer's standing verdict, counted the way GitHub counts it, plus quotes from one review.

    A reviewer's verdict is their latest approve, request-changes or dismissed review; a later
    comment review does not replace it. A comment counts only for a reviewer with no verdict review,
    and a comment whose text says "verdict: changes requested" counts as a change request only while
    it is at the current head and no approval has landed after it. Bots and the PR author are left
    out. Problems are read more widely than verdicts: see current_findings. "comments" are the PR's
    conversation comments, shaped like reviews (user, submitted_at, body).
    """
    by: dict[str, list[dict]] = {}
    for r in sorted(reviews, key=lambda r: r.get("submitted_at") or ""):
        user = (r.get("user") or {})
        if _is_bot(user) or (author and user.get("login") == author):
            continue
        if r.get("state") == "PENDING":
            continue
        if r.get("state") == "COMMENTED" and not (r.get("body") or "").strip():
            continue  # bare inline-comment wrappers say nothing about the verdict
        by.setdefault(user.get("login", "?"), []).append(r)
    approved_at = [r.get("submitted_at") or "" for rs in by.values() for r in rs if r.get("state") == "APPROVED"]

    standing = []  # (login, review, verdict)
    for login, rs in by.items():
        verdicts = [r for r in rs if r.get("state") in ("APPROVED", "CHANGES_REQUESTED", "DISMISSED")]
        if verdicts:
            r = verdicts[-1]
            v = {"APPROVED": "approved", "CHANGES_REQUESTED": "changes", "DISMISSED": "dismissed"}[r["state"]]
        else:
            r, v = rs[-1], "commented"
            when = r.get("submitted_at") or ""
            if (SAYS_CHANGES.search(r.get("body") or "") and r.get("commit_id") == head_sha
                    and not any(a > when for a in approved_at)):
                v = "changes"
        standing.append((login, r, v))

    people = [{"login": login, "verdict": v, "at_head": r.get("commit_id") == head_sha,
               "date": (r.get("submitted_at") or "")[:10], "url": r.get("html_url") or pr_url}
              for login, r, v in standing]
    live = [(login, r, v) for login, r, v in standing if v != "dismissed"]
    counts = {"approved": 0, "changes": 0, "commented": 0}
    for _, _, v in live:
        counts[v] += 1
    last_change = max((r.get("submitted_at") or "" for _, r, v in live if v == "changes"), default="")
    findings = current_findings(reviews, comments, {login: r.get("submitted_at") or "" for login, r, _ in live},
                                last_change, author)
    base = {"reviewers": len(live), **counts, "people": people, "_live": [r for _, r, _ in live],
            "_findings": findings, "problems": review_problems(findings), "last_change_request": last_change}
    if not live:
        return {"state": "none", "checked": "", "held": "", "at_head": False, "date": "", "url": pr_url,
                "by": "", "verdict": "", "blockers": [], "change_blockers": [], **base}
    state = "changes" if counts["changes"] else "approved" if counts["approved"] else "commented"
    # quote one review only: the most recent standing one, preferring one at the current head.
    # The card names it and links it, and both sentences come from it.
    login, pick, v = max(live, key=lambda t: (t[1].get("commit_id") == head_sha, t[1].get("submitted_at") or ""))
    checked, held = summarize_review(pick.get("body") or "")
    # kinds of fix asked for, gathered from every standing change request, not only the quoted one
    change_blockers = [blocker_tags(_findings_text(r)) for _, r, vv in live if vv == "changes"]
    return {
        "state": state,
        "checked": checked,
        "held": held if v == "changes" else "",
        "at_head": pick.get("commit_id") == head_sha,
        "date": (pick.get("submitted_at") or "")[:10],
        "url": pick.get("html_url") or pr_url,
        "by": login,
        "verdict": v,
        "blockers": sorted({t for tags in change_blockers for t in tags}, key=BLOCKER_ORDER.index),
        "change_blockers": change_blockers,
        **base,
    }


def review_problems(reviews: list[dict]) -> list[str]:
    """Substantive problems (see open_problems) that any of these reviews reports and does not
    report fixed, nits left out. Any one keeps the public page from saying "final fixes"."""
    found = set()
    for r in reviews:
        for st in _review_sentences(_findings_text(r)):
            if not st.lower().startswith(("nit", "non-blocking")):
                found |= open_problems(st)
    return [k for k, _ in SUBSTANTIVE if k in found]


# Substantive problems. These are looked for in every sentence of every current finding (standing
# reviews, later comments and inline comments; see current_findings), not only in sentences phrased
# as blockers, because reviewers often state them flatly ("the verifier returns 999 for zero"). They are deliberately broad, because a match can only
# take something off the public page: it keeps "final fixes" off and clears the box it concerns.
# A miss cannot put "final fixes" on the page, because that also needs a maintainer's held:polish
# label. No word list catches every phrasing, so the label, not this list, is what grants the claim.
PROOF_GAP = re.compile(
    r"\b(?:"
    # not shown
    r"not (?:established|proved|proven|shown|justified|rigorous|true|valid|a valid)|unestablished|unjustified|"
    r"(?:unproved|unproven|unsupported|unsubstantiated|open) (?:step|claim|case|lemma|bound|inequality|identity|"
    r"assertion|estimate|conjecture|hypothesis)s?|does not (?:follow|prove|establish|show|justify|imply|hold|work for)|"
    r"fails? to (?:prove|establish|show|justify|hold)|non sequitur|hand-?wav\w*|lacks? (?:a valid|rigou?r|a proof)|"
    r"(?:needs?|requires?|missing) (?:a |an )?(?:proof|justification|argument)|no proof (?:of|for|is given)|"
    r"(?:without|asserted without) proof|begs the question|circular|assumes what|"
    r"never (?:proved|proven|shown|established|justified)|(?:do|does|did) not (?:check out|work)|"
    r"(?:do|does|did) not (?:believe|think|see (?:why|how))|not (?:convinced|persuaded)|unconvinced|"
    r"doubtful|dubious|questionable|(?:i|we) doubt|"
    r"unclear (?:whether|why|how|that) (?:\S+ ){0,4}?(?:holds|follows|works|is true|is valid|is correct)|"
    # wrong
    r"invalid|incorrect|erroneous\w*|mistaken|mistakes?|flaw(?:s|ed)?|fallac\w*|untrue|"
    r"(?:is|are|was|were|becomes?|proves?) (?:false|wrong)|"
    r"false (?:bound|claim|statement|inequality|lemma|identity|equality|step|assertion|estimate)|"
    r"(?:bound|claim|inequality|lemma|identity|step|estimate) is false|"
    r"(?:is|gives?|found|finds?) a counterexample to (?:the |this |your |lemma |step |claim |theorem )|"
    r"wrong (?:answer|result|value|count|bound|formula|constant|exponent|statement|direction|inequality|sum|"
    r"total|sign|index|case|way)|division by zero|divides? by zero|"
    r"(?:drops?|loses?|missing|extra|off by) (?:a )?factor|"
    r"(?:constant|exponent|coefficient|factor|bound|value|sign|index|term) \S+ should (?:be|read)|"
    r"conflat\w*|confus(?:es|ed|ing) (?:\S+ ){0,3}?with|"
    r"(?:fails|false|wrong) numerically|numerically (?:false|wrong)|"
    r"(?:omit\w*|drops?|ignor\w*) (?:the |a |an )?(?:\S+ ){0,2}?(?:hypothes[ie]s|assumption|condition|term)s?|"
    r"(?:a|the|one|this|that|new|real|serious|significant|non-?trivial|logical) gap|"
    r"(?:sign|index|indexing|rounding|arithmetic|algebra\w*|computational|calculation|off-by-one) "
    r"(?:error|mistake|slip)s?|errors? in (?:the|this|a|its|one|step|line|lemma|equation|eq)|"
    r"overcount\w*|undercount\w*|miscount\w*|violat\w*|"
    r"contradicts? (?:lemma|theorem|table|eq|equation|the (?:bound|lemma|theorem|table|computation|data|count))|"
    r"without (?:justification|an argument)|wrong (?:set|range|domain|quantifier|type|order)|"
    r"(?:bound|claim|inequality|lemma|identity|argument|proof|step|estimate|formula|theorem|statement|"
    r"induction|reduction) (?:\w+ ){0,2}?(?:fails|breaks(?: down)?) (?:for|when|at)|"
    # incomplete
    r"gap in (?:the|this|a|its) (?:proof|argument)|hole in (?:the|this|a|its) (?:proof|argument)|"
    r"incomplete (?:proof|argument|case analysis|induction)|(?:proof|argument|case analysis) is incomplete|"
    r"(?:missing|omitted|unhandled|uncovered|overlooked|untreated) (?:sub)?cases?|missing steps?|"
    r"missing (?:\S+ ){1,4}?(?:sub)?cases|"
    r"(?:proof|argument|step|case|half|part|justification) (?:of (?:\S+ ){1,4}?)?(?:is|are) missing|"
    r"(?:sub)?cases? (?:\S+ ){0,4}?(?:is|are|was|were|goes|go) (?:missing|omitted|overlooked|unhandled|"
    r"not (?:covered|handled|treated|considered))|misses (?:the|a|one) (?:sub)?case|"
    r"does not (?:cover|handle|treat|consider) (?:the |a |one )?(?:sub)?cases?|"
    r"only (?:proves|shows|establishes|holds|works|treats|handles|covers|considers|applies)\b|"
    r"vacuous(?:ly)? true|trivially true"
    r")\b", re.I)
REPRO_PROBLEM = re.compile(
    r"\b(?:filenotfound\w*|modulenotfound\w*|importerror|traceback|crash\w*|segfault\w*|out of memory|"
    r"times? out|timed out|"
    r"(?:cannot|could not|did not|does not|fails? to|failed to) (?:be )?(?:reproduced?|regenerated?|replicated?|"
    r"rerun|re-run|run|match)|not (?:reproducible|run as written)|irreproducible|non-?reproducible|"
    r"exits? (?:1|non-?zero|immediately|with an? error)|hash mismatch|hashes? (?:do(?:es)? not|differ)|"
    r"mismatch\w*|differs? from (?:the )?(?:recorded|committed|stored|published|claimed|reported|shipped)|"
    r"(?:different|another) (?:output|result|hash|count|value)s? (?:from|than)|nondetermin\w*|non-determin\w*|"
    r"absolute path|unseeded|non-?existent|(?:file|path|module|input|directory)s? (?:that )?(?:does|do) not exist|"
    r"not (?:in|included in|shipped with|part of|committed to) the (?:pr|repo|commit|branch)|"
    r"missing from the (?:pr|repo|commit|branch)|"
    r"missing (?:input|file|data|dependency|dependencies|script|module|package)s?|"
    r"did not finish)\b", re.I)
VERIFIER_PROBLEM = re.compile(
    r"\b(?:sentinel|returns? (?:none|null|999|0 for)|return(?:s|ing)? 999|bare asserts?|"
    r"hard-?cod\w* (?:the |an? |its )?(?:expected|answer|result|output|value|count|pass|true|success)\w*|"
    r"off-by-one|pass(?:es)? even (?:when|if)|without (?:actually )?(?:checking|testing|verifying|comparing)|"
    r"only (?:checks?|tests?|verifies)\b|wrong (?:sign|index|modulus|bound)|silently (?:pass\w*|skip\w*|ignor\w*)|"
    r"would pass instead of failing|treats? (?:\S+ ){0,3}?as (?:success|a pass|passing)|rubber stamp|"
    r"vacuous\w*|tautolog\w*|"
    r"always (?:pass\w*|succeed\w*|returns? (?:true|0|ok|pass)|prints? (?:ok|pass)|exits? 0)|"
    r"never fails?|can(?:not| never) fail|pass(?:es)? (?:trivially|unconditionally|regardless|no matter)|"
    r"trivially pass\w*|checks? nothing|tests? nothing|verif(?:y|ies) nothing|"
    r"(?:does|do) not (?:actually )?(?:check|test|verify|compare|assert|exercise)|"
    r"never (?:checks?|tests?|compares?|asserts?)|(?:is|are) never called|not actually (?:check|test|verif)\w*|"
    r"no-?op|swallow\w*|(?:bare|blanket|broad) except\w*|except(?:ion)?:? pass|"
    r"ignor(?:es|ed|ing) (?:the )?(?:return|exit) (?:code|value|status)|exits? 0 (?:on|even|regardless|after)|"
    r"asserts? (?:are )?(?:disabled|stripped|skipped)|compares? (?:\S+ ){0,3}?(?:against|with|to) itself|"
    r"checks? (?:its|their) own output|circular check|"
    r"floating[- ]point (?:error|comparison|equality|rounding)|overflow\w*|precision loss|loses precision|"
    r"mis-?comput\w*|wrong (?:answer|output|result|value|count|total)|"
    r"(?:skips?|skipped|skipping) (?:the |some |all |every )?(?:cases?|checks?|tests?|inputs?)|"
    r"insufficient(?:ly)? (?:check|test)\w*|weak (?:check|test)s?)\b", re.I)
LEAN_PROBLEM = re.compile(
    r"(?:\b(?:sorr(?:y|ies|ys)|admit|native_decide|unsafe|implemented_by|partial def|postulat\w*|"
    r"(?:extra|additional|new|custom|own|non-?standard|unlisted|undeclared|user-?declared|unsound) axioms?(?!-)|"
    r"(?:declares?|introduces?|adds?) (?:an? |its own |new )?axioms?(?!-)|(?:uses?|assumes?) (?:an |its own )axiom(?!-)|"
    r"axioms? beyond|(?:leans?|relies?|rests?|depends?) on (?:an? )?(?:\S+ ){0,2}?axiom(?!-)|"
    r"axioms? (?:that is |which is )?not in (?:mathlib|lean|core)|"
    r"(?:kernel|lean|elaborator) rejects?|rejected by (?:the )?(?:kernel|lean)|"
    r"does not (?:build|compile|typecheck|type-?check|elaborate)|"
    r"fails? to (?:build|compile|typecheck|type-?check|elaborate)|not built|"
    r"(?:build|compilation|compile|type|elaboration) (?:fails|failed|failure|errors?|broken)|"
    r"lake build (?:fails|failed|errors?)|unknown (?:identifier|constant|declaration)|"
    r"theorem names that do not exist|mis-?formali\w*|formali[sz]es (?:a )?(?:different|weaker)|"
    r"proves? (?:a )?(?:different|weaker) (?:statement|theorem|result)|"
    r"weaker than (?:the )?(?:claimed|stated|paper|informal)|"
    r"statement (?:does not match|differs|is weaker|is different|is not the)|"
    r"not (?:kernel-?)?checked by lean|not machine-checked)\b|@\[extern)", re.I)
SUBSTANTIVE = [("proof gap", PROOF_GAP), ("reproducibility", REPRO_PROBLEM),
               ("verifier code", VERIFIER_PROBLEM), ("Lean claims", LEAN_PROBLEM)]
# Kinds of request, read from the sentences that ask for something. The substantive kinds here are
# broad topic words ("checksums", "axioms"); open_problems adds substantive problems stated anywhere.
BLOCKER_KINDS = [
    ("CI", re.compile(r"\b(?:ci|workflows?|path-scoped|green run|no job)\b", re.I)),
    ("licence", re.compile(r"\b(?:licen[cs]e|permission|redistribution|legal|copyright)\b", re.I)),
    ("maintainer call", re.compile(r"\bmaintainer\b", re.I)),
    ("Lean claims", re.compile(r"\b(?:lean|axioms?|formali[sz]\w*|kernel|theorem names)\b", re.I)),
    ("reproducibility", re.compile(r"\b(?:reproduc\w*|filenotfound\w*|absent|not shipped|cannot be reproduced|"
                                   r"hash(?:es)?|checksums?|sha256sums|cannot run|does not run|not run as written|exits? 1)\b", re.I)),
    ("wording & citations", re.compile(r"\b(?:readme|wording|labels?|cites?|citations?|references?|docstring|"
                                       r"header|pr body|paper|convention|status line|scope)\b", re.I)),
]


# kinds that are polish: fixing them changes no mathematics and no computed result
POLISH = {"CI", "wording & citations", "depends on a PR", "maintainer call", "licence"}


def blocker_tags(body: str) -> list[str]:
    """Kinds of fix the review's open items ask for. Polish kinds come from sentences phrased as
    requests; substantive kinds are looked for in every sentence (see open_problems)."""
    sents = [st for st in _review_sentences(body) if not st.lower().startswith(("nit", "non-blocking"))]
    holds = [st for st in sents if _is_hold(st, True) or _is_hold(st, False)]
    text = " ".join(holds)
    clean_text = " ".join(map(_without_non_problems, holds))
    tags = [k for k, rx in BLOCKER_KINDS if rx.search(text if k in POLISH else clean_text)]
    found = set().union(*map(open_problems, sents)) if sents else set()
    tags += [kind for kind, _ in SUBSTANTIVE if kind in found and kind not in tags]
    tags.sort(key=BLOCKER_ORDER.index)
    if re.search(r"#\d+", text):
        tags.append("depends on a PR")
    return tags


BLOCKER_ORDER = ["proof gap"] + [k for k, _ in BLOCKER_KINDS] + ["verifier code", "depends on a PR"]


def ci_summary(runs: list[dict]) -> dict:
    out = {"total": len(runs), "passed": 0, "failed": 0, "pending": 0, "skipped": 0, "failing": []}
    for r in runs:
        c = r.get("conclusion")
        if r.get("status") != "completed" or c is None:
            out["pending"] += 1
        elif c in ("success",):
            out["passed"] += 1
        elif c in ("skipped", "neutral"):
            out["skipped"] += 1
        else:
            out["failed"] += 1
            out["failing"].append(r.get("name", "?"))
    out["failing"] = sorted(set(out["failing"]))[:8]
    out["state"] = ("failing" if out["failed"] else "pending" if out["pending"] else
                    "passing" if out["passed"] else "none")
    return out


def pr_kind(meta: dict, files: list[str]) -> str:
    """math: adds or changes mathematics; statements: unproved Lean targets only; site: tooling, site or docs only."""
    keys = meta["adds"] + meta["changes"]
    if keys and all(k == "statements_only" for k in keys):
        return "statements"
    if keys or any(f.endswith((".lean", ".py", ".tex")) and not f.startswith((".github/", "site/", "scripts/")) for f in files):
        return "math"
    if any(f.endswith(".md") and not f.startswith(("site/", ".github/")) and f not in NOISE_PREFIXES for f in files):
        return "math"  # a mathematical note, such as docs/*.md
    return "site"


POLISH_LABEL = "held:polish"


def polish_label(labels: list[str], labeled_at: str, rv: dict, checks: dict,
                 labeled_by: str = "", author: str = "") -> dict:
    """The maintainers' "only polish is left" label, and whether it still stands.

    The label stands only if it was applied strictly after the latest standing change request, so a
    new change request takes "final fixes" off the public page until a maintainer applies it again.
    GitHub times are whole seconds, so a label in the same second as a change request does not
    count: the order cannot be told. Nor does a label the PR's own author applied: "only polish is
    left" should come from someone other than the person whose work is held.
    "suggest" marks PRs whose change requests the parser reads as polish only, as a prompt on the
    Repo page; the parser never puts "final fixes" on the public page by itself.
    """
    has = POLISH_LABEL in labels
    last = rv.get("last_change_request") or ""
    by_author = bool(labeled_by) and labeled_by == author
    fresh = has and bool(labeled_at) and labeled_at > last and not by_author
    suggest = (rv.get("state") == "changes" and bool(checks.get("math")) and not rv.get("problems")
               and bool(rv.get("change_blockers"))
               and all(tags and set(tags) <= POLISH for tags in rv["change_blockers"]))
    return {"label": has, "at": labeled_at[:10], "by": labeled_by, "by_author": has and by_author,
            "fresh": fresh, "suggest": suggest and not fresh}


def public_status(m: dict) -> str:
    """The public page's one-line status. "final fixes" claims the PR waits only on polish, so it
    needs all of: a held:polish label applied after the latest change request by someone other than
    the author, a ticked Math box, and no open substantive problem (proof gap, reproducibility,
    verifier code, Lean claims) in any current finding (see current_findings). The parser can veto
    "final fixes" but cannot grant it."""
    rv = m.get("review") or {}
    if m["draft"]:
        return "draft"
    if not rv.get("reviewers"):
        return "awaiting review"
    if rv.get("state") == "approved":
        return "approved"
    if (m["kind"] == "math" and rv.get("state") == "changes" and (m.get("checks") or {}).get("math")
            and not rv.get("problems") and (m.get("polish") or {}).get("fresh")):
        return "final fixes"
    return "in review"


def next_action(m: dict) -> str:
    rv = m.get("review") or {}
    ci = m.get("ci") or {}
    if m["draft"]:
        return "author: draft"
    if not rv.get("reviewers"):
        return "needs review"
    if rv.get("state") == "changes":
        if not any(x["verdict"] == "changes" and x["at_head"] for x in rv.get("people", [])):
            return "needs re-review"  # every standing change request predates the latest commits
        if {"maintainer call", "licence"} & set(rv.get("blockers", [])):
            return "maintainer call"
        if m.get("depends"):
            return "waiting on another PR"
        return "author fixes"
    if rv.get("state") == "approved":
        if ci.get("state") == "failing":
            return "fix CI"
        if ci.get("state") == "pending":
            return "waiting on CI"
        return "ready to merge"
    return "needs verdict"


class PROverlay:
    """Open PRs, the folders each one adds or changes, and their files staged on disk."""

    def __init__(self, stage: Path):
        self.stage = stage
        self.prs: list[dict] = []
        self.new: dict[str, list[dict]] = {}      # folder key -> PRs adding it (newest first)
        self.changed: dict[str, list[int]] = {}   # existing folder key -> PR numbers
        self.files: dict[int, list[str]] = {}
        self.catalog_prs: list[dict] = []

    def load(self) -> None:
        prs = []
        for page in range(1, 6):
            batch = _api(f"{API}/repos/{OWNER_REPO}/pulls?state=open&per_page=100&page={page}")
            prs += batch
            if len(batch) < 100:
                break
        prs.sort(key=lambda p: p["updated_at"], reverse=True)
        jobs: list[tuple[dict, str]] = []
        for pr in prs:
            n = pr["number"]
            files: list[str] = []
            for page in range(1, 31):
                batch = _api(f"{API}/repos/{OWNER_REPO}/pulls/{n}/files?per_page=100&page={page}")
                files += [f["filename"] for f in batch if f.get("status") != "removed"]
                if len(batch) < 100:
                    break
            self.files[n] = files
            head = pr.get("head") or {}
            meta = {
                "number": n,
                "title": pr["title"],
                "url": pr["html_url"],
                "draft": bool(pr.get("draft")),
                "updated": pr["updated_at"][:10],
                "head_repo": (head.get("repo") or {}).get("full_name"),
                "head_ref": head.get("ref", ""),
                "sha": head.get("sha", ""),
                "adds": [],
                "changes": [],
                "other": [],
            }
            try:
                reviews = []
                for page in range(1, 6):
                    batch = _api(f"{API}/repos/{OWNER_REPO}/pulls/{n}/reviews?per_page=100&page={page}")
                    reviews += batch
                    if len(batch) < 100:
                        break
                try:  # inline comments, filed under the review they belong to
                    inline: dict[int, list[str]] = {}
                    for page in range(1, 11):
                        batch = _api(f"{API}/repos/{OWNER_REPO}/pulls/{n}/comments?per_page=100&page={page}")
                        for c in batch:
                            inline.setdefault(c.get("pull_request_review_id"), []).append(c.get("body") or "")
                        if len(batch) < 100:
                            break
                    for r in reviews:
                        r["_inline"] = inline.get(r.get("id"), [])
                except Exception as e:
                    print(f"  warning: inline comments for #{n}: {e}", file=sys.stderr)
                comments = []
                try:  # conversation comments can report a problem too (never a verdict)
                    for page in range(1, 11):
                        batch = _api(f"{API}/repos/{OWNER_REPO}/issues/{n}/comments?per_page=100&page={page}")
                        comments += [{"user": c.get("user") or {}, "submitted_at": c.get("created_at") or "",
                                      "body": c.get("body") or "", "state": "COMMENTED"} for c in batch]
                        if len(batch) < 100:
                            break
                except Exception as e:
                    print(f"  warning: conversation comments for #{n}: {e}", file=sys.stderr)
                meta["review"] = review_status(reviews, meta["sha"], meta["url"],
                                               (pr.get("user") or {}).get("login", ""), comments)
            except Exception as e:  # reviews are a nicety; the page still builds without them
                print(f"  warning: reviews for #{n}: {e}", file=sys.stderr)
            meta["author"] = (pr.get("user") or {}).get("login", "")
            meta["created"] = pr.get("created_at", "")[:10]
            meta["labels"] = [lb["name"] for lb in pr.get("labels") or []]
            meta["polish_at"], meta["polish_by"] = "", ""
            if POLISH_LABEL in meta["labels"]:
                try:  # when the label was last applied, and by whom
                    for page in range(1, 11):
                        batch = _api(f"{API}/repos/{OWNER_REPO}/issues/{n}/events?per_page=100&page={page}")
                        for ev in batch:
                            if (ev.get("event") == "labeled" and (ev.get("label") or {}).get("name") == POLISH_LABEL
                                    and (ev.get("created_at") or "") >= meta["polish_at"]):
                                meta["polish_at"] = ev.get("created_at") or ""
                                meta["polish_by"] = (ev.get("actor") or {}).get("login", "")
                        if len(batch) < 100:
                            break
                except Exception as e:
                    print(f"  warning: label events for #{n}: {e}", file=sys.stderr)
            meta["requested"] = [u["login"] for u in pr.get("requested_reviewers") or []]
            meta["body_refs"] = sorted({int(x) for x in re.findall(r"(?<![\w/])#(\d+)\b", pr.get("body") or "")})
            try:
                det = _api(f"{API}/repos/{OWNER_REPO}/pulls/{n}")
                meta["size"] = {k: det.get(k) for k in ("additions", "deletions", "changed_files")}
                meta["mergeable"] = det.get("mergeable_state") or "unknown"
            except Exception as e:
                print(f"  warning: details for #{n}: {e}", file=sys.stderr)
            try:
                runs = []
                for page in range(1, 4):
                    batch = _api(f"{API}/repos/{OWNER_REPO}/commits/{meta['sha']}/check-runs?per_page=100&page={page}")["check_runs"]
                    runs += batch
                    if len(batch) < 100:
                        break
                meta["ci"] = ci_summary(runs)
            except Exception as e:
                print(f"  warning: checks for #{n}: {e}", file=sys.stderr)
            meta["has_lean"] = any(f.endswith(".lean") and not f.startswith("statements_only/") for f in files)
            keys = sorted({k for k in map(folder_key, files) if k})
            meta["other"] = sorted({f for f in files if not folder_key(f) and not f.startswith(NOISE_PREFIXES)})[:6]
            for k in keys:
                if (ROOT / k).exists():
                    meta["changes"].append(k)
                    self.changed.setdefault(k, []).append(n)
                else:
                    meta["adds"].append(k)
                    first = k not in self.new
                    self.new.setdefault(k, []).append(meta)
                    if first and meta["head_repo"]:
                        depth = len(k.split("/"))
                        lean = [f for f in files if f.startswith(k + "/") and f.endswith(".lean")][:80]
                        mds = [f for f in files if f.startswith(k + "/") and f.endswith(".md") and f.count("/") == depth]
                        jobs += [(meta, f) for f in mds + lean]
            if "catalog.json" in files and meta["head_repo"]:
                self.catalog_prs.append(meta)
                jobs.append((meta, "catalog.json"))
            meta["kind"] = pr_kind(meta, files)
            rv = meta.get("review") or {}
            meta["checks"] = apply_labels(confirmed_checks(rv.get("_live", []), rv.get("_findings", [])),
                                          meta["labels"])
            if not meta["has_lean"]:
                meta["checks"].pop("lean", None)
            self.prs.append(meta)
        open_nums = {m["number"] for m in self.prs}
        for m in self.prs:
            rv = m.get("review") or {}
            held = rv.get("held", "")
            m["depends"] = sorted({int(x) for x in re.findall(r"#(\d+)", held)} & open_nums - {m["number"]})
            m["polish"] = polish_label(m["labels"], m.pop("polish_at", ""), rv, m.get("checks") or {},
                                       m.pop("polish_by", ""), m.get("author", ""))
            m["status"] = public_status(m)
            m["next"] = next_action(m)

        def fetch(job):
            meta, path = job
            body = _api(f"{API}/repos/{meta['head_repo']}/contents/{urllib.parse.quote(path)}?ref={meta['sha']}", raw=True)
            dest = self.stage / f"pr-{meta['number']}" / path
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(body)

        with ThreadPoolExecutor(max_workers=8) as ex:
            for fut in [ex.submit(fetch, j) for j in jobs]:
                try:
                    fut.result()
                except Exception as e:  # one unreadable file should not sink the build
                    print(f"  warning: {e}", file=sys.stderr)

    # helpers for the section builders
    def added(self, prefix: str):
        """(key, staged folder, PR metas) for folders under prefix that open PRs add."""
        for k, metas in sorted(self.new.items()):
            if k.startswith(prefix + "/") or k == prefix:
                yield k, self.stage / f"pr-{metas[0]['number']}" / k, metas

    def tag(self, metas: list[dict]) -> list[dict]:
        return [{"number": m["number"], "url": m["url"], "draft": m["draft"],
                 "state": (m.get("review") or {}).get("state", "none")} for m in metas]

    def url(self, key: str, metas: list[dict]) -> str:
        """Link to the folder at the PR's head commit. Not the branch name: a branch named like the
        folder ("studies/x") makes ref and path ambiguous, and the branch is deleted at merge."""
        m = metas[0]
        return f"https://github.com/{m['head_repo']}/tree/{m['sha']}/{key}"

    def files_under(self, key: str, metas: list[dict]) -> list[str]:
        return [f for f in self.files[metas[0]["number"]] if f.startswith(key + "/")]


class NoOverlay(PROverlay):
    def __init__(self):
        super().__init__(Path("/nonexistent"))


def mark_changed(entry: dict, key: str, ov: PROverlay) -> dict:
    if key in ov.changed:
        entry["pending"] = ov.changed[key]
    return entry


# --------------------------------------------------------------------------- sections, with overlay


def cert_family(f: Path, url: str) -> dict:
    title, _ = md_title_and_lede(f)
    return {
        "dir": f.name,
        "name": pretty_slug(re.sub(r"-certs?$", "", f.name)),
        "title": truncate(clean(title or f.name), 90),
        "records": count_jsonl(f),
        "url": url,
    }


def build_certs(ov: PROverlay):
    doms: dict[str, list[dict]] = {}
    for dom in sorted((ROOT / "certs").iterdir()):
        if dom.is_dir():
            doms[dom.name] = [
                mark_changed(cert_family(f, f"{REPO_URL}/tree/{BRANCH}/certs/{dom.name}/{f.name}"), f"certs/{dom.name}/{f.name}", ov)
                for f in sorted(dom.iterdir())
                if f.is_dir()
            ]
    for key, staged, metas in ov.added("certs"):
        dom = key.split("/")[1]
        e = cert_family(staged, ov.url(key, metas))
        e["pr"] = ov.tag(metas)
        doms.setdefault(dom, []).append(e)
    return [{"dir": d, "name": pretty_slug(d), "families": fams} for d, fams in sorted(doms.items())]


STOP = {"track", "audit", "expedition", "stream", "the", "and", "of", "lean4", "r2", "s"}


def study_symbols(dirs: list[str]) -> dict[str, str]:
    used: set[str] = set()
    out = {}
    for d in dirs:
        words = [w for w in re.split(r"[-_]+", d) if w and w not in STOP and not re.fullmatch(r"(s\d+[a-z]?|audit\d+r\d*|\d+r\d*|r\d+)", w)]
        if not words:
            words = [d]
        cands = []
        w0 = words[0]
        if len(words) >= 2 and words[1][0].isalpha():
            cands.append(w0[0].upper() + words[1][0].lower())
        cands += [w0[0].upper() + c.lower() for c in w0[1:] if c.isalpha()]
        for w in words[1:]:
            cands += [w0[0].upper() + c.lower() for c in w if c.isalpha()]
        cands += [w0[0].upper()]
        sym = next((c for c in cands if c not in used), w0[:2].title())
        used.add(sym)
        out[d] = sym
    return out


def study_entry(name: str, d: Path, files: list[str], kb: int | None, url: str) -> dict:
    title, lede = md_title_and_lede(d)
    has_lean = any(f.endswith(".lean") for f in files)
    if name.startswith("track-"):
        cat = "track"
    elif name.startswith(("expedition-", "stream-")):
        cat = "expedition"
    elif has_lean:
        cat = "lean"
    else:
        cat = "exact"
    short = re.sub(r"^(track|expedition|stream)-(s\d+[a-z]?-)?", "", name)
    short = re.sub(r"-audit\d+r\d*$", "", short)
    return {
        "dir": name,
        "short": pretty_slug(short),
        "title": truncate(clean(title or pretty_slug(name)), 160),
        "lede": truncate(clean(lede or ""), 200),
        "cat": cat,
        "files": len(files),
        "kb": kb,
        "url": url,
    }


def build_studies(ov: PROverlay):
    out = []
    for d in sorted(p for p in (ROOT / "studies").iterdir() if p.is_dir()):
        files = [p for p in d.rglob("*") if p.is_file()]
        e = study_entry(d.name, d, [str(p) for p in files], round(sum(p.stat().st_size for p in files) / 1024),
                        f"{REPO_URL}/tree/{BRANCH}/studies/{d.name}")
        out.append(mark_changed(e, f"studies/{d.name}", ov))
    for key, staged, metas in ov.added("studies"):
        e = study_entry(key.split("/")[1], staged, ov.files_under(key, metas), None, ov.url(key, metas))
        e["pr"] = ov.tag(metas)
        out.append(e)
    out.sort(key=lambda e: e["dir"])
    syms = study_symbols([e["dir"] for e in out])
    for e in out:
        e["symbol"] = syms[e["dir"]]
    return out


def build_packages(all_samples_sink: list[str], ov: PROverlay):
    pkgs = [build_mathlib_entry(all_samples_sink)]
    for d in sorted((ROOT / "packages").iterdir()):
        if d.is_dir():
            pkgs.append(mark_changed(package_entry(d, all_samples_sink), f"packages/{d.name}", ov))
    for key, staged, metas in ov.added("packages"):
        e = package_entry(staged, None, ov.url(key, metas))
        e["pr"] = ov.tag(metas)
        pkgs.append(e)
    return pkgs


PROJECT_TEX = {
    "covering-min-modulus": r"\bigcup_{i=1}^{k}\,(a_i \bmod m_i)=\mathbb{Z},\quad \min_i m_i \overset{?}{=} 43",
    "permutation-sums": r"D_n = n!\sum_{k=0}^{n}\frac{(-1)^k}{k!}",
    "ramanujan": r"\frac{1}{\pi}=\frac{2\sqrt{2}}{9801}\sum_{k=0}^{\infty}\frac{(4k)!\,(1103+26390k)}{(k!)^4\,396^{4k}}",
    "abc": r"a+b=c,\quad \gcd(a,b)=1,\quad c \;\gtrless\; \operatorname{rad}(abc)",
    "mzv": r"\zeta(3)=\sum_{0<i<j}\frac{1}{i\,j^{2}}",
    "real": r"\Big\{x\in[\mathbf a,\mathbf b]\;:\;\sum_{i} c_i\,e^{\langle w_i,x\rangle}=0\Big\}",
    "tensor": r"\operatorname{rank}T=\min\Big\{r : T=\sum_{i=1}^{r}u_i\otimes v_i\otimes w_i\Big\}",
    "erh_tensor": r"\zeta_K(s)=\prod_{\mathfrak p}\big(1-N\mathfrak p^{-s}\big)^{-1}",
    "codetables": r"[n,k,d]_q:\quad d \le n-k+1",
}


def project_entry(d: Path, kind: str, url: str) -> dict:
    title, lede = md_title_and_lede(d)
    t = clean(title or d.name)
    if t.startswith("Foundation-0/"):
        t = d.name
    desc = clean(lede or "")
    if desc.startswith(("From this", "Run ", "Use Python", "Use increasing")):
        desc = ""
    return {
        "dir": d.name,
        "kind": kind,
        "title": t,
        "desc": truncate(desc, 220 if kind == "project" else 160),
        "tex": PROJECT_TEX.get(d.name, ""),
        "url": url,
    }


def build_projects(ov: PROverlay):
    out = []
    for top, kind in (("projects", "project"), ("dec12_engines", "engine")):
        for d in sorted((ROOT / top).iterdir()):
            if d.is_dir():
                out.append(mark_changed(project_entry(d, kind, f"{REPO_URL}/tree/{BRANCH}/{top}/{d.name}"), f"{top}/{d.name}", ov))
        for key, staged, metas in ov.added(top):
            e = project_entry(staged, kind, ov.url(key, metas))
            e["pr"] = ov.tag(metas)
            out.append(e)
    # results/ folders that an open PR adds without a catalogue entry (a catalogue entry makes it a
    # result card instead; see build_results_with_overlay)
    catalogued = {r["slug"] for r in json.loads(read(ROOT / "catalog.json"))["results"]}
    for meta in ov.catalog_prs:
        try:
            catalogued |= {r["slug"] for r in json.loads(read(ov.stage / f"pr-{meta['number']}" / "catalog.json")).get("results", [])}
        except ValueError:
            pass
    for key, staged, metas in ov.added("results"):
        if key.split("/")[1] in catalogued:
            continue
        e = project_entry(staged, "result", ov.url(key, metas))
        e["pr"] = ov.tag(metas)
        out.append(e)
    if (ROOT / "data" / "codetables").is_dir():
        out.append(
            {
                "dir": "codetables",
                "kind": "data",
                "title": "codetables.de census",
                "desc": "Snapshot of open entries in the tables of linear codes over GF(3) to GF(9), with the script to re-run it.",
                "tex": PROJECT_TEX["codetables"],
                "url": f"{REPO_URL}/tree/{BRANCH}/data/codetables",
            }
        )
    return out


def camel_words(s: str) -> str:
    return re.sub(r"(?<=[a-z])(?=[A-Z])|(?<=[A-Z])(?=[A-Z][a-z])", " ", s)


def build_statements(ov: PROverlay):
    """statements_only/: unproved Lean statements (each ends in `:= sorry`). Shown as open targets,
    never counted as theorems."""
    if (ROOT / "statements_only").is_dir():
        d, tag, url = ROOT / "statements_only", None, f"{REPO_URL}/tree/{BRANCH}/statements_only"
    else:
        hit = next(ov.added("statements_only"), None)
        if not hit:
            return None
        key, d, metas = hit
        tag, url = ov.tag(metas), ov.url(key, metas)
        names = [Path(f).stem for f in ov.files_under(key, metas) if f.endswith(".lean")]
    if tag is None:
        names = [p.stem for p in d.glob("*.lean")]
    title, lede = md_title_and_lede(d)
    return {
        "title": clean(title or "statements_only"),
        "lede": truncate(clean(lede or ""), 260),
        "names": sorted(camel_words(n) for n in names),
        "url": url,
        "pr": tag,
    }


# --------------------------------------------------------------------------- the Hall of Records
#
# site/records.json is written by hand from the tracking issues (#173 for Erdős problems and
# records, #54 for the showcase). Each entry names the pull requests that hold its proof, with the
# state each had when the entry was written. At build time every PR not yet recorded as merged is
# looked up again, so a merge or a close shows on the next rebuild without editing the file.

RECORDS = ROOT / "site" / "records.json"
HEADLINERS = ROOT / "headliners"
PR_STATES = ("merged", "open", "closed")
RECORD_KEYS = {
    "records": ("id", "group", "badge", "title", "claim", "text", "evidence", "url", "prs"),
    "showcase": ("title", "tex", "text", "evidence", "url", "prs"),
    "progress": ("n", "text", "url", "prs"),
}


# The homepage's one-screen display: a short, hand-picked list. Each entry names a figure that
# site/js/figures.js draws, so a new figure needs code there before an entry can use it.
FEATURED_MAX = 12
FEATURED_KINDS = ("solved", "refuted", "progress", "record", "theorem")
FEATURED_FIGURES = ("ulam", "cube", "sidon", "squarefree", "powerful", "rado", "ramsey", "cone")
FEATURED_KEYS = ("id", "name", "kind", "figure", "headline", "claim", "breakthrough", "method", "proof", "links")
FEATURED_PROSE = ("headline", "breakthrough", "before", "method", "proof")


def record_prs(rec: dict) -> list[dict]:
    secs = list(RECORD_KEYS) + ["featured"]
    return [p for sec in secs for e in rec.get(sec, []) if isinstance(e, dict) for p in e.get("prs", [])]


def check_featured(entries) -> list[str]:
    """Problems with records.json's "featured" list, one line each."""
    if not isinstance(entries, list) or not entries:
        return ["featured: expected a nonempty list"]
    errs: list[str] = []
    if len(entries) > FEATURED_MAX:
        errs.append(f"featured: {len(entries)} entries; the display holds at most {FEATURED_MAX}")
    ids: set[str] = set()
    for i, e in enumerate(entries):
        where = f"featured[{i}]" + (f" ({e['id']})" if isinstance(e, dict) and e.get("id") else "")
        if not isinstance(e, dict):
            errs.append(f"{where}: not an object")
            continue
        errs += [f"{where}: missing {k}" for k in FEATURED_KEYS if not e.get(k)]
        if e.get("id") in ids:
            errs.append(f"{where}: duplicate id")
        ids.add(e.get("id"))
        if e.get("kind") and e["kind"] not in FEATURED_KINDS:
            errs.append(f"{where}: unknown kind {e['kind']!r}")
        if e.get("figure") and e["figure"] not in FEATURED_FIGURES:
            errs.append(f"{where}: unknown figure {e['figure']!r}")
        if len(str(e.get("name") or "")) > 30:
            errs.append(f"{where}: name longer than 30 characters")
        # a field may hold several paragraphs, split by a blank line, and TeX may not cross one
        errs += [f"{where}: unpaired $ in {k}" for k in FEATURED_PROSE
                 if any(par.count("$") % 2 for par in re.split(r"\n\s*\n", str(e.get(k) or "")))]
        for l in e.get("links") or []:
            u = str(l.get("url") or "") if isinstance(l, dict) else ""
            sub = re.fullmatch(r"[a-z0-9-]+/", u) and (ROOT / "site" / u / "index.html").is_file()
            if not (isinstance(l, dict) and l.get("label") and (u.startswith("https://") or sub)):
                errs.append(f"{where}: a link needs a label and an https URL or a site subpage: {l!r}")
        for p in e.get("prs", []):
            ok = (isinstance(p, dict) and re.fullmatch(r"[\w.-]+/[\w.-]+", str(p.get("repo", "")))
                  and isinstance(p.get("number"), int) and p.get("state") in PR_STATES)
            if not ok:
                errs.append(f"{where}: bad PR reference {p!r}")
    return errs


def check_records(rec: dict) -> list[str]:
    """What is wrong with a parsed records.json, one readable line per problem; empty if nothing."""
    errs: list[str] = []
    groups = rec.get("groups") or {}
    for g, v in groups.items():
        if not (isinstance(v, dict) and v.get("title")):
            errs.append(f"groups.{g}: needs a title")
    ids: set[str] = set()
    for sec, keys in RECORD_KEYS.items():
        entries = rec.get(sec)
        if not isinstance(entries, list) or not entries:
            errs.append(f"{sec}: missing or empty")
            continue
        for i, e in enumerate(entries):
            where = f"{sec}[{i}]" + (f" ({e['id']})" if isinstance(e, dict) and e.get("id") else "")
            if not isinstance(e, dict):
                errs.append(f"{where}: not an object")
                continue
            errs += [f"{where}: missing {k}" for k in keys if not e.get(k)]
            if sec == "records":
                if e.get("group") not in groups:
                    errs.append(f"{where}: unknown group {e.get('group')!r}")
                if e.get("id") in ids:
                    errs.append(f"{where}: duplicate id")
                ids.add(e.get("id"))
                if e.get("was_by") and not e.get("was"):
                    errs.append(f"{where}: was_by without was")
            # prose fields carry inline TeX between $ signs; an odd count would swallow the rest of the text
            errs += [f"{where}: unpaired $ in {k}" for k in ("text", "since") if str(e.get(k) or "").count("$") % 2]
            urls = [e.get("url")] + [l.get("url") for l in e.get("links", [])]
            errs += [f"{where}: link is not https: {u!r}" for u in urls if u and not str(u).startswith("https://")]
            for p in e.get("prs", []):
                ok = (isinstance(p, dict) and re.fullmatch(r"[\w.-]+/[\w.-]+", str(p.get("repo", "")))
                      and isinstance(p.get("number"), int) and p.get("state") in PR_STATES)
                if not ok:
                    errs.append(f"{where}: bad PR reference {p!r}")
    errs += check_featured(rec.get("featured"))
    picks = rec.get("headliners")
    if not isinstance(picks, dict) or set(picks) != {"theorems", "solves"}:
        errs.append("headliners: expected theorem and solve shelves")
    else:
        seen_proofs: set[str] = set()
        for shelf, entries in picks.items():
            if not isinstance(entries, list) or not entries:
                errs.append(f"headliners.{shelf}: expected a nonempty list")
                continue
            for i, pick in enumerate(entries):
                where = f"headliners.{shelf}[{i}]"
                fields = ("title", "tex", "text", "evidence", "url", "problem")
                if not isinstance(pick, dict) or any(
                    not isinstance(pick.get(k), str) or not pick[k].strip() for k in fields
                ):
                    errs.append(f"{where}: needs a title, formula, summary, evidence, and two links")
                    continue
                for k in ("url", "problem"):
                    if not pick[k].startswith("https://"):
                        errs.append(f"{where}: {k} must be https")
                if "writeup" in pick:
                    writeup = pick["writeup"]
                    if not (isinstance(writeup, str) and re.fullmatch(r"[a-z0-9-]+/", writeup)
                            and (ROOT / "site" / writeup / "index.html").is_file()):
                        errs.append(f"{where}: writeup must name an existing site subpage")
                proof_url = pick["url"]
                for kind in ("blob", "tree"):
                    prefix = f"{REPO_URL}/{kind}/{BRANCH}/"
                    if proof_url.startswith(prefix):
                        relative_url = urllib.parse.urlsplit(proof_url[len(prefix):]).path
                        rel = Path(urllib.parse.unquote(relative_url))
                        proof_path = ROOT / rel
                        exists = proof_path.is_file() if kind == "blob" else proof_path.is_dir()
                        if not exists or not proof_path.resolve().is_relative_to(ROOT):
                            errs.append(f"{where}: missing repository proof path {rel}")
                        break
                if pick["url"] in seen_proofs:
                    errs.append(f"{where}: repeated proof link")
                seen_proofs.add(pick["url"])
    return errs


def refresh_record_prs(rec: dict, fetch) -> int:
    """Look up every PR not yet recorded as merged; update its state in place. Returns the number changed.

    `fetch(url)` returns the GitHub API's JSON for one pull request. A failed lookup keeps the
    recorded state, so an API outage never turns a PR into something it is not.
    """
    todo = sorted({(p["repo"], p["number"]) for p in record_prs(rec) if p["state"] != "merged"})

    def one(key):
        repo, n = key
        try:
            pr = fetch(f"{API}/repos/{repo}/pulls/{n}")
        except Exception as e:
            print(f"warning: could not read {repo}#{n} ({e}); keeping its recorded state", file=sys.stderr)
            return key, None
        return key, "merged" if pr.get("merged_at") else ("closed" if pr.get("state") == "closed" else "open")

    with ThreadPoolExecutor(max_workers=8) as ex:
        found = {k: st for k, st in ex.map(one, todo) if st}
    changed = 0
    for p in record_prs(rec):
        st = found.get((p["repo"], p["number"]))
        if st and st != p["state"]:
            p["state"] = st
            changed += 1
    return changed


def add_opted_in_headliners(rec: dict) -> None:
    """Read deliberately selected cards from this checkout, never from the open-PR overlay."""
    paths = []
    for shelf in ("theorems", "solves"):
        folder = HEADLINERS / shelf
        if folder.is_symlink() or HEADLINERS.is_symlink():
            raise SystemExit(f"{folder}: headliner directories must not be symlinks")
        paths.extend((shelf, card) for card in sorted(folder.glob("*.json")))
    if not paths:
        return
    seen_ids: set[str] = set()
    for shelf, path in paths:
        try:
            if path.is_symlink() or not path.is_file():
                raise ValueError("expected a regular JSON file")
            if not re.fullmatch(r"[a-z0-9]+(?:-[a-z0-9]+)*", path.stem):
                raise ValueError("filename must be a lowercase hyphenated result ID")
            if path.stem in seen_ids:
                raise ValueError("duplicate result ID across shelves")
            seen_ids.add(path.stem)
            if path.stat().st_size > 16_384:
                raise ValueError("card exceeds 16 KiB")
            card = json.loads(path.read_text(encoding="utf-8"))
            required = {"title", "tex", "text", "evidence", "proof", "problem"}
            if not isinstance(card, dict) or not required <= card.keys() or card.keys() - required - {"writeup"}:
                raise ValueError("expected title, tex, text, evidence, proof, problem, and optional writeup")
            if any(not isinstance(v, str) or not v.strip() for v in card.values()):
                raise ValueError("card fields must be nonempty strings")
            source = urllib.parse.urlsplit(card["problem"])
            if source.scheme != "https" or not source.hostname or source.username is not None:
                raise ValueError("problem must be a public HTTPS source URL")
            proof = card.pop("proof")
            rel = Path(proof)
            if (rel.is_absolute() or ".." in rel.parts or rel.as_posix() != proof
                    or not rel.parts or rel.parts[0] not in {"studies", "results", "packages", "projects", "certs", "docs", "lean"}
                    or not (ROOT / rel).is_file() or not (ROOT / rel).resolve().is_relative_to(ROOT)):
                raise ValueError("proof must be an existing repository file in this checkout")
            card["url"] = f"{REPO_URL}/blob/{BRANCH}/" + urllib.parse.quote(proof, safe="/")
            rec["headliners"][shelf].append(card)
        except (OSError, ValueError) as e:
            raise SystemExit(f"{path.relative_to(HEADLINERS.parent)}: {e}") from e


def build_records(online: bool, fetch=None) -> dict:
    if not RECORDS.is_file():
        raise SystemExit("site/records.json is required for the homepage")
    rec = json.loads(RECORDS.read_text(encoding="utf-8"))
    errs = check_records(rec)
    if errs:
        raise SystemExit("site/records.json has problems:\n  " + "\n  ".join(errs))
    add_opted_in_headliners(rec)
    errs = check_records(rec)
    if errs:
        raise SystemExit("Showcase has problems:\n  " + "\n  ".join(errs))
    if online:
        n = refresh_record_prs(rec, fetch or _api)
        print(f"records: {len(record_prs(rec))} PR references, {n} changed state since the file was written")
    return rec


def build_results_with_overlay(ov: PROverlay):
    results = build_results()
    have = {r["slug"] for r in results}
    for meta in ov.catalog_prs:
        try:
            cat = json.loads(read(ov.stage / f"pr-{meta['number']}" / "catalog.json"))
        except ValueError:
            continue
        for r in cat.get("results", []):
            if r["slug"] in have:
                continue
            have.add(r["slug"])
            results.append(
                {
                    "slug": r["slug"],
                    "title": r["title"],
                    "cls": CLASS_KEYS.get(r.get("classification", ""), "other"),
                    "area": r.get("area", ""),
                    "source": r.get("source", ""),
                    "source_url": r.get("source_url", ""),
                    "date": r.get("date", ""),
                    "decl": r.get("our_decl", ""),
                    "mode": r.get("mode", ""),
                    "paper": False,
                    "depth": (r.get("assessment") or {}).get("depth", ""),
                    "url": meta["url"],
                    "pr": ov.tag([meta]),
                }
            )
    return results


def build_mathlib_entry(all_samples_sink: list[str]) -> dict:
    files, lines, thms, samples = lean_stats(ROOT / "lean")
    all_samples_sink.extend(samples)
    return {
        "dir": "lean",
        "name": "Math0 · Mathlib",
        "desc": "The main Lean 4 project, pinned to Mathlib and google-deepmind/formal-conjectures. "
        "Every catalogued result is a theorem here, checked against a frozen statement, using no "
        "axioms beyond propext, Classical.choice and Quot.sound.",
        "theorems": thms,
        "lines": lines,
        "files": len(files),
        "sample": max(samples, key=score_thm) if samples else "",
        "url": f"{REPO_URL}/tree/{BRANCH}/lean",
    }


def git_info():
    sha = os.environ.get("GITHUB_SHA", "")
    if not sha:
        try:
            sha = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
        except (OSError, subprocess.CalledProcessError):
            sha = ""
    return sha


# --------------------------------------------------------------------------- the Repo page
#
# site/repo/ is a working view for contributors and maintainers: the review queue with each PR's
# next step, the reviewers' own summaries, CI at the head commit, what merged lately, and which
# folders on main have no CI job or checksum manifest. It reads site/repo.json, written here.


def recent_merges(days: int = 14) -> list[dict]:
    cutoff = (dt.datetime.now(dt.timezone.utc) - dt.timedelta(days=days)).strftime("%Y-%m-%dT%H:%M:%SZ")
    out = []
    for page in range(1, 6):
        batch = _api(f"{API}/repos/{OWNER_REPO}/pulls?state=closed&sort=updated&direction=desc&per_page=100&page={page}")
        for pr in batch:
            if pr.get("merged_at") and pr["merged_at"] >= cutoff:
                out.append({"number": pr["number"], "title": pr["title"], "url": pr["html_url"],
                            "author": (pr.get("user") or {}).get("login", ""), "merged": pr["merged_at"][:16].replace("T", " ")})
        if len(batch) < 100 or (batch and (batch[-1].get("updated_at") or "") < cutoff):
            break
    out.sort(key=lambda x: x["merged"], reverse=True)
    return out


def folder_coverage() -> list[dict]:
    """Every folder on main that holds work, and whether CI runs it and its files are pinned by hash."""
    wf = ROOT / ".github" / "workflows"
    wf_text = {p.name: read(p) for p in sorted(wf.glob("*.y*ml"))} if wf.is_dir() else {}
    out = []
    for top in ("studies", "projects", "packages", "dec12_engines"):
        base = ROOT / top
        if not base.is_dir():
            continue
        for d in sorted(x for x in base.iterdir() if x.is_dir()):
            rel = f"{top}/{d.name}"
            jobs = [n for n, t in wf_text.items() if rel in t]
            files = [f for f in d.rglob("*") if f.is_file() and ".lake" not in f.parts]
            out.append({
                "path": rel,
                "ci": jobs,
                "sums": any(f.name.upper().startswith("SHA256SUMS") or f.suffix == ".sha256" for f in files),
                "readme": (d / "README.md").exists(),
                "lean": any(f.suffix == ".lean" for f in files),
                "files": len(files),
                "url": f"{REPO_URL}/tree/{BRANCH}/{rel}",
            })
    return out


def build_repo_data(ov: PROverlay, data: dict, merged: list[dict]) -> dict:
    prs = []
    for m in ov.prs:
        rv = dict(m.get("review") or {})
        rv.pop("_live", None)
        rv.pop("_findings", None)
        rv.pop("change_blockers", None)
        rv.pop("last_change_request", None)
        prs.append({k: m.get(k) for k in (
            "number", "title", "url", "draft", "author", "created", "updated", "labels", "requested",
            "adds", "changes", "other", "kind", "checks", "status", "next", "depends", "size", "mergeable",
            "ci", "has_lean", "polish")} | {"review": rv})
    people: dict[str, dict] = {}

    def person(login):
        return people.setdefault(login, {"login": login, "open_prs": 0, "merged_14d": 0, "reviewing": 0,
                                         "approved": 0, "changes": 0, "stale": 0})
    for p in prs:
        if p["author"]:
            person(p["author"])["open_prs"] += 1
        for r in p["review"].get("people", []):
            q = person(r["login"])
            q["reviewing"] += 1
            q["approved"] += r["verdict"] == "approved"
            q["changes"] += r["verdict"] == "changes"
            q["stale"] += r["verdict"] != "dismissed" and not r["at_head"]
    for mg in merged:
        if mg["author"]:
            person(mg["author"])["merged_14d"] += 1
    queue: dict[str, int] = {}
    for p in prs:
        queue[p["next"]] = queue.get(p["next"], 0) + 1
    return {
        "generated": data["generated"],
        "commit": data["commit"],
        "repo": REPO_URL,
        "queue": queue,
        "prs": prs,
        "merged": merged,
        "people": sorted(people.values(), key=lambda x: (-(x["open_prs"] + x["reviewing"] + x["merged_14d"]), x["login"])),
        "coverage": folder_coverage(),
        "stats": data["stats"],
    }


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--no-prs", action="store_true", help="skip the GitHub API; show only the checked-out tree")
    args = ap.parse_args()

    merged_recent: list[dict] = []
    online = not args.no_prs and os.environ.get("SITE_SKIP_PRS") != "1"
    with tempfile.TemporaryDirectory(prefix="math0-site-") as tmp:
        ov: PROverlay = NoOverlay()
        if online:
            try:
                ov = PROverlay(Path(tmp))
                ov.load()
                try:
                    merged_recent = recent_merges()
                except Exception as e:
                    print(f"warning: could not read recent merges ({e})", file=sys.stderr)
                print(f"open PRs: {len(ov.prs)}; new folders: {len(ov.new)}; changed folders: {len(ov.changed)}")
            except Exception as e:
                print(f"warning: could not read open PRs ({e}); building from the tree only", file=sys.stderr)
                ov = NoOverlay()

        samples: list[str] = []
        results = build_results_with_overlay(ov)
        packages = build_packages(samples, ov)
        certs = build_certs(ov)
        studies = build_studies(ov)
        projects = build_projects(ov)
        statements = build_statements(ov)
    records = build_records(online)

    # repository-wide Lean totals for the merged tree (statements_only/ is excluded: it holds sorry)
    files, lines, thms, all_samples = lean_stats(ROOT)
    py_files = sum(1 for p in ROOT.rglob("*.py") if ".git" not in p.parts)

    rng = random.Random(153)
    pool = sorted(set(all_samples), key=lambda s: hashlib.sha1(s.encode()).hexdigest())
    pool = [s for s in pool if score_thm(s) >= 6]
    marquee = rng.sample(pool, min(120, len(pool)))

    merged = [r for r in results if "pr" not in r]
    cls_counts = {k: sum(r["cls"] == k for r in merged) for k in ["new", "first", "independent", "misformal"]}
    fams = [f for d in certs for f in d["families"]]
    stats = {
        "results": len(merged),
        **cls_counts,
        "papers": sum(r["paper"] for r in merged),
        "theorems": thms,
        "lean_files": len(files),
        "lean_lines": lines,
        "py_files": py_files,
        "packages": sum("pr" not in p for p in packages),
        "studies": sum("pr" not in s for s in studies),
        "cert_domains": len(certs),
        "cert_families": sum("pr" not in f for f in fams),
        "cert_records": sum(f["records"] for f in fams if "pr" not in f),
    }
    review = {
        "prs": len(ov.prs),
        "results": len(results) - len(merged),
        "packages": sum("pr" in p for p in packages),
        "studies": sum("pr" in s for s in studies),
        "projects": sum("pr" in p for p in projects),
        "cert_families": sum("pr" in f for f in fams),
        "statements": len(statements["names"]) if statements and statements["pr"] else 0,
        "reviewed": sum(bool(m.get("review") and m["review"]["reviewers"]) for m in ov.prs),
        "final_fixes": sum(m.get("status") == "final fixes" for m in ov.prs),
    }
    # public page: what each PR adds and three yes/no checks. Review text stays on the Repo page.
    prs = [{k: m.get(k) for k in ("number", "title", "url", "draft", "updated", "adds", "changes", "other",
                                  "kind", "checks", "status")} for m in ov.prs]
    data = {
        "generated": dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%d %H:%M UTC"),
        "commit": git_info(),
        "repo": REPO_URL,
        "branch": BRANCH,
        "stats": stats,
        "review": review,
        "prs": prs,
        "results": results,
        "packages": packages,
        "certs": certs,
        "studies": studies,
        "projects": projects,
        "statements": statements,
        "records": records,
        "theorems": marquee,
    }
    OUT.parent.mkdir(parents=True, exist_ok=True)
    OUT.write_text(json.dumps(data, ensure_ascii=False, separators=(",", ":")), encoding="utf-8")
    repo = build_repo_data(ov, data, merged_recent)
    REPO_OUT.write_text(json.dumps(repo, ensure_ascii=False, separators=(",", ":")), encoding="utf-8")
    print(f"wrote {REPO_OUT.relative_to(ROOT)} ({REPO_OUT.stat().st_size // 1024} KiB)")
    print(f"wrote {OUT.relative_to(ROOT)} ({OUT.stat().st_size // 1024} KiB)")
    print(json.dumps({"stats": stats, "in_review": review}, indent=1))
    return 0


if __name__ == "__main__":
    sys.exit(main())
