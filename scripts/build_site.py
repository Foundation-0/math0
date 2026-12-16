#!/usr/bin/env python3
"""Build site/data.json for the GitHub Pages showcase.

Reads catalog.json, packages/, certs/, studies/, projects/, dec12_engines/ and
statements_only/, plus the folders that open pull requests add (tagged "in review") and each
open PR's code-review status, and writes a single JSON file the static page in site/ renders from.

Usage (from the repository root):

    python scripts/build_site.py            # writes site/data.json (reads open PRs via the GitHub API)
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
    r"before merge|holds? (?:the|this) (?:pr|merge))\b", re.I)
WEAK_HOLD = re.compile(
    r"\b(?:needs?|missing|no ci|no workflow|does not|do not|cannot|fails?|never defined|overstat\w*|"
    r"contradicts?|redistribution|absent)\b", re.I)
RESOLVED = re.compile(
    r"\b(?:fixed|addressed|resolved|in good shape|checks? out|in place|is done|are done)\b", re.I)
CONFIRMS = re.compile(
    r"\b(?:pass(?:es|ed)?|checks? out|reproduc\w*|regenerat\w*|match(?:es|ed)?|green|verif(?:y|ies|ied)|"
    r"correct|clean|byte for byte|byte-identical|bit-identical|re-?deriv\w*|confirm\w*|sound|honest|ready|"
    r"recomput\w*|fixed|addressed|in place|good shape|is done|zero failures)\b", re.I)
NOT_A_FINDING = re.compile(r"^(?:please|github rejects|treat this|with |once |if )|\b(?:would|should|could)\b", re.I)
SAYS_CHANGES = re.compile(r"verdict:?\s*\**\s*(?:request(?:ed)? changes|changes requested)", re.I)


def _sentences(body: str) -> list[str]:
    lines = [ln for ln in body.splitlines() if not ln.lstrip().startswith(">")]  # drop quoted footers
    txt = clean("\n".join(lines))
    txt = re.sub(r"\s+", " ", txt)
    # split after . ! ? when followed by a capital, digit or quote; keep decimals and "e.g." intact
    parts = re.split(r"(?<=[.!?])\s+(?=[A-Z0-9“\"(])", txt)
    return [p.strip() for p in parts if p.strip()]


def summarize_review(body: str) -> tuple[str, str]:
    """(what checks out, what holds the PR) as the reviewer's own sentences."""
    sents = []
    for st in _sentences(body):
        st2 = re.sub(r"^.*?—\s*\**changes requested\**\.?\s*", "", st, flags=re.I) if "—" in st else st
        if not st2 or REVIEW_HEADER.match(st2) or re.fullmatch(r"[\w\s`—-]*changes requested\.?", st2, re.I):
            continue
        sents.append(st2)
    checked, held = "", ""

    def is_hold(st: str, strong: bool) -> bool:
        if (STRONG_HOLD if strong else WEAK_HOLD).search(st) is None:
            return False
        # "the earlier blocker is fixed" reports progress, not a hold, unless it says something is still open
        return not RESOLVED.search(st) or re.search(r"\b(?:still|remain\w*)\b", st, re.I) is not None

    hold_i = next((i for i, st in enumerate(sents) if is_hold(st, True)), None)
    if hold_i is None:
        hold_i = next((i for i, st in enumerate(sents) if is_hold(st, False)), None)
    good = [st for i, st in enumerate(sents)
            if i != hold_i and not NOT_A_FINDING.search(st) and CONFIRMS.search(st)
            and not re.search(r"\b(?:did not|does not|not finish|no automated)\b", st, re.I)
            and (RESOLVED.search(st) or not (STRONG_HOLD.search(st) or WEAK_HOLD.search(st)))]
    if good:
        checked = good[0]
        if len(checked) < 70 and len(good) > 1:
            checked += " " + good[1]
    if hold_i is not None:
        held = sents[hold_i]
        if len(held) < 80 and hold_i + 1 < len(sents):  # "One blocker remains." -> add what it is
            held += " " + sents[hold_i + 1]
    return truncate(checked, 260), truncate(held, 300)


def review_status(reviews: list[dict], head_sha: str, pr_url: str) -> dict:
    """Latest review per reviewer (bots and dismissed reviews left out) -> verdict counts and summary."""
    latest: dict[str, dict] = {}
    for r in sorted(reviews, key=lambda r: r.get("submitted_at") or ""):
        user = (r.get("user") or {})
        if user.get("type") == "Bot" or user.get("login", "").endswith("[bot]"):
            continue
        if r.get("state") == "PENDING":
            continue
        if r.get("state") == "COMMENTED" and not (r.get("body") or "").strip():
            continue  # bare inline-comment wrappers say nothing about the verdict
        latest[user.get("login", "?")] = r
    live = [r for r in latest.values() if r.get("state") != "DISMISSED"]

    def verdict(r):
        st = r.get("state")
        if st == "COMMENTED" and SAYS_CHANGES.search(r.get("body") or ""):
            return "CHANGES_REQUESTED"
        return st

    counts = {"approved": 0, "changes": 0, "commented": 0}
    for r in live:
        v = verdict(r)
        counts["approved" if v == "APPROVED" else "changes" if v == "CHANGES_REQUESTED" else "commented"] += 1
    if not live:
        return {"state": "none", "reviewers": 0, **counts, "checked": "", "held": "", "at_head": False,
                "date": "", "url": pr_url}
    # summarise the most recent substantive review, preferring one that looked at the current head
    pick = max(live, key=lambda r: (r.get("commit_id") == head_sha, verdict(r) == "CHANGES_REQUESTED",
                                    r.get("submitted_at") or ""))
    checked, held = summarize_review(pick.get("body") or "")
    if not checked:  # the picked review only lists problems: take what another reviewer confirmed
        for r in sorted(live, key=lambda r: r.get("submitted_at") or "", reverse=True):
            checked = summarize_review(r.get("body") or "")[0]
            if checked:
                break
    state = "changes" if counts["changes"] else "approved" if counts["approved"] else "commented"
    return {
        "state": state,
        "reviewers": len(live),
        **counts,
        "checked": checked,
        "held": held if state == "changes" else "",
        "at_head": pick.get("commit_id") == head_sha,
        "date": (pick.get("submitted_at") or "")[:10],
        "url": pick.get("html_url") or pr_url,
    }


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
                meta["review"] = review_status(reviews, meta["sha"], meta["url"])
            except Exception as e:  # reviews are a nicety; the page still builds without them
                print(f"  warning: reviews for #{n}: {e}", file=sys.stderr)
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
            self.prs.append(meta)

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
        m = metas[0]
        return f"https://github.com/{m['head_repo']}/tree/{m['head_ref']}/{key}"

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


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--no-prs", action="store_true", help="skip the GitHub API; show only the checked-out tree")
    args = ap.parse_args()

    with tempfile.TemporaryDirectory(prefix="math0-site-") as tmp:
        ov: PROverlay = NoOverlay()
        if not args.no_prs and os.environ.get("SITE_SKIP_PRS") != "1":
            try:
                ov = PROverlay(Path(tmp))
                ov.load()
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
        "changes_requested": sum((m.get("review") or {}).get("state") == "changes" for m in ov.prs),
    }
    prs = [{**{k: m[k] for k in ("number", "title", "url", "draft", "updated", "adds", "changes", "other")},
            "review": m.get("review")} for m in ov.prs]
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
        "theorems": marquee,
    }
    OUT.parent.mkdir(parents=True, exist_ok=True)
    OUT.write_text(json.dumps(data, ensure_ascii=False, separators=(",", ":")), encoding="utf-8")
    print(f"wrote {OUT.relative_to(ROOT)} ({OUT.stat().st_size // 1024} KiB)")
    print(json.dumps({"stats": stats, "in_review": review}, indent=1))
    return 0


if __name__ == "__main__":
    sys.exit(main())
