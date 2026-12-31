#!/usr/bin/env python3
"""Build the blog pages of the site from the Markdown posts in content/blog/.

Writes <out>/index.html, <out>/<slug>/index.html and <out>/posts.json. INDEX.md is an editorial
note and is never read. Every problem found in the posts is listed and nothing is written.

A figure is a block of its own in the body of a post, where the text needs it:

    :::figure 2 split-class where=opposite s=3
    alt: >-
      What the drawing shows, in words, for a reader who cannot see it.

    caption: >-
      One line of Markdown, with $maths$ and links.
    :::

2 is its number: figures are numbered 1, 2, 3 in the order they stand. split-class is the script
site/js/heroes/split-class.js, which draws it. The settings that follow are the first values of its
controls, and may be left out. The text refers to it as [Figure 2](#figure-2), at least once.

Usage (from the repository root):

    pip install -r scripts/requirements-site.txt
    python scripts/build_blog.py                      # content/blog -> site/blog
    python scripts/build_blog.py --src DIR --out DIR
"""
from __future__ import annotations

import argparse
import datetime as dt
import html
import json
import math
import re
import sys
from pathlib import Path
from string import Template

try:
    import yaml
    from markdown_it import MarkdownIt
    from mdit_py_plugins.dollarmath import dollarmath_plugin
except ImportError:
    sys.exit("build_blog: missing packages; run: python -m pip install -r scripts/requirements-site.txt")

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "content" / "blog"
OUT = ROOT / "site" / "blog"
TEMPLATES = Path(__file__).resolve().parent / "blog_templates"
HEROES = ROOT / "site" / "js" / "heroes"   # one script per figure; site/js/heroes.js is the frame
BASE = "https://foundation-0.github.io/math0/"
SOURCE_URL = "https://github.com/Foundation-0/math0/blob/main/content/blog/"

KEYS = ("title", "slug", "date", "category", "tags", "summary", "status")
OLD_KEYS = ("hero",)   # the figure a post used to open on: still checked, no longer drawn
HERO_KEYS = ("figure", "alt", "caption")
FIGURE_KEYS = ("alt", "caption")
FIGURE_HEAD = re.compile(r":::figure[ \t]+(\d+)[ \t]+(\S+)((?:[ \t]+\S+)*)[ \t]*")
FIGURE_SETTING = re.compile(r"([A-Za-z]\w*)=([^\s=]+)")
FIGURE_BLOCK = re.compile(r"^:::figure\b.*?^:::[ \t]*$", re.M | re.S)
STATUSES = ("draft", "published")
RESERVED = frozenset(("index", "posts", "blog", "assets", "css", "js", "feed", "tags"))
SLUG_RE = re.compile(r"[a-z0-9]+(?:-[a-z0-9]+)*")
NEVER_PUBLISH = "index.md"
MONTHS = ("January", "February", "March", "April", "May", "June", "July", "August",
          "September", "October", "November", "December")
FAMILIES = ("new", "first", "independent")   # curve families of M0G.sigil (site/js/geometry.js)
DRAFT_TAG = '<span class="draft-tag">draft</span>'
SCENES = (1, 3, 4, 2)   # the background world a post opens in (site/js/background.js)
POST_LINK = re.compile(r"([\w-]+\.md)(?:#([\w-]+))?")   # another post, by its file name, as it works on GitHub
POST_MARK = "\ue001"
PIPE = "\ue000"   # stands in for "|" inside maths, so that it cannot split a table cell
MATH_SPAN = re.compile(r"(`+).*?\1|\\.|\$\$(?:\\.|[^$\\])+\$\$|\$(?:\\.|[^$\\])+\$")
FENCE = re.compile(r" {0,3}(`{3,}|~{3,})")
LEAKS = ("$", "**", "__", "`", "](")


class BuildError(Exception):
    def __init__(self, problems: list[str]):
        super().__init__("\n".join(problems))
        self.problems = problems


# --------------------------------------------------------------------------- frontmatter

class UniqueLoader(yaml.SafeLoader):
    """SafeLoader that refuses a repeated key instead of keeping the last one."""

    def construct_mapping(self, node, deep=False):
        keys = [k.value for k, _ in node.value]
        repeated = sorted({k for k in keys if keys.count(k) > 1})
        if repeated:
            raise yaml.YAMLError(f"repeated key {', '.join(repeated)}")
        return super().construct_mapping(node, deep)


def split_frontmatter(text: str) -> tuple[dict | None, str, str]:
    """(metadata, body, problem)."""
    m = re.match(r"---\n(.*?)\n---[ \t]*(?:\n|\Z)", text, flags=re.S)
    if not m:
        return None, "", "no frontmatter block"
    try:
        meta = yaml.load(m.group(1), Loader=UniqueLoader)
    except (yaml.YAMLError, ValueError) as e:
        return None, "", "frontmatter is not valid YAML: " + " ".join(str(e).split())
    if not isinstance(meta, dict):
        return None, "", "frontmatter is not a mapping"
    return meta, text[m.end():], ""


def parse_date(value) -> dt.date | None:
    if type(value) is dt.date:
        return value
    if isinstance(value, str) and re.fullmatch(r"\d{4}-\d{2}-\d{2}", value):
        try:
            return dt.date.fromisoformat(value)
        except ValueError:
            return None
    return None


def check_module(name: str) -> list[str]:
    """The script of a figure must be there and must draw a figure of that name."""
    path = HEROES / f"{name}.js"
    if not (SLUG_RE.fullmatch(name) and path.is_file()):
        return [f"no figure {name!r}: add site/js/heroes/{name}.js"]
    if f'M0H.figure("{name}"' not in path.read_text(encoding="utf-8"):
        return [f"site/js/heroes/{name}.js does not call M0H.figure({name!r}, ...)"]
    return []


def check_hero(hero) -> list[str]:
    if not isinstance(hero, dict) or sorted(map(str, hero)) != sorted(HERO_KEYS):
        return [f"hero must hold exactly {', '.join(HERO_KEYS)}"]
    problems = [f"hero {k} must be non-empty text" for k in HERO_KEYS if not (isinstance(hero[k], str) and hero[k].strip())]
    if not problems:
        problems += check_module(hero["figure"])
        problems += [f"hero caption: {p}" for p in check_line(hero["caption"])]
    return problems


def check_meta(meta: dict, body: str) -> list[str]:
    problems = [f"missing key {k}" for k in KEYS if k not in meta]
    problems += [f"unknown key {k}" for k in sorted(map(str, meta)) if k not in KEYS + OLD_KEYS]
    for k in ("title", "summary"):
        if k in meta and not (isinstance(meta[k], str) and meta[k].strip()):
            problems.append(f"{k} must be non-empty text")
    for k in ("slug", "category"):
        if k in meta and not (isinstance(meta[k], str) and SLUG_RE.fullmatch(meta[k])):
            problems.append(f"bad {k} {meta[k]!r}: use lowercase letters, digits and hyphens")
    if meta.get("slug") in RESERVED if isinstance(meta.get("slug"), str) else False:
        problems.append(f"reserved slug {meta['slug']!r}")
    if "date" in meta and parse_date(meta["date"]) is None:
        problems.append(f"bad date {str(meta['date'])!r}: use YYYY-MM-DD")
    tags = meta.get("tags")
    if "tags" in meta and not (isinstance(tags, list) and tags and all(isinstance(t, str) and t.strip() for t in tags)):
        problems.append("tags must be a non-empty list of text")
    if "status" in meta and meta["status"] not in STATUSES:
        problems.append(f"unknown status {meta['status']!r}: allowed are {', '.join(STATUSES)}")
    if "hero" in meta:
        problems += check_hero(meta["hero"])
    if not body.strip():
        problems.append("empty body")
    return problems


# --------------------------------------------------------------------------- markdown

def esc(s: str) -> str:
    return html.escape(s, quote=True)


def display(s: str) -> str:
    """Title or summary for display: escaped, with N^2 set as a superscript."""
    return re.sub(r"\^(\d+)", r"<sup>\1</sup>", esc(s))


def restore(s: str) -> str:
    return s.replace(PIPE, "|")


def protect_pipes(body: str) -> str:
    """Hide the pipes inside maths from the table parser, leaving code alone."""
    def hide(m: re.Match) -> str:
        return m.group(0).replace("|", PIPE) if m.group(0).startswith("$") else m.group(0)

    lines, fence = [], ""
    for line in body.split("\n"):
        m = FENCE.match(line)
        if fence:
            if m and m.group(1).startswith(fence) and not line[m.end():].strip():
                fence = ""
        elif m:
            fence = m.group(1)
        elif not line.startswith("    "):
            line = MATH_SPAN.sub(hide, line)
        lines.append(line)
    return "\n".join(lines)


def tex_html(tex: str, tag: str, block: bool) -> str:
    tex = esc(restore(tex))
    return f'<{tag} class="tex{" block" if block else ""}" data-tex="{tex}">{tex}</{tag}>'


def figure_rule(state, start: int, end: int, silent: bool) -> bool:
    """A block from a line that begins with ::: to the next line that is only :::."""
    def text(n: int) -> str:
        return state.src[state.bMarks[n] + state.tShift[n]:state.eMarks[n]]

    if state.is_code_block(start) or not text(start).startswith(":::"):
        return False
    if silent:
        return True
    last = next((n for n in range(start + 1, end) if text(n).rstrip() == ":::"), None)
    tok = state.push("figure", "figure", 0)
    tok.info, tok.map = text(start).rstrip(), [start, end if last is None else last + 1]
    tok.content = state.getLines(start + 1, end if last is None else last, state.blkIndent, False)
    tok.meta = {"closed": last is not None, "alone": state.level == 0}
    state.line = tok.map[1]
    return True


def markdown() -> MarkdownIt:
    md = MarkdownIt("commonmark", {"html": False}).enable("table")
    md.block.ruler.before("fence", "figure", figure_rule, {"alt": ["paragraph", "reference", "blockquote", "list"]})
    md.use(dollarmath_plugin, allow_labels=False, allow_space=False, allow_digits=True, double_inline=True)
    md.core.ruler.disable("text_join")   # keeps \$ and friends apart from leaked markers
    md.add_render_rule("text_special", lambda self, toks, i, opts, env: esc(toks[i].content))
    md.add_render_rule("math_inline", lambda self, toks, i, opts, env: tex_html(toks[i].content, "span", False))
    md.add_render_rule("math_inline_double", lambda self, toks, i, opts, env: tex_html(toks[i].content, "span", True))
    md.add_render_rule("math_block", lambda self, toks, i, opts, env: tex_html(toks[i].content, "div", True) + "\n")
    return md


def plain(inline) -> str:
    """The readable text of an inline token."""
    kinds = ("text", "text_special", "code_inline", "math_inline", "math_inline_double")
    parts = [" " if c.type in ("softbreak", "hardbreak") else c.content if c.type in kinds else ""
             for c in inline.children or []]
    return " ".join(restore("".join(parts)).split())


def heading_id(text: str, used: set[str]) -> str:
    base = re.sub(r"[^a-z0-9]+", "-", text.lower()).strip("-") or "section"
    ident, n = base, 2
    while ident in used:
        ident, n = f"{base}-{n}", n + 1
    used.add(ident)
    return ident


def cell_count(line: str) -> int:
    s = re.sub(r"^[\s>]*", "", line).rstrip()
    s = s[1:] if s.startswith("|") else s
    s = s[:-1] if re.search(r"(?<!\\)\|$", s) else s
    return len(re.split(r"(?<!\\)\|", s))


def check_table(lines: list[str], first: int) -> list[str]:
    """Every row must have as many cells as the header; the parser would pad or cut it silently."""
    want = cell_count(lines[0])
    return [f"body line {first + i + 1}: table row has {cell_count(ln)} cells, the header has {want}"
            for i, ln in enumerate(lines) if ln.strip() and cell_count(ln) != want]


def check_inline(tok, anchors: list[str]) -> list[str]:
    problems = []
    for c in tok.children or []:
        if c.type in ("link_open", "image"):
            url = restore(str(c.attrGet("href" if c.type == "link_open" else "src") or ""))
            if url.startswith("#"):
                anchors.append(url[1:])
            elif POST_LINK.fullmatch(url) and c.type == "link_open":   # link_posts fills in the address
                c.attrSet("href", f"{POST_MARK}{url}{POST_MARK}")
            elif not url.startswith("https://"):
                problems.append(f"link must be https or an in-page anchor: {url!r}")
            elif c.type == "link_open":
                c.attrSet("rel", "noopener")
        elif c.type == "text":
            problems += [f"stray {mark!r} in text: {restore(c.content)[:60]!r}" for mark in LEAKS if mark in c.content]
            if c.content.startswith("|"):
                problems.append(f"table did not parse: {restore(c.content)[:60]!r}")
    return problems


def check_line(text: str) -> list[str]:
    """The problems of a caption, which is one line of Markdown."""
    return check_inline(markdown().parseInline(" ".join(protect_pipes(text).split()))[0], [])


def read_figure(tok, number: int) -> tuple[dict | None, list[str]]:
    """({number, visual, params, alt, caption}, problems) of a figure block; number is the one it must have."""
    where = f"body line {tok.map[0] + 1}"
    head = FIGURE_HEAD.fullmatch(tok.info)
    if not head:
        return None, [f"{where}: {tok.info!r} must read :::figure NUMBER NAME, then any settings as key=value"]
    if not tok.meta["closed"]:
        return None, [f"{where}: the figure has no closing ::: line"]
    problems = [] if tok.meta["alone"] else [f"{where}: a figure cannot stand inside a list or a quotation"]
    if int(head.group(1)) != number:
        problems.append(f"{where}: this is figure {number} of the post, not {head.group(1)}")
    name, params = head.group(2), {}
    problems += [f"{where}: {p}" for p in check_module(name)]
    for item in head.group(3).split():
        m = FIGURE_SETTING.fullmatch(item)
        if not m or m.group(1) in params:
            problems.append(f"{where}: bad or repeated setting {item!r}: use key=value")
        else:
            params[m.group(1)] = m.group(2)
    try:
        text = yaml.load(tok.content, Loader=UniqueLoader)
    except (yaml.YAMLError, ValueError) as e:
        return None, problems + [f"{where}: alt and caption are not valid YAML: " + " ".join(str(e).split())]
    if not isinstance(text, dict) or sorted(map(str, text)) != sorted(FIGURE_KEYS):
        return None, problems + [f"{where}: a figure must hold exactly {', '.join(FIGURE_KEYS)}"]
    problems += [f"{where}: {k} must be non-empty text" for k in FIGURE_KEYS if not (isinstance(text[k], str) and text[k].strip())]
    if problems:
        return None, problems
    alt = " ".join(restore(text["alt"]).split())
    if "$" in alt:
        return None, [f"{where}: alt is read aloud as it stands, so it cannot hold $maths$"]
    return {"number": number, "visual": name, "params": params, "alt": alt, "caption": " ".join(text["caption"].split())}, []


def figure_html(fig: dict, caption: str) -> str:
    """js/heroes.js fills the canvas, the line under it and the row of controls."""
    n, params = fig["number"], json.dumps(fig["params"], ensure_ascii=False)
    return f"""<figure class="blog-inline-figure inline-interactive-figure" id="figure-{n}" data-visual="{esc(fig["visual"])}" data-params="{esc(params)}">
<div class="fig-frame"><canvas width="1" height="1" role="img" aria-label="{esc(fig["alt"])}"></canvas></div>
<p class="fig-read"></p>
<div class="fig-bar" role="group" aria-label="Controls of figure {n}"></div>
<figcaption><a class="fig-num" href="#figure-{n}">Figure {n}.</a> {caption}</figcaption>
</figure>
"""


def figure_links(children: list) -> list[tuple[int, str]]:
    """(number, link text) of every link to a figure among the parts of a line."""
    found = []
    for i, c in enumerate(children):
        m = re.fullmatch(r"#figure-(\d+)", str(c.attrGet("href") or "")) if c.type == "link_open" else None
        if m:
            close = next(j for j in range(i, len(children)) if children[j].type == "link_close")
            found.append((int(m.group(1)), "".join(x.content for x in children[i:close])))
    return found


def render_body(body: str, title: str) -> tuple[str, list[tuple[str, str]], list[str], list[str]]:
    """(article HTML, [(h2 id, h2 HTML)], [script of each figure], problems)."""
    md = markdown()
    source = protect_pipes(body)
    env: dict = {}
    tokens = md.parse(source, env)
    lines = source.split("\n")
    problems, anchors, toc, used = [], [], [], {"main", "toc-h"}
    blocks = [t for t in tokens if t.type == "figure"]
    used |= {f"figure-{n}" for n in range(1, len(blocks) + 1)}   # before the headings, so that none can take one
    visuals, links = [], []
    for n, tok in enumerate(blocks, 1):
        fig, found = read_figure(tok, n)
        problems += found
        tok.meta["html"] = ""
        if fig:
            line = md.parseInline(fig["caption"], env)[0]
            problems += [f"figure {n}, caption: {p}" for p in check_inline(line, anchors)]
            tok.meta["html"] = figure_html(fig, md.renderer.renderInline(line.children, md.options, env))
            visuals.append(fig["visual"])
    heading = title
    for i, tok in enumerate(tokens):
        if tok.type == "inline":
            problems += check_inline(tok, anchors)
            links += figure_links(tok.children or [])
        elif tok.type == "heading_open":
            inline = tokens[i + 1]
            heading = plain(inline)
            if tok.tag == "h1":
                problems.append(f"body has a level 1 heading ({heading!r}); the title is the only one")
            if tok.tag in ("h2", "h3"):
                ident = heading_id(heading, used)
                tok.attrSet("id", ident)
                tok.meta = {"anchor": ident}
                if tok.tag == "h2":
                    kids = [c for c in inline.children if c.type not in ("link_open", "link_close")]
                    toc.append((ident, restore(md.renderer.renderInline(kids, md.options, env))))
        elif tok.type == "table_open":
            problems += check_table(lines[tok.map[0]:tok.map[1]], tok.map[0])
            cell = next(t for t in tokens[i:] if t.type == "inline")
            tok.meta = {"label": plain(cell) or heading}
        elif tok.type in ("th_open", "td_open"):
            style = str(tok.attrs.pop("style", ""))
            for side, cls in (("right", "al-r"), ("center", "al-c")):
                if style.endswith(side):
                    tok.attrSet("class", cls)

    def heading_close(self, toks, i, opts, env):
        opener = toks[i - 2]
        anchor = (opener.meta or {}).get("anchor")
        link = f' <a class="anchor" href="#{anchor}" aria-label="Link to this section">#</a>' if anchor else ""
        return f"{link}</{toks[i].tag}>\n"

    def table_open(self, toks, i, opts, env):
        label = esc("Table: " + toks[i].meta["label"])
        return f'<div class="table-wrap" tabindex="0" role="region" aria-label="{label}">\n<table>\n'

    md.add_render_rule("figure", lambda self, toks, i, opts, env: toks[i].meta["html"])
    md.add_render_rule("heading_close", heading_close)
    md.add_render_rule("table_open", table_open)
    md.add_render_rule("table_close", lambda self, toks, i, opts, env: "</table>\n</div>\n")
    problems += [f"no heading or figure for the in-page link #{a}" for a in anchors if a not in used]
    problems += [f"the link {text!r} goes to figure {n}" for n, text in links if text != f"Figure {n}"]
    told = {n for n, _ in links}
    problems += [f"figure {n} is never referred to: write [Figure {n}](#figure-{n}) in the text" for n in range(1, len(blocks) + 1) if n not in told]
    return restore(md.renderer.render(tokens, md.options, env)), toc, visuals, problems


# --------------------------------------------------------------------------- posts

def reading_minutes(body: str) -> int:
    words = sum(1 for w in FIGURE_BLOCK.sub("", body).split() if any(c.isalnum() for c in w))
    return max(1, math.ceil(words / 220))


def file_order(name: str) -> tuple[int, int, str]:
    m = re.match(r"\d+", name)
    return (0, int(m.group(0)), name) if m else (1, 0, name)


def load_post(path: Path) -> tuple[dict | None, list[str]]:
    try:
        text = path.read_text(encoding="utf-8-sig")
    except (OSError, UnicodeDecodeError) as e:
        return None, [f"cannot read: {e}"]
    if PIPE in text or POST_MARK in text:
        return None, ["contains a private-use character, U+E000 or U+E001"]
    meta, body, problem = split_frontmatter(text)
    if meta is None:
        return None, [problem]
    problems = check_meta(meta, body)
    if problems:
        return None, problems
    title, summary = meta["title"].strip(), meta["summary"].strip()
    body_html, toc, visuals, problems = render_body(body, title)
    date = parse_date(meta["date"])
    label = meta["category"].replace("-", " ")
    post = {
        "title": title, "title_html": display(title), "slug": meta["slug"], "date": date.isoformat(),
        "date_text": f"{date.day} {MONTHS[date.month - 1]} {date.year}", "category": meta["category"],
        "category_label": label[0].upper() + label[1:], "tags": meta["tags"], "summary": summary,
        "summary_html": display(summary), "status": meta["status"], "minutes": reading_minutes(body),
        "url": f"blog/{meta['slug']}/", "file": path.name, "body_html": body_html, "toc": toc,
        "visuals": visuals, "old_hero": "hero" in meta,
    }
    return post, problems


def link_posts(posts: list[dict]) -> list[str]:
    """Point the links written as another post's file name at that post's page."""
    by_file, problems = {p["file"]: p for p in posts}, []
    for post in posts:
        def address(m: re.Match) -> str:
            name, at = POST_LINK.fullmatch(m.group(1)).groups()
            other = by_file.get(name)
            if other is None or (at and f' id="{at}"' not in other["body_html"]):
                problems.append(f"{post['file']}: no post or heading for the link {m.group(1)!r}")
                return ""
            return f"../{other['slug']}/" + (f"#{at}" if at else "")
        post["body_html"] = re.sub(f"{POST_MARK}(.*?){POST_MARK}", address, post["body_html"])
    return problems


def load_posts(src: Path) -> list[dict]:
    """All posts, newest first and then by file number. Raises BuildError with every problem."""
    posts, problems, slugs = [], [], {}
    for path in sorted(src.glob("*.md"), key=lambda p: file_order(p.name)):
        if path.name.lower() == NEVER_PUBLISH:
            continue
        post, found = load_post(path)
        problems += [f"{path.name}: {p}" for p in found]
        if post:
            if post["slug"] in slugs:
                problems.append(f"{path.name}: duplicate slug {post['slug']!r}, also in {slugs[post['slug']]}")
            slugs[post["slug"]] = path.name
            posts.append(post)
    problems = problems or link_posts(posts)
    if problems:
        raise BuildError(problems)
    return sorted(posts, key=lambda p: -dt.date.fromisoformat(p["date"]).toordinal())


# --------------------------------------------------------------------------- pages

def template(name: str) -> Template:
    return Template((TEMPLATES / name).read_text(encoding="utf-8"))


def draft_tag(post: dict) -> str:
    return " " + DRAFT_TAG if post["status"] == "draft" else ""


def time_tag(post: dict) -> str:
    return f'<time datetime="{post["date"]}">{post["date_text"]}</time>'


def sigil_attrs(post: dict, index: int) -> str:
    return f'data-slug="{post["slug"]}" data-family="{FAMILIES[index % len(FAMILIES)]}"'


def index_row(post: dict, index: int) -> str:
    slug = post["slug"]
    return f"""<article class="wr c-{FAMILIES[index % len(FAMILIES)]}">
  <svg class="sig" {sigil_attrs(post, index)} viewBox="0 0 100 100" aria-hidden="true"></svg>
  <div>
    <p class="meta">{esc(post["category_label"])} · {time_tag(post)} · {post["minutes"]} min read{draft_tag(post)}</p>
    <h2><a href="{slug}/">{post["title_html"]}</a></h2>
    <p class="summary">{post["summary_html"]}</p>
  </div>
</article>"""


def toc_nav(toc: list[tuple[str, str]]) -> str:
    if not toc:
        return ""
    items = "\n".join(f'<li><a href="#{ident}">{label}</a></li>' for ident, label in toc)
    return f'<nav class="toc" aria-labelledby="toc-h">\n<h2 id="toc-h">Contents</h2>\n<ol>\n{items}\n</ol>\n</nav>'


def pager(posts: list[dict], index: int) -> str:
    links = []
    for step, cls, label in ((-1, "prev", "Previous"), (1, "next", "Next")):
        if 0 <= index + step < len(posts):
            other = posts[index + step]
            links.append(f'<a class="{cls}" href="../{other["slug"]}/"><span>{label}</span> {other["title_html"]}</a>')
    return '<nav class="pager" aria-label="More posts">\n' + "\n".join(links) + "\n</nav>" if links else ""


def figure_scripts(visuals: list[str]) -> str:
    """The frame, then each figure's own script once, however often the post uses it."""
    files = ["heroes.js"] + [f"heroes/{name}.js" for name in dict.fromkeys(visuals)] if visuals else []
    return "\n".join(f'<script src="../../js/{f}"></script>' for f in files)


def post_page(posts: list[dict], index: int) -> str:
    post = posts[index]
    return template("post.html").substitute(
        title=esc(post["title"]), title_html=post["title_html"], summary=esc(post["summary"]),
        summary_html=post["summary_html"], url=BASE + post["url"], base=BASE, date=post["date"],
        time=time_tag(post), category=esc(post["category_label"]), minutes=post["minutes"],
        draft=draft_tag(post), scene=SCENES[index % len(SCENES)],
        family="c-" + FAMILIES[index % len(FAMILIES)], toc=toc_nav(post["toc"]), scripts=figure_scripts(post["visuals"]),
        body=post["body_html"], tags="\n".join(f"<li>{esc(t)}</li>" for t in post["tags"]),
        source=esc(SOURCE_URL + post["file"]), pager=pager(posts, index))


def public(post: dict) -> dict:
    return {k: v for k, v in post.items() if k not in ("file", "body_html", "toc", "visuals", "old_hero")}


def pages(posts: list[dict]) -> dict[str, str]:
    """Every file of the blog, by its path under the output folder."""
    out = {"index.html": template("index.html").substitute(
        base=BASE, url=BASE + "blog/", posts="\n".join(index_row(p, i) for i, p in enumerate(posts)))}
    for i, post in enumerate(posts):
        out[f"{post['slug']}/index.html"] = post_page(posts, i)
    out["posts.json"] = json.dumps([public(p) for p in posts], ensure_ascii=False, indent=1) + "\n"
    return out


def generated_slugs(out: Path) -> list[str]:
    """The post folders an earlier run recorded in posts.json."""
    path = out / "posts.json"
    if not path.exists():
        return []
    try:
        slugs = [p["slug"] for p in json.loads(path.read_text(encoding="utf-8"))]
    except (ValueError, TypeError, KeyError) as e:
        raise BuildError([f"{path} is not a posts list from this script; remove it and rebuild"]) from e
    return [s for s in slugs if isinstance(s, str) and SLUG_RE.fullmatch(s) and s not in RESERVED]


def remove_stale(out: Path, slugs: list[str]) -> None:
    """Remove the page of a post that is gone, and its folder if nothing else is in it."""
    for slug in slugs:
        folder = out / slug
        if folder.is_symlink() or not folder.is_dir():
            continue
        (folder / "index.html").unlink(missing_ok=True)
        if not any(folder.iterdir()):
            folder.rmdir()


def build(src: Path, out: Path) -> list[dict]:
    posts = load_posts(src)
    files = pages(posts)
    old = generated_slugs(out)
    remove_stale(out, sorted(set(old) - {p["slug"] for p in posts}))
    for name, text in files.items():
        path = out / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding="utf-8", newline="\n")
    return posts


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--src", type=Path, help="folder of Markdown posts (default: content/blog)")
    ap.add_argument("--out", type=Path, default=OUT, help="output folder (default: site/blog)")
    args = ap.parse_args(argv)
    if args.src is not None and not args.src.is_dir():
        print(f"build_blog: no such folder: {args.src}", file=sys.stderr)
        return 1
    if args.src is None and not SRC.is_dir():
        print("build_blog: content/blog does not exist yet; building an empty blog")
    try:
        posts = build(args.src or SRC, args.out)
    except BuildError as e:
        print("build_blog: cannot build the blog:", *(f"  - {p}" for p in e.problems), sep="\n", file=sys.stderr)
        return 1
    for post in posts:
        if post["old_hero"]:
            print(f"build_blog: {post['file']}: hero is not drawn any more; move it into the text as a :::figure block")
    print(f"wrote {len(posts)} posts with {sum(len(p['visuals']) for p in posts)} figures to {args.out}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
