#!/usr/bin/env python3
"""Tests for scripts/build_blog.py.

Run from the repository root:  python scripts/test_build_blog.py
Needs scripts/requirements-site.txt; no network. The maths fidelity test reads the posts in
content/blog (or the folder named by BLOG_SRC) when there are any, else a fixture.
"""
from __future__ import annotations

import contextlib
import html
import io
import json
import os
import re
import sys
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
import build_blog as B  # noqa: E402

FIXTURE = r"""Take $D_2(G)$ and 2$n$4 with $\min(s^+, s^-) \ge n-1$.

$$D_2(G) \le \frac{N^2}{(2k+1)^2}.$$

## A table with $|F|$

| | $k=3$ | centre |
|---|---:|:---:|
| $|F_m|$ | $\|x\|_2 < 1$ | `a\|$b` is split\|here |

$$
a_{ij} = b_i * c_j *
$$

### Code

`$not maths$` and:

```bash
echo "$HOME" | wc  # **not bold** <b>
```

See [a paper](https://arxiv.org/abs/1) and [the table](#a-table-with-f).
"""


HERO = '{figure: blow-up, alt: "A <ring>.", caption: "At $m^2$, see [this](https://c.example)."}'


def post_text(body=FIXTURE, **change) -> str:
    meta = {"title": '"Graphs: N^2/49 <x>"', "slug": "one", "date": "2026-12-22", "category": "systems-and-methodology",
            "tags": "[a, b]", "summary": '"At most N^2/81."', "status": "draft", "hero": HERO}
    meta.update(change)
    head = "".join(f"{k}: {v}\n" for k, v in meta.items() if v is not None)
    return f"---\n{head}---\n\n{body}"


def source_maths(text: str) -> list[str]:
    """Every $...$ and $$...$$ of a post body, in order, found without the Markdown parser."""
    body = text.split("\n---\n", 1)[1]
    body = re.sub(r"^```.*?^```[^\n]*$", "", body, flags=re.M | re.S)
    body = re.sub(r"`[^`\n]*`", "", body)
    return [a or b for a, b in re.findall(r"\$\$(.+?)\$\$|\$([^$]+)\$", body, flags=re.S)]


def output_maths(page: str) -> list[str]:
    article = page.split('<article class="prose">')[1].split("</article>")[0]
    return [html.unescape(t) for t in re.findall(r'data-tex="([^"]*)"', article)]


class Case(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.src, self.out = Path(tmp.name, "src"), Path(tmp.name, "out")
        self.src.mkdir()

    def write(self, name="01-one.md", text=None):
        (self.src / name).write_text(post_text() if text is None else text, encoding="utf-8")

    def build(self):
        return B.build(self.src, self.out)

    def page(self, slug="one") -> str:
        return (self.out / slug / "index.html").read_text(encoding="utf-8")

    def problems(self, text: str) -> str:
        self.write(text=text)
        with self.assertRaises(B.BuildError) as caught:
            self.build()
        self.assertFalse(self.out.exists(), "nothing may be written when a post is rejected")
        return str(caught.exception)


class Frontmatter(Case):
    def test_rejections(self):
        cases = [
            (post_text(title=None), "missing key title"),
            (post_text(author="x"), "unknown key author"),
            (post_text(slug="Bad_Slug"), "bad slug"),
            (post_text(slug="a--b"), "bad slug"),
            (post_text(slug="../x"), "bad slug"),
            (post_text(slug="posts"), "reserved slug"),
            (post_text(date="2026-02-30"), "not valid YAML"),
            (post_text(date="'2026-02-30'"), "bad date"),
            (post_text(date="tomorrow"), "bad date"),
            (post_text(date="2026-12-22 10:00:00"), "bad date"),
            (post_text(body="  \n"), "empty body"),
            (post_text(status="private"), "unknown status"),
            (post_text(tags="one"), "tags must be"),
            (post_text(summary='""'), "summary must be"),
            (post_text().replace("status: draft", "status: draft\nstatus: published"), "repeated key status"),
            ("no frontmatter", "no frontmatter"),
            (post_text(hero=None), "missing key hero"),
            (post_text(hero="blow-up"), "hero must hold exactly"),
            (post_text(hero="{figure: blow-up, alt: x}"), "hero must hold exactly"),
            (post_text(hero="{figure: blow-up, alt: x, caption: ''}"), "hero caption must be"),
            (post_text(hero="{figure: no-such, alt: x, caption: y}"), "no figure 'no-such'"),
            (post_text(hero="{figure: ../blog, alt: x, caption: y}"), "no figure"),
            (post_text(hero="{figure: blow-up, alt: x, caption: 'costs $5'}"), "hero caption: stray"),
        ]
        for text, want in cases:
            with self.subTest(want=want):
                self.assertIn(want, self.problems(text))

    def test_duplicate_slug(self):
        self.write("01-one.md")
        self.write("02-two.md")
        with self.assertRaises(B.BuildError) as caught:
            self.build()
        self.assertIn("duplicate slug", str(caught.exception))

    def test_every_problem_is_listed(self):
        found = self.problems(post_text(slug="X", status="y"))
        self.assertIn("bad slug", found)
        self.assertIn("unknown status", found)


class Markdown(Case):
    def test_maths_reaches_the_page_byte_for_byte_and_in_order(self):
        named = Path(os.environ.get("BLOG_SRC") or B.SRC)
        real = [p for p in sorted(named.glob("*.md")) if p.name != "INDEX.md"] if named.is_dir() else []
        for name, text in [(p.name, p.read_text(encoding="utf-8")) for p in real] or [("01-one.md", post_text())]:
            self.write(name, text)
        for post in self.build():
            with self.subTest(post=post["file"]):
                text = (self.src / post["file"]).read_text(encoding="utf-8")
                self.assertEqual(output_maths(self.page(post["slug"])), source_maths(text))

    def test_table_shapes_and_alignment(self):
        self.write()
        self.build()
        page = self.page()
        table = re.search(r"<table>.*?</table>", page, flags=re.S).group(0)
        rows = re.findall(r"<tr>(.*?)</tr>", table, flags=re.S)
        self.assertEqual([len(re.findall(r"<t[hd][ >]", r)) for r in rows], [3, 3])
        self.assertIn('<th class="al-r">', table)
        self.assertIn('<td class="al-c">', table)
        self.assertNotIn("style=", table)
        self.assertIn('role="region" aria-label="Table: A table with $|F|$"'.replace("$|F|$", "|F|"), page)
        self.assertNotIn(B.PIPE, page)

    def test_a_row_of_the_wrong_length_stops_the_build(self):
        body = "| a | b |\n|---|---|\n| 1 |\n| 1 | 2 | 3 |\n"
        found = self.problems(post_text(body))
        self.assertIn("table row has 1 cells", found)
        self.assertIn("table row has 3 cells", found)

    def test_leaked_markers_stop_the_build(self):
        for body in ("It costs $5.", "Some **bold", "a ` tick", "| a | b |\n| 1 | 2 |"):
            with self.subTest(body=body):
                self.problems(post_text(body))

    def test_escaped_markers_are_allowed(self):
        self.write(text=post_text(r"It costs \$5 and \*\*more\*\*."))
        self.build()
        self.assertIn("It costs $5 and **more**.", self.page())

    def test_code_is_untouched(self):
        self.write()
        self.build()
        page = self.page()
        self.assertIn("<code>$not maths$</code>", page)
        self.assertIn("echo &quot;$HOME&quot; | wc  # **not bold** &lt;b&gt;", page)
        self.assertIn("<code>a|$b</code>", page)

    def test_html_is_escaped(self):
        self.write(text=post_text("<script>x</script>"))
        self.build()
        self.assertNotIn("<script>x", self.page())

    def test_link_policy(self):
        for link in ("http://a.example", "../x", "javascript:alert(1)", "mailto:a@b.example", "#nowhere"):
            with self.subTest(link=link):
                self.write(text=post_text(f"[x]({link})"))
                with self.assertRaises(B.BuildError):
                    self.build()
        self.write(text=post_text("[x](https://a.example) <https://b.example>"))
        self.build()
        self.assertEqual(self.page().count('" rel="noopener">x<') + self.page().count('b.example" rel="noopener"'), 2)

    def test_links_to_other_posts(self):
        self.write("01-one.md", post_text("## Start\n\n[two](02-two.md) and [part](02-two.md#the-end)."))
        self.write("02-two.md", post_text("## The end\n\n[back](01-one.md#start)", slug="two"))
        self.build()
        self.assertIn('<a href="../two/">two</a> and <a href="../two/#the-end">part</a>', self.page("one"))
        self.assertIn('<a href="../one/#start">back</a>', self.page("two"))
        self.assertNotIn(B.POST_MARK, self.page("one") + self.page("two"))
        for link in ("03-no.md", "02-two.md#no", "INDEX.md"):
            with self.subTest(link=link):
                self.write("01-one.md", post_text(f"[x]({link})"))
                with self.assertRaises(B.BuildError) as caught:
                    self.build()
                self.assertIn("no post or heading", str(caught.exception))

    def test_heading_ids_are_stable_and_unique(self):
        self.write(text=post_text("## Same\n\n### Same\n\n## Main\n\nx"))
        self.build()
        page = self.page()
        for ident in ("same", "same-2", "main-2"):
            self.assertIn(f'id="{ident}"', page)
            self.assertIn(f'href="#{ident}" aria-label="Link to this section">#</a>', page)
        self.assertEqual(page.count('id="main"'), 1)


class Site(Case):
    def test_draft_tag_and_display_text(self):
        self.write("01-one.md")
        self.write("02-two.md", post_text(slug="two", status="published"))
        self.build()
        self.assertIn(B.DRAFT_TAG, self.page("one"))
        self.assertNotIn(B.DRAFT_TAG, self.page("two"))
        self.assertIn("<h1>Graphs: N<sup>2</sup>/49 &lt;x&gt;</h1>", self.page("one"))
        self.assertIn("<title>Graphs: N^2/49 &lt;x&gt; · math0</title>", self.page("one"))
        self.assertIn("Systems and methodology", self.page("one"))

    def test_a_post_opens_on_its_figure(self):
        self.write()
        self.build()
        page = self.page()
        self.assertIn('data-figure="blow-up"', page)
        self.assertIn('aria-label="A &lt;ring&gt;."', page)
        self.assertIn('<script src="../../js/heroes/blow-up.js"></script>', page)
        self.assertIn('data-tex="m^2"', page.split("<figcaption>")[1].split("</figcaption>")[0])
        self.assertLess(page.index("<figure"), page.index("<h1>"))

    def test_index_note_is_never_published(self):
        self.write()
        self.write("INDEX.md", post_text("SECRET-NOTE", slug="index-note"))
        self.build()
        for p in self.out.rglob("*"):
            if p.is_file():
                self.assertNotIn("SECRET-NOTE", p.read_text(encoding="utf-8"))
        self.assertFalse((self.out / "index-note").exists())

    def test_order_and_posts_json(self):
        self.write("10-c.md", post_text(slug="c"))
        self.write("02-b.md", post_text(slug="b"))
        self.write("01-old.md", post_text(slug="old", date="2026-01-05"))
        self.write("11-new.md", post_text(slug="new", date="2027-01-05"))
        self.build()
        listed = json.loads((self.out / "posts.json").read_text(encoding="utf-8"))
        self.assertEqual([p["slug"] for p in listed], ["new", "b", "c", "old"])
        self.assertEqual(list(listed[0]), ["title", "title_html", "slug", "date", "date_text", "category",
                                           "category_label", "tags", "summary", "summary_html", "status",
                                           "minutes", "url"])
        self.assertEqual((listed[0]["date_text"], listed[0]["url"]), ("5 January 2027", "blog/new/"))

    def test_reading_time(self):
        self.assertEqual(B.reading_minutes("word " * 220 + "| --- | ## - "), 1)
        self.assertEqual(B.reading_minutes("word " * 221), 2)

    def test_stale_removal_touches_only_generated_pages(self):
        self.write("01-one.md")
        self.write("02-two.md", post_text(slug="two"))
        self.write("03-three.md", post_text(slug="three"))
        self.build()
        (self.out / "blog.css").write_text("x", encoding="utf-8")
        (self.out / "three" / "mine.png").write_text("x", encoding="utf-8")
        (self.out / "by-hand").mkdir()
        (self.out / "by-hand" / "index.html").write_text("x", encoding="utf-8")
        (self.src / "02-two.md").unlink()
        (self.src / "03-three.md").unlink()
        self.build()
        self.assertFalse((self.out / "two").exists())
        self.assertEqual([p.name for p in (self.out / "three").iterdir()], ["mine.png"])
        self.assertTrue((self.out / "by-hand" / "index.html").is_file())
        self.assertTrue((self.out / "blog.css").is_file())

    def test_deterministic(self):
        self.write("01-one.md")
        self.write("02-two.md", post_text(slug="two"))
        self.build()
        first = {p.relative_to(self.out): p.read_bytes() for p in self.out.rglob("*") if p.is_file()}
        self.build()
        again = {p.relative_to(self.out): p.read_bytes() for p in self.out.rglob("*") if p.is_file()}
        self.assertEqual(first, again)

    def test_a_named_source_folder_must_exist(self):
        with contextlib.redirect_stderr(io.StringIO()):
            self.assertEqual(B.main(["--src", str(self.src / "no"), "--out", str(self.out)]), 1)
        self.assertFalse(self.out.exists())


if __name__ == "__main__":
    unittest.main()
