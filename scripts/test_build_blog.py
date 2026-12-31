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


def figure(number=1, name="blow-up", settings="", alt="A <ring>.", caption="At $m^2$, see [this](https://c.example).", end=":::"):
    head = f":::figure {number} {name} {settings}".rstrip()
    return f"{head}\nalt: >-\n  {alt}\n\ncaption: >-\n  {caption}\n{end}\n"


def told(*numbers) -> str:
    return "See " + " and ".join(f"[Figure {n}](#figure-{n})" for n in numbers) + ".\n\n"


def post_text(body=FIXTURE, **change) -> str:
    meta = {"title": '"Graphs: N^2/49 <x>"', "slug": "one", "date": "2026-12-22", "category": "systems-and-methodology",
            "tags": "[a, b]", "summary": '"At most N^2/81."', "status": "draft"}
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

    def test_a_hero_is_allowed_and_not_drawn(self):
        self.write(text=post_text(hero=HERO))
        with contextlib.redirect_stdout(io.StringIO()) as said:
            self.assertEqual(B.main(["--src", str(self.src), "--out", str(self.out)]), 0)
        self.assertIn("01-one.md: hero is not drawn any more", said.getvalue())
        self.assertNotIn("<figure", self.page())
        self.assertNotIn("heroes", self.page())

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


class Figures(Case):
    def test_figures_stand_in_the_text_where_they_are_written(self):
        body = "First words. " + told(1, 2, 3) + figure(1, settings="n=9 m=3") + "\n## Next\n\nMiddle words.\n\n" + figure(2, "tesseract") + "\nLast words.\n\n" + figure(3, settings="n=5")
        self.write(text=post_text(body))
        self.build()
        page = self.page()
        article = page.split('<article class="prose">')[1].split("</article>")[0]
        self.assertEqual(re.findall(r'<figure class="blog-inline-figure inline-interactive-figure" id="figure-(\d)" data-visual="([\w-]+)"', article),
                         [("1", "blow-up"), ("2", "tesseract"), ("3", "blow-up")])
        self.assertEqual([json.loads(html.unescape(p)) for p in re.findall(r'data-params="([^"]*)"', article)],
                         [{"n": "9", "m": "3"}, {}, {"n": "5"}])
        places = [article.index(x) for x in ("First words", 'id="figure-1"', "Middle words", 'id="figure-2"', "Last words", 'id="figure-3"')]
        self.assertEqual(places, sorted(places))
        self.assertEqual(article.count('<canvas width="1" height="1" role="img" aria-label="A &lt;ring&gt;."></canvas>'), 3)
        self.assertEqual((article.count('class="fig-read"'), article.count('class="fig-bar"')), (3, 3))
        caption = article.split("<figcaption>")[1].split("</figcaption>")[0]
        self.assertTrue(caption.startswith('<a class="fig-num" href="#figure-1">Figure 1.</a> At <span class="tex" data-tex="m^2">'), caption)
        self.assertIn('<a href="https://c.example" rel="noopener">this</a>', caption)
        self.assertIn('<a href="#figure-2">Figure 2</a>', article)
        self.assertNotIn(":::", page)
        self.assertEqual(re.findall(r"js/(heroes[\w/.-]*)", page), ["heroes.js", "heroes/blow-up.js", "heroes/tesseract.js"])

    def test_nothing_is_drawn_above_the_title(self):
        self.write(text=post_text(told(1) + figure()))
        self.build()
        page = self.page()
        self.assertNotIn('class="opener', page)
        self.assertLess(page.index("<h1>"), page.index("<figure"))
        self.assertIn('<main id="main">\n<header class="post-head">', page)

    def test_a_post_without_figures_loads_none_of_it(self):
        self.write()
        self.build()
        self.assertNotIn("heroes", self.page())
        self.assertNotIn("<figure", self.page())

    def test_rejections(self):
        cases = [
            (figure(name="no-such"), "no figure 'no-such'"),
            (figure(name="../blog"), "no figure '../blog'"),
            (figure(2), "this is figure 1 of the post, not 2"),
            (figure() + "\n" + figure(1), "this is figure 2 of the post, not 1"),
            (figure("one"), "must read :::figure NUMBER NAME"),
            (":::note\nx\n:::\n", "must read :::figure NUMBER NAME"),
            (figure(end=""), "no closing ::: line"),
            (figure(settings="n"), "bad or repeated setting 'n'"),
            (figure(settings="n=9 n=7"), "bad or repeated setting 'n=7'"),
            (figure(alt=""), "alt must be non-empty"),
            (figure(caption=""), "caption must be non-empty"),
            (figure(alt="The $m^2$ edges."), "alt is read aloud"),
            (figure(caption="Costs $5."), "figure 1, caption: stray '$'"),
            (figure(caption="[x](http://a.example)"), "figure 1, caption: link must be https"),
            (figure(caption="[x](#nowhere)"), "no heading or figure for the in-page link #nowhere"),
            (":::figure 1 blow-up\nalt: x\n:::\n", "must hold exactly alt, caption"),
            (":::figure 1 blow-up\nalt: x\nalt: y\ncaption: z\n:::\n", "repeated key alt"),
            (":::figure 1 blow-up\nalt: x\ncaption: z\nsize: big\n:::\n", "must hold exactly alt, caption"),
            ("- a\n\n" + "".join("  " + ln + "\n" for ln in figure().splitlines()), "cannot stand inside a list"),
        ]
        for body, want in cases:
            with self.subTest(want=want, body=body[:60]):
                self.assertIn(want, self.problems(post_text(told(1) + body)))

    def test_the_text_and_the_figures_agree(self):
        self.assertIn("figure 1 is never referred to", self.problems(post_text(figure())))
        self.assertIn("figure 2 is never referred to", self.problems(post_text(told(1) + figure() + "\n" + figure(2))))
        self.assertIn("in-page link #figure-3", self.problems(post_text(told(1, 3) + figure())))
        self.assertIn("the link 'Figure 2' goes to figure 1", self.problems(post_text(told(1) + "[Figure 2](#figure-1)\n\n" + figure())))

    def test_a_script_that_draws_something_else_is_refused(self):
        heroes, B.HEROES = B.HEROES, self.src
        self.addCleanup(setattr, B, "HEROES", heroes)
        (self.src / "mine.js").write_text('M0H.figure("other", {});', encoding="utf-8")
        self.assertIn("does not call M0H.figure('mine', ...)", self.problems(post_text(told(1) + figure(name="mine"))))

    def test_a_block_in_code_is_code(self):
        self.write(text=post_text("```\n" + figure() + "```\n"))
        self.build()
        self.assertIn(":::figure 1 blow-up", self.page())
        self.assertNotIn("<figure", self.page())

    def test_a_heading_cannot_take_the_address_of_a_figure(self):
        self.write(text=post_text("## Figure 1\n\n" + told(1) + figure()))
        self.build()
        self.assertEqual(self.page().count('id="figure-1"'), 1)
        self.assertIn('<h2 id="figure-1-2">', self.page())

    def test_figures_do_not_count_as_reading(self):
        text = "word " * 220
        self.assertEqual(B.reading_minutes(text + "\n\n" + figure()), 1)

    def test_a_caption_can_link_to_another_post(self):
        self.write("01-one.md", post_text(told(1) + figure(caption="As in [two](02-two.md).")))
        self.write("02-two.md", post_text(slug="two"))
        self.build()
        self.assertIn('As in <a href="../two/">two</a>.', self.page("one"))


@unittest.skipUnless(B.SRC.is_dir(), "no posts")
class Posts(Case):
    """The posts of this repository, as they are."""

    FIGURES = {
        "01": ["blow-up", "walk-triple", "colour-reach", "split-class"],
        "02": ["fibre-weigh", "tesseract", "witness-limit", "join-energy", "deletion-cost"],
        "03": ["port-weights", "orbit-sweep", "trap-block", "traps", "restart-cost"],
        "04": ["sessions", "silent-fallback", "audit", "wrong-weights"],
        "05": ["golden-clock", "letter-lens", "return-grid", "late-return", "name-arcs", "cost-tree",
               "braille-raster", "block-cost", "batch-waves", "gini-curve", "waiting-carry", "relay-map",
               "queue-price", "queue-fiber", "glass-stage", "who-waited", "modular-doors", "dial-states",
               "vow-decoder", "lear-cube", "darwin-grid", "lag-map", "theme-flow", "context-phase", "null-sieve",
               "dial-linearizer", "buffer-knee", "half-duplex", "carry-avalanche", "twin-summaries", "bank-trap",
               "draw-order", "text-dial", "halo-squares", "seed-gap",
               "pipeline-spectrogram", "golden-wheel", "induction-horizon", "dual-cone-galois",
               "wire-crosstalk", "rolling-slack", "wick-kernel", "hurwitz-quadrature"],
    }

    def test_every_post_builds_with_its_figures_in_the_text(self):
        posts = {p["file"][:2]: p for p in B.build(B.SRC, self.out)}
        self.assertLessEqual(set(self.FIGURES), set(posts))
        for number, post in posts.items():
            with self.subTest(post=post["file"]):
                page = self.page(post["slug"])
                head, body = page.split('<article class="prose">')
                self.assertNotIn("<figure", head)
                self.assertNotIn('class="opener', page)
                self.assertNotIn(":::", page)
                self.assertNotIn("/home/", page)
                shown = re.findall(r'data-visual="([\w-]+)"', body)
                self.assertEqual(shown, post["visuals"])
                if number in self.FIGURES:
                    self.assertEqual(shown, self.FIGURES[number])
                self.assertEqual(len(set(re.findall(r' id="([^"]+)"', page))), len(re.findall(r' id="([^"]+)"', page)))
                for name in shown:
                    self.assertEqual(page.count(f'<script src="../../js/heroes/{name}.js"></script>'), 1)

    def test_the_posts_build_without_a_warning(self):
        with contextlib.redirect_stdout(io.StringIO()) as said, contextlib.redirect_stderr(io.StringIO()) as complained:
            self.assertEqual(B.main(["--src", str(B.SRC), "--out", str(self.out)]), 0)
        self.assertEqual(complained.getvalue(), "")
        self.assertEqual(len(said.getvalue().splitlines()), 1, said.getvalue())
        self.assertRegex(said.getvalue(), r"^wrote \d+ posts with \d+ figures to ")

    def test_post_5_starts_its_figures_where_the_text_does(self):
        post = next(p for p in B.build(B.SRC, self.out) if p["file"].startswith("05-"))
        body = self.page(post["slug"]).split('<article class="prose">')[1]
        params = [json.loads(html.unescape(p)) for p in re.findall(r'data-params="([^"]*)"', body)]
        self.assertEqual(params, [
            {"time": "19:30"}, {"word": "russell", "n": "6"}, {"m": "1", "n": "24"}, {"x": "26-27"},
            {"wide": "1/4", "move": "year", "by": "2", "cut": "35"}, {"costs": "1,2", "budget": "5"},
            {"show": "opening"}, {"code": "two", "p": "5", "beta": "0"}, {"show": "two", "m": "8"}, {"C": "9", "g": "8"},
            {}, {"how": "row", "x": "2", "a1": "4", "b1": "1", "a2": "7", "b2": "2"}, {"B": "2"},
            {"log": "dots", "n": "5", "B": "3"}, {"h": "2", "z": "2", "watch": "moves"}, {"net": "loop"},
            {"word": "dial", "k": "3"}, {"word": "turn4", "how": "fast"},
            {"line": "1"}, {"mode": "write"}, {"show": "anti"},
            {"seq": "abca", "beta": "3.5"}, {}, {"start": "11", "n": "9"}, {"claim": "posts"},
            {"how": "retimed", "wait": "each", "B": "4", "a": "4"}, {"N": "16", "B": "4", "P": "1", "a": "4", "b": "1"},
            {"a": "8", "b": "1", "P": "1"}, {"stream": "burst", "B": "4", "P": "1", "L": "1", "lead": "0"},
            {"view": "box", "k": "2"}, {"map": "xor", "s": "33"},
            {"n": "8", "mark": "true"}, {"rhythm": "1133", "order": "last", "out": "100"}, {"n": "20", "how": "over"}, {"W": "256", "gap": "7576300"},
            {"beat": "1", "show": "all", "stiff": "false"}, {"N": "16", "cut": "sturm"}, {"delta": "21", "gamma": "4", "slope": "1/5"},
            {"view": "cone", "graph": "inter"}, {}, {}, {}, {}])
        headings = (["the-golden-clock"] * 6 + ["a-thousand-letters"] * 4 + ["a-wait-and-a-backlog-are-the-same-number"] * 6
                    + ["how-long-may-a-silence-last"] * 2 + ["the-vow-that-spends-its-error-correction"] * 3
                    + ["the-daughter-adds-up"] * 3 + ["which-links-are-real"]
                    + ["the-dial-as-a-machine"] * 2 + ["one-door-for-both-ways"] * 2 + ["what-short-summaries-forget"] * 2
                    + ["the-rest-of-the-archive"] * 4
                    + ["three-further-structures-in-the-remaining-files"] * 4
                    + ["what-carries-over-to-wires-and-clocks"] * 2 + ["a-sine-and-a-hyperbolic-sine"] * 2)
        for n, heading in enumerate(headings, 1):   # each stands in the section that needs it, after the text that sends the reader there
            section = body.split(f'<h2 id="{heading}">')[1].split("<h2 ")[0]
            self.assertIn(f'id="figure-{n}"', section)
            self.assertLess(section.index(f'<a href="#figure-{n}">Figure {n}</a>'), section.index(f'id="figure-{n}"'))

    def test_post_6_puts_each_figure_in_the_section_that_sends_the_reader_to_it(self):
        post = next(p for p in B.build(B.SRC, self.out) if p["file"].startswith("06-"))
        body = self.page(post["slug"]).split('<article class="prose">')[1]
        self.assertEqual(re.findall(r'data-visual="([^"]*)"', body), ["tusi-coupler", "incentre-cone-defect", "heptagon-join", "clebsch-cut", "woodbury-schur", "quotient-lp-bridge"])
        headings = ["the-couple", "a-square-of-incentres", "every-clique-number-from-three", "the-clebsch-graph-and-1-32", "taking-points-out", "gluing-instead-of-taking-out"]
        for n, heading in enumerate(headings, 1):
            section = body.split(f'<h2 id="{heading}">')[1].split("<h2 ")[0]
            self.assertLess(section.index(f'<a href="#figure-{n}">Figure {n}</a>'), section.index(f'id="figure-{n}"'))

    def test_post_7_puts_each_figure_in_the_section_that_sends_the_reader_to_it(self):
        post = next(p for p in B.build(B.SRC, self.out) if p["file"].startswith("07-"))
        body = self.page(post["slug"]).split('<article class="prose">')[1]
        self.assertEqual(re.findall(r'data-visual="([^"]*)"', body), ["llg-sphere-cap", "banach-escape-gate", "causal-expsum-kernel", "d4-isotypic-blocks", "escapement-resonance"])
        headings = ["the-direction-nothing-corrects", "one-gate-seen-from-both-sides", "a-long-memory-in-a-few-numbers", "folding-a-chessboard", "pushing-a-swing"]
        for n, heading in enumerate(headings, 1):
            section = body.split(f'<h2 id="{heading}">')[1].split("<h2 ")[0]
            self.assertLess(section.index(f'<a href="#figure-{n}">Figure {n}</a>'), section.index(f'id="figure-{n}"'))

    def test_the_index_lists_every_post(self):
        posts = B.build(B.SRC, self.out)
        index = (self.out / "index.html").read_text(encoding="utf-8")
        for post in posts:
            self.assertIn(f'<h2><a href="{post["slug"]}/">{post["title_html"]}</a></h2>', index)
        self.assertEqual(index.count('<article class="wr'), len(posts) + 1)   # and the writeup made by hand
        self.assertNotIn("<figure", index)
        self.assertNotIn("$posts", index)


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
