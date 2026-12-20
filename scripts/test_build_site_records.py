#!/usr/bin/env python3
"""Tests for site/records.json and how scripts/build_site.py refreshes the PR states it names.

Run from the repository root:  python scripts/test_build_site_records.py
Standard library only; no network.
"""
from __future__ import annotations

import copy
import json
import sys
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import build_site as B  # noqa: E402


def committed() -> dict:
    return json.loads(B.RECORDS.read_text(encoding="utf-8"))


def tiny(state="open") -> dict:
    pr = {"repo": "Foundation-0/math0", "number": 7, "state": state}
    return {
        "groups": {"g": {"title": "G"}},
        "headliners": committed()["headliners"],
        "featured": [{"id": "f", "name": "A problem", "kind": "solved", "figure": "ulam", "headline": "h",
                      "claim": "c", "breakthrough": "b", "method": "m", "proof": "p",
                      "links": [{"label": "Proof", "url": "https://example.invalid/f"}], "prs": [dict(pr)]}],
        "records": [{"id": "a", "group": "g", "badge": "x", "title": "t", "claim": "c", "text": "t",
                     "evidence": "e", "url": "https://example.invalid/a", "prs": [dict(pr)]}],
        "showcase": [{"title": "t", "tex": "x", "text": "t", "evidence": "e",
                      "url": "https://example.invalid/s", "prs": [dict(pr)]}],
        "progress": [{"n": "1", "text": "t", "url": "https://example.invalid/p", "prs": [dict(pr)]}],
    }


class CommittedFile(unittest.TestCase):
    def test_committed_file_has_no_problems(self):
        self.assertEqual(B.check_records(committed()), [])

    def test_homepage_headliners_are_present(self):
        for shelf in ("theorems", "solves"):
            self.assertGreater(len(committed()["headliners"][shelf]), 0)

    def test_headliner_checks_reject_duplicates_and_unsafe_links(self):
        r = committed()
        r["headliners"]["theorems"][0]["problem"] = "javascript:alert(1)"
        r["headliners"]["solves"][0]["url"] = r["headliners"]["theorems"][0]["url"]
        self.assertIn("headliners.theorems[0]: problem must be https", B.check_records(r))
        self.assertIn("headliners.solves[0]: repeated proof link", B.check_records(r))

    def test_writeup_must_be_an_existing_site_subpage(self):
        for link in ("javascript:alert(1)", "../", "does-not-exist/"):
            with self.subTest(link=link):
                r = committed()
                r["headliners"]["theorems"][0]["writeup"] = link
                self.assertIn("headliners.theorems[0]: writeup must name an existing site subpage",
                              B.check_records(r))

    def test_missing_records_file_fails_the_build(self):
        with TemporaryDirectory() as tmp, patch.object(B, "RECORDS", Path(tmp) / "records.json"):
            with self.assertRaisesRegex(SystemExit, "records.json is required"):
                B.build_records(online=False)

    def test_missing_headliners_are_rejected(self):
        r = committed()
        del r["headliners"]
        self.assertIn("headliners: expected theorem and solve shelves", B.check_records(r))

    def test_missing_repository_proof_path_is_rejected(self):
        r = committed()
        r["headliners"]["theorems"][0]["url"] = B.REPO_URL + "/blob/main/no-such-proof.md"
        self.assertIn("headliners.theorems[0]: missing repository proof path no-such-proof.md",
                      B.check_records(r))

    def test_every_record_names_at_least_one_pr(self):
        for e in committed()["records"]:
            self.assertTrue(e["prs"], e["id"])


class OptedInHeadliners(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.flags = Path(tmp.name) / "headliners"
        for shelf in ("theorems", "solves"):
            (self.flags / shelf).mkdir(parents=True)
        self.p = patch.object(B, "HEADLINERS", self.flags)
        self.p.start()
        self.addCleanup(self.p.stop)
        self.card = {"title": "An exact result", "tex": "x=1", "text": "Proved for x.",
                     "evidence": "Written proof", "proof": "README.md",
                     "problem": "https://example.org/problem"}

    def put(self, shelf, name, **changes):
        card = self.card | {"proof": "docs/FUTURE_BACK_UNLOCKS.md"} | changes
        (self.flags / shelf / name).write_text(json.dumps(card), encoding="utf-8")

    def test_only_flagged_paths_are_read(self):
        (self.flags.parent / "HEADLINER_ENTRY.json").write_text("not a card")
        self.assertEqual(B.build_records(online=False)["headliners"], committed()["headliners"])

    def test_cards_append_to_the_selected_shelves(self):
        self.put("solves", "z-flag.json", proof="studies/abc-curvature-rigidity/README.md")
        self.put("theorems", "a-flag.json")
        # Remove matching curated links in this fixture to test both paths without duplicates.
        r = committed()
        r["headliners"]["theorems"] = [r["headliners"]["theorems"][1]]
        B.add_opted_in_headliners(r)
        self.assertEqual(r["headliners"]["theorems"][-1]["url"],
                         B.REPO_URL + "/blob/main/docs/FUTURE_BACK_UNLOCKS.md")
        self.assertEqual(r["headliners"]["solves"][-1]["title"], "An exact result")
        self.assertIsNotNone(r["headliners"]["theorems"][0].get("evidence"))
        self.assertEqual(B.check_records(r), [])

    def test_opt_in_changes_one_shelf_without_changing_wheel(self):
        self.put("solves", "example.json", proof="docs/future_back_unlocks_checks.py")
        baseline = committed()
        actual = B.build_records(online=False)
        self.assertEqual(actual["featured"], baseline["featured"])
        self.assertEqual(actual["headliners"]["theorems"], baseline["headliners"]["theorems"])
        self.assertEqual(actual["headliners"]["solves"][:-1], baseline["headliners"]["solves"])
        self.assertEqual(actual["headliners"]["solves"][-1]["title"], "An exact result")

    def test_nonexistent_or_traversing_proof_rejects_build(self):
        for proof in ("docs/nonexistent.md", "docs/../README.md", "/tmp/proof"):
            with self.subTest(proof=proof):
                self.put("solves", "flag.json", proof=proof)
                with self.assertRaisesRegex(SystemExit, "existing repository file"):
                    B.build_records(online=False)

    def test_duplicate_result_id_across_shelves_rejects_build(self):
        self.put("solves", "same-id.json")
        self.put("theorems", "same-id.json")
        with self.assertRaisesRegex(SystemExit, "duplicate result ID"):
            B.build_records(online=False)

    def test_duplicate_of_curated_card_rejects_build(self):
        self.put("theorems", "flag.json")
        with self.assertRaisesRegex(SystemExit, "repeated proof link"):
            B.build_records(online=False)

    def test_non_https_source_and_malformed_json_reject_build(self):
        self.put("solves", "flag.json", problem="javascript:alert(1)")
        with self.assertRaisesRegex(SystemExit, "public HTTPS"):
            B.build_records(online=False)
        (self.flags / "solves" / "flag.json").write_text("[")
        with self.assertRaisesRegex(SystemExit, "flag.json"):
            B.build_records(online=False)

    def test_review_only_proof_cannot_be_used(self):
        self.put("theorems", "flag.json", proof="studies/only-in-open-pr/README.md")
        with self.assertRaisesRegex(SystemExit, "existing repository file"):
            B.build_records(online=True, fetch=lambda _: self.fail("validation must precede API calls"))


class Checks(unittest.TestCase):
    def test_tiny_file_passes(self):
        self.assertEqual(B.check_records(tiny()), [])

    def test_missing_field_is_reported(self):
        r = tiny()
        del r["records"][0]["claim"]
        self.assertIn("records[0] (a): missing claim", B.check_records(r))

    def test_unknown_group_is_reported(self):
        r = tiny()
        r["records"][0]["group"] = "nope"
        self.assertTrue(any("unknown group" in e for e in B.check_records(r)))

    def test_duplicate_id_is_reported(self):
        r = tiny()
        r["records"].append(copy.deepcopy(r["records"][0]))
        self.assertTrue(any("duplicate id" in e for e in B.check_records(r)))

    def test_bad_pr_state_is_reported(self):
        r = tiny(state="pending")
        self.assertTrue(any("bad PR reference" in e for e in B.check_records(r)))

    def test_non_https_link_is_reported(self):
        r = tiny()
        r["progress"][0]["url"] = "javascript:alert(1)"
        self.assertTrue(any("not https" in e for e in B.check_records(r)))

    def test_previous_source_without_previous_value_is_reported(self):
        r = tiny()
        r["records"][0]["was_by"] = "someone"
        self.assertTrue(any("was_by without was" in e for e in B.check_records(r)))

    def test_unpaired_dollar_in_text_is_reported(self):
        r = tiny()
        r["showcase"][0]["text"] = "costs $5 and $x^2$"
        self.assertTrue(any("unpaired $ in text" in e for e in B.check_records(r)))


class Featured(unittest.TestCase):
    def test_committed_list_fits_one_screen(self):
        f = committed()["featured"]
        self.assertGreater(len(f), 0)
        self.assertLessEqual(len(f), B.FEATURED_MAX)

    def test_committed_figures_are_all_drawn(self):
        figures = (Path(__file__).resolve().parent.parent / "site" / "js" / "figures.js").read_text(encoding="utf-8")
        for name in B.FEATURED_FIGURES:
            self.assertIn(f"{name}(", figures, f"site/js/figures.js draws no {name!r} figure")

    def test_too_many_entries_are_rejected(self):
        r = tiny()
        one = r["featured"][0]
        r["featured"] = [dict(one, id=f"f{i}") for i in range(B.FEATURED_MAX + 1)]
        self.assertTrue(any("at most" in e for e in B.check_records(r)))

    def test_unknown_kind_and_figure_are_rejected(self):
        r = tiny()
        r["featured"][0].update(kind="big", figure="spiral")
        errs = B.check_records(r)
        self.assertTrue(any("unknown kind" in e for e in errs))
        self.assertTrue(any("unknown figure" in e for e in errs))

    def test_duplicate_id_and_missing_field_are_rejected(self):
        r = tiny()
        r["featured"].append(dict(r["featured"][0], method=""))
        errs = B.check_records(r)
        self.assertTrue(any("duplicate id" in e for e in errs))
        self.assertTrue(any("missing method" in e for e in errs))

    def test_links_must_be_https_or_an_existing_subpage(self):
        r = tiny()
        r["featured"][0]["links"] = [{"label": "x", "url": "javascript:alert(1)"}, {"label": "y", "url": "no-such-page/"}]
        self.assertEqual(sum("a link needs" in e for e in B.check_records(r)), 2)
        r["featured"][0]["links"] = [{"label": "x", "url": "curvature-rigidity/"}]
        self.assertEqual(B.check_records(r), [])

    def test_unpaired_dollar_in_prose_is_rejected(self):
        r = tiny()
        r["featured"][0]["method"] = "costs $5"
        self.assertTrue(any("unpaired $ in method" in e for e in B.check_records(r)))

    def test_tex_may_not_cross_a_paragraph_break(self):
        r = tiny()
        r["featured"][0]["method"] = "first $x$ paragraph\n\nsecond $y$ paragraph"
        self.assertEqual(B.check_records(r), [])
        r["featured"][0]["method"] = "first $x\n\ny$ paragraph"
        self.assertTrue(any("unpaired $ in method" in e for e in B.check_records(r)))


class Refresh(unittest.TestCase):
    def fetch_from(self, answers):
        seen = []

        def fetch(url):
            seen.append(url)
            a = answers[url.rsplit("/", 1)[1]]
            if isinstance(a, Exception):
                raise a
            return a
        return fetch, seen

    def test_open_pr_that_merged_becomes_merged_everywhere(self):
        r = tiny()
        fetch, seen = self.fetch_from({"7": {"state": "closed", "merged_at": "2026-12-19T00:00:00Z"}})
        self.assertEqual(B.refresh_record_prs(r, fetch), 4)
        self.assertEqual({p["state"] for p in B.record_prs(r)}, {"merged"})
        self.assertEqual(len(seen), 1)  # one lookup per distinct PR

    def test_closed_without_merge_becomes_closed(self):
        r = tiny()
        fetch, _ = self.fetch_from({"7": {"state": "closed", "merged_at": None}})
        B.refresh_record_prs(r, fetch)
        self.assertEqual({p["state"] for p in B.record_prs(r)}, {"closed"})

    def test_still_open_is_unchanged(self):
        r = tiny()
        fetch, _ = self.fetch_from({"7": {"state": "open", "merged_at": None}})
        self.assertEqual(B.refresh_record_prs(r, fetch), 0)

    def test_failed_lookup_keeps_recorded_state(self):
        r = tiny()
        fetch, _ = self.fetch_from({"7": OSError("offline")})
        self.assertEqual(B.refresh_record_prs(r, fetch), 0)
        self.assertEqual({p["state"] for p in B.record_prs(r)}, {"open"})

    def test_merged_prs_are_not_looked_up(self):
        r = tiny(state="merged")
        fetch, seen = self.fetch_from({})
        B.refresh_record_prs(r, fetch)
        self.assertEqual(seen, [])


if __name__ == "__main__":
    unittest.main(verbosity=1)
