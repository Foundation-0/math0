#!/usr/bin/env python3
"""Tests for how scripts/build_site.py reads PR reviews (verdicts, quotes, public status).

Run from the repository root:  python scripts/test_build_site_reviews.py
Standard library only; no network.
"""
from __future__ import annotations

import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import build_site as B  # noqa: E402

HEAD, OLD = "head-sha", "old-sha"


def rv(login, state, t, commit=HEAD, body="Checked. The arithmetic checks out."):
    return {"user": {"login": login, "type": "User"}, "state": state, "submitted_at": t,
            "commit_id": commit, "body": body, "html_url": f"https://example.invalid/{login}/{t}"}


def status(reviews):
    return B.review_status(reviews, HEAD, "https://example.invalid/pr")


class Verdicts(unittest.TestCase):
    def test_comment_after_change_request_keeps_the_change_request(self):
        s = status([rv("a", "CHANGES_REQUESTED", "1"), rv("a", "COMMENTED", "2")])
        self.assertEqual((s["state"], s["changes"], s["commented"]), ("changes", 1, 0))

    def test_comment_after_approval_keeps_the_approval(self):
        s = status([rv("a", "APPROVED", "1"), rv("a", "COMMENTED", "2")])
        self.assertEqual((s["state"], s["approved"], s["commented"]), ("approved", 1, 0))

    def test_comment_counts_only_without_a_verdict_review(self):
        s = status([rv("a", "COMMENTED", "1")])
        self.assertEqual((s["state"], s["commented"]), ("commented", 1))

    def test_text_verdict_at_old_head_does_not_count(self):
        s = status([rv("a", "COMMENTED", "1", OLD, "Verdict: changes requested before merge.")])
        self.assertEqual(s["changes"], 0)

    def test_text_verdict_cleared_by_later_approval(self):
        s = status([rv("a", "COMMENTED", "1", HEAD, "Verdict: changes requested."), rv("b", "APPROVED", "2")])
        self.assertEqual((s["state"], s["changes"]), ("approved", 0))

    def test_text_verdict_at_head_counts(self):
        s = status([rv("a", "COMMENTED", "1", HEAD, "Verdict: changes requested.")])
        self.assertEqual((s["state"], s["changes"]), ("changes", 1))

    def test_dismissed_review_does_not_count(self):
        s = status([rv("a", "APPROVED", "1"), rv("a", "DISMISSED", "2")])
        self.assertEqual((s["state"], s["reviewers"]), ("none", 0))

    def test_bots_are_left_out(self):
        bot = rv("x[bot]", "APPROVED", "1")
        bot["user"]["type"] = "Bot"
        self.assertEqual(status([bot])["state"], "none")


class Quotes(unittest.TestCase):
    def test_quotes_come_from_the_newest_review_at_head(self):
        s = status([rv("a", "CHANGES_REQUESTED", "1", HEAD, "One blocker remains. No workflow runs the verifier."),
                    rv("b", "APPROVED", "2", HEAD, "The verifier passes and the hashes match.")])
        self.assertEqual((s["by"], s["verdict"]), ("b", "approved"))
        self.assertEqual(s["url"], "https://example.invalid/b/2")
        self.assertEqual(s["held"], "")  # an approval holds nothing, even if another reviewer does

    def test_no_sentence_is_borrowed_from_another_review(self):
        s = status([rv("a", "APPROVED", "1", HEAD, "The verifier passes with 0 failures."),
                    rv("b", "CHANGES_REQUESTED", "2", HEAD, "One blocker remains. No workflow runs the verifier.")])
        self.assertEqual(s["by"], "b")
        self.assertNotIn("0 failures", s["checked"])

    def test_proof_gap_outranks_other_holds(self):
        body = ("Checked head x. The certificate values match the tables. One step in the fourth moment proof is "
                "not established. The bound itself may still hold. No queued job runs the new verifier.")
        s = status([rv("a", "CHANGES_REQUESTED", "1", HEAD, body)])
        self.assertTrue(s["held"].startswith("One step in the fourth moment proof is not established."))
        self.assertIn("proof gap", s["blockers"])


class PublicStatus(unittest.TestCase):
    def pr(self, *tag_lists, math=True):
        return {"draft": False, "kind": "math", "checks": {"math": math},
                "review": {"reviewers": len(tag_lists), "state": "changes", "change_blockers": list(tag_lists)}}

    def test_polish_only_reads_final_fixes(self):
        self.assertEqual(B.public_status(self.pr(["CI"], ["wording & citations", "licence"])), "final fixes")

    def test_substantive_or_unclassified_request_reads_in_review(self):
        for tags in (["proof gap"], ["reproducibility"], ["verifier code"], ["Lean claims"], []):
            self.assertEqual(B.public_status(self.pr(["CI"], tags)), "in review", tags)

    def test_unticked_math_box_reads_in_review(self):
        self.assertEqual(B.public_status(self.pr(["CI"], math=False)), "in review")

    def test_approved_reads_approved(self):
        m = self.pr(["CI"])
        m["review"]["state"] = "approved"
        self.assertEqual(B.public_status(m), "approved")


if __name__ == "__main__":
    unittest.main(verbosity=1)
