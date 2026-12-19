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


def status(reviews, comments=(), author="author"):
    return B.review_status(reviews, HEAD, "https://example.invalid/pr", author, list(comments))


def comment(login, t, body):
    """A conversation comment, shaped the way PROverlay.load passes it."""
    return {"user": {"login": login, "type": "User"}, "submitted_at": t, "body": body, "state": "COMMENTED"}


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

    def test_authors_own_review_is_left_out(self):
        s = status([rv("author", "COMMENTED", "1", HEAD, "Verdict: changes requested. The arithmetic checks out.")])
        self.assertEqual(s["reviewers"], 0)
        self.assertFalse(B.confirmed_checks(s["_live"], s["_findings"])["math"])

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


def pr_with(reviews, labels=(B.POLISH_LABEL,), labeled_at="9", comments=(), labeled_by="maintainer"):
    """A math PR by "author" as the build sees it, run through the same steps as PROverlay.load."""
    s = status(reviews, comments)
    checks = B.confirmed_checks(s["_live"], s["_findings"])
    m = {"draft": False, "kind": "math", "checks": checks, "review": s, "labels": list(labels), "author": "author"}
    m["polish"] = B.polish_label(m["labels"], labeled_at, s, checks, labeled_by, m["author"])
    return m


def final_fixes_or_not(body, inline=(), **kw):
    """Public status of a math PR whose Math box was ticked by another reviewer, whose one change
    request has this body (and these inline comments), and which carries a fresh held:polish label."""
    ok = rv("b", "APPROVED", "1", HEAD, "The arithmetic checks out.")
    req = rv("a", "CHANGES_REQUESTED", "2", HEAD, body)
    req["_inline"] = list(inline)
    return B.public_status(pr_with([ok, req], **kw))


CI = " One blocker remains: no workflow runs the verifier."

# Each sentence reports a problem in the mathematics, the verifier or the Lean files. Beside a CI
# request, the public page must say "in review", never "final fixes".
SUBSTANTIVE_SENTENCES = [
    # proof gaps, including every phrasing raised in review
    "One proof step is invalid.", "The argument does not prove the bound.",
    "There is a hole in the proof at line 9.", "The stated bound is false for n = 3.",
    "The proof is incomplete.", "One step in the fourth moment proof is not established.",
    "The lemma does not hold for even n.", "The induction is circular.",
    "The argument for Lemma 2 is flawed.", "Lemma 4 is untrue as stated.",
    "There is a sign error in the third display.", "A case is missing from the case analysis.",
    "The case n = 2 is not covered.", "The bound doesn't follow from Lemma 3.",
    "The key estimate isn't proved.", "The reduction breaks down when p = 2.",
    "The second claim is wrong.", "The proof has a gap in the argument for odd n.",
    "The summation overcounts the diagonal terms.", "The counting argument contains a mistake.",
    "Theorem 1 only holds for n up to 40, not in general.", "The proof is hand-wavy at the key step.",
    "Lemma 3 needs a proof.", "There is an error in the proof of Lemma 5.",
    # verifier defects
    "vp_int returns 999 for zero.", "The check is vacuous.", "The verifier always passes.",
    "The verifier passes trivially because the list is empty.", "verify.py checks nothing.",
    "The script swallows exceptions with a bare except.", "The comparison checks its own output.",
    "The test never fails.", "verify.py does not actually check the bound.",
    "The check uses floating-point equality.", "The loop skips every input above 100.",
    # reproducibility
    "python3 verify.py exits immediately with FileNotFoundError.", "I could not reproduce the table.",
    "The regenerated certificate differs from the committed one.", "The script crashes on the second input.",
    "The recorded hashes do not match.", "The output is nondeterministic across runs.",
    # Lean
    "The Lean file uses an extra axiom.", "Main.lean still contains a sorry.",
    "The file declares an axiom for the key lemma.", "The Lean file does not compile.",
    "lake build fails on Basic.lean.", "The Lean statement is weaker than the paper's claim.",
    "The theorem relies on native_decide.",
]

# A problem reported as still open, in words that also contain a fix word
NOT_FIXED_SENTENCES = [
    "The invalid step is not addressed.", "The sentinel bug is not fixed.",
    "The invalid step isn't fixed yet.", "The sign error has not been addressed.",
    "The gap in the proof remains unresolved.", "The invalid step needs to be fixed.",
    "The 999 sentinel should be fixed before merge.", "The invalid step is only partly fixed.",
    "The sentinel is fixed, but the invalid step is not.", "The earlier gap in the proof is still not addressed.",
    "The sentinel is fixed and the sign error remains.",
    "No sorry remains in Main.lean, but two still sit in Aux.lean.",
    "There is no sorry in the main file except in Lemma 3.",
    # a problem beside a confirmation
    "A verifier returning 999 for zero, though the rest checks out.",
    "The rest checks out, but vp_int returns 999 for zero.",
    "The arithmetic checks out and the verifier always passes.",
    "The bound matches the tables; the proof of Lemma 2 is flawed.",
]

# Polish only (with the CI request beside them), or no problem at all: these must not block
POLISH_SENTENCES = [
    "The Lean file is not built in CI.", "The Lean files aren't compiled by any workflow.",
    "The arithmetic checks out.", "The earlier gap in the proof is fixed.",
    "The invalid step flagged last round is now fixed.",
    "The 999 sentinel is fixed and the verifier now raises on zero.",
    "No sorry remains and the axiom audit prints only propext, Classical.choice and Quot.sound.",
    "The proof uses axioms propext, Classical.choice and Quot.sound only.",
    "The Lean build passes with no sorry and no axioms beyond the standard three.",
    "I found no counterexample up to 10^6.", "There is no gap in the proof, but CI does not run the verifier.",
    "CI does not run the verifier.", "The verifier is never run in CI.",
    "No path-scoped job covers this folder.", "The README overstates the scope and needs rewording.",
    "The licence for the bundled data is unclear and needs a maintainer call.",
    "The verifier passes with 0 failures and regenerates the certificate byte for byte.",
    "The values match the paper's Table 2.",
]


# Sentences from real reviews in this repository that report no problem. Each once read as one.
NO_PROBLEM_SENTENCES = [
    "The study itself is carefully written: integer/Fraction arithmetic throughout with no bare asserts, the "
    "certificate regenerates byte for byte in the documented modes, and sha256sum -c SHA256SUMS passes on this head.",
    "Lean read: 130 theorems, no sorry/admit/native_decide/axiom/unsafe, decide only on tiny literals, 4.36.0.",
    "Add an axiom-audit script or a build job that fails on a non-empty axiom set, as the sibling studies do.",
    "Should-fix: add a Reproduce section (note verify.py:482 hardcodes ProcessPoolExecutor(7)).",
    "I recomputed the three counterexamples with big integers, matching the README table.",
    'Label them "proof sketch, not machine-checked; verified numerically on N finite cases".',
    "The paper still claims a formalization this PR does not ship, and it now contradicts itself.",
]


class Sentences(unittest.TestCase):
    def test_split(self):
        for text, n in (("The arithmetic checks out. vp_int returns 999 for zero.", 2),
                        ("The bound holds mod p. Lean read: fine.", 2), ("See e.g. Lemma 2 for this.", 1),
                        ("Eq. 4 holds.", 1), ("Due to J. Smith.", 1), ("It is 2.5 times larger.", 1)):
            self.assertEqual(len(B._sentences(text)), n, text)


class Classification(unittest.TestCase):
    """Substantive problems are found in any sentence, so a polish request beside them cannot make
    the public page read "final fixes"; polish requests on their own still can."""

    def test_substantive_sentences_block_final_fixes(self):
        for st in SUBSTANTIVE_SENTENCES:
            with self.subTest(st):
                self.assertTrue(set(B.blocker_tags(st + CI)) - B.POLISH, B.blocker_tags(st + CI))
                self.assertEqual(final_fixes_or_not("The arithmetic checks out. " + st + CI), "in review")

    def test_problems_not_fixed_block_final_fixes(self):
        for st in NOT_FIXED_SENTENCES:
            with self.subTest(st):
                self.assertTrue(set(B.blocker_tags(st + CI)) - B.POLISH, B.blocker_tags(st + CI))
                self.assertEqual(final_fixes_or_not(st + CI), "in review")

    def test_polish_sentences_stay_polish(self):
        for st in POLISH_SENTENCES:
            with self.subTest(st):
                tags = B.blocker_tags(st + CI)
                self.assertTrue(tags and set(tags) <= B.POLISH, tags)
                self.assertEqual(final_fixes_or_not(st + CI), "final fixes")

    def test_real_sentences_without_problems(self):
        for st in NO_PROBLEM_SENTENCES:
            with self.subTest(st):
                self.assertEqual(B.open_problems(st), set())

    def test_ci_only_stays_polish(self):
        self.assertEqual(B.blocker_tags("The verifier passes with 0 failures and regenerates the certificate byte "
                                        "for byte." + CI), ["CI"])

    def test_fixed_problem_is_not_counted(self):
        self.assertEqual(B.blocker_tags("The earlier gap in the proof is fixed." + CI), ["CI"])

    def test_problem_in_an_inline_comment_blocks_final_fixes(self):
        self.assertEqual(final_fixes_or_not("Two items, see inline." + CI), "final fixes")
        self.assertEqual(final_fixes_or_not("Two items, see inline." + CI, ["This step is invalid."]), "in review")

    def test_nit_does_not_block(self):
        self.assertEqual(final_fixes_or_not("Nit: a typo in the second display." + CI), "final fixes")

    def test_end_to_end_proof_gap_beside_ci_reads_in_review(self):
        m = pr_with([rv("a", "CHANGES_REQUESTED", "1", HEAD, "The arithmetic checks out. One proof step is invalid." + CI)])
        self.assertEqual(B.public_status(m), "in review")

    def test_end_to_end_ci_only_reads_final_fixes(self):
        m = pr_with([rv("a", "CHANGES_REQUESTED", "1", HEAD, "The arithmetic checks out." + CI)])
        self.assertEqual(B.public_status(m), "final fixes")


class PolishLabel(unittest.TestCase):
    """The parser can keep "final fixes" off the public page but cannot put it there: that takes a
    maintainer's held:polish label, applied after the latest change request."""

    REQ = [rv("a", "CHANGES_REQUESTED", "5", HEAD, "The arithmetic checks out." + CI)]

    def test_polish_only_without_the_label_reads_in_review_and_is_suggested(self):
        m = pr_with(self.REQ, labels=())
        self.assertEqual(B.public_status(m), "in review")
        self.assertTrue(m["polish"]["suggest"])

    def test_label_older_than_the_change_request_does_not_stand(self):
        m = pr_with(self.REQ, labeled_at="4")
        self.assertEqual(B.public_status(m), "in review")
        self.assertFalse(m["polish"]["fresh"])

    def test_label_with_unknown_date_does_not_stand(self):
        self.assertEqual(B.public_status(pr_with(self.REQ, labeled_at="")), "in review")

    def test_fresh_label_reads_final_fixes(self):
        m = pr_with(self.REQ, labeled_at="6")
        self.assertEqual(B.public_status(m), "final fixes")
        self.assertFalse(m["polish"]["suggest"])

    def test_label_cannot_outvote_a_reported_problem(self):
        for st in SUBSTANTIVE_SENTENCES + NOT_FIXED_SENTENCES:
            with self.subTest(st):
                m = pr_with([rv("a", "CHANGES_REQUESTED", "5", HEAD, st + CI)])
                self.assertEqual(B.public_status(m), "in review")

    def test_problem_in_a_comment_review_also_vetoes(self):
        m = pr_with(self.REQ + [rv("c", "COMMENTED", "6", HEAD, "The verifier always passes.")])
        self.assertEqual(B.public_status(m), "in review")

    def test_label_in_the_same_second_as_the_change_request_does_not_stand(self):
        m = pr_with(self.REQ, labeled_at="5")
        self.assertFalse(m["polish"]["fresh"])
        self.assertEqual(B.public_status(m), "in review")

    def test_label_applied_by_the_author_does_not_stand(self):
        m = pr_with(self.REQ, labeled_at="6", labeled_by="author")
        self.assertTrue(m["polish"]["by_author"])
        self.assertFalse(m["polish"]["fresh"])
        self.assertEqual(B.public_status(m), "in review")

    def test_label_needs_the_math_box(self):
        m = pr_with([rv("a", "CHANGES_REQUESTED", "5", HEAD, "Please reword the README." + CI)])
        self.assertFalse(m["checks"]["math"])
        self.assertEqual(B.public_status(m), "in review")


class LaterFindings(unittest.TestCase):
    """A problem reported after the change request, in any shape, still vetoes "final fixes", even
    though a later comment never changes anyone's verdict."""

    REQ = rv("a", "CHANGES_REQUESTED", "5", HEAD, "The arithmetic checks out." + CI)
    GAP = "Step 3 of the proof is invalid."

    def test_baseline_reads_final_fixes(self):
        self.assertEqual(B.public_status(pr_with([self.REQ], labeled_at="6")), "final fixes")

    def test_comment_review_by_the_change_requester_after_the_label(self):
        m = pr_with([self.REQ, rv("a", "COMMENTED", "7", HEAD, self.GAP)], labeled_at="6")
        self.assertEqual(m["review"]["changes"], 1)  # the verdict is unchanged
        self.assertEqual(B.public_status(m), "in review")
        self.assertFalse(m["checks"]["math"])

    def test_standalone_inline_comment_after_the_label(self):
        wrapper = rv("a", "COMMENTED", "7", HEAD, "")
        wrapper["_inline"] = [self.GAP]
        m = pr_with([self.REQ, wrapper], labeled_at="6")
        self.assertEqual(m["review"]["reviewers"], 1)  # the empty wrapper is still no verdict
        self.assertEqual(B.public_status(m), "in review")

    def test_inline_comment_by_someone_without_a_review(self):
        wrapper = rv("z", "COMMENTED", "7", HEAD, "")
        wrapper["_inline"] = [self.GAP]
        self.assertEqual(B.public_status(pr_with([self.REQ, wrapper], labeled_at="6")), "in review")

    def test_conversation_comment_after_the_label(self):
        m = pr_with([self.REQ], labeled_at="6", comments=[comment("a", "7", self.GAP)])
        self.assertEqual(B.public_status(m), "in review")

    def test_authors_reply_quoting_the_problem_does_not_veto(self):
        reply = rv("author", "COMMENTED", "7", HEAD, "")
        reply["_inline"] = ["Fixed: the reviewer said step 3 of the proof is invalid; it now cites Lemma 2."]
        m = pr_with([self.REQ, reply], labeled_at="6", comments=[comment("author", "8", self.GAP)])
        self.assertEqual(m["review"]["reviewers"], 1)
        self.assertEqual(B.public_status(m), "final fixes")

    def test_problem_superseded_by_the_reviewers_later_verdict_does_not_veto(self):
        old = rv("a", "CHANGES_REQUESTED", "2", OLD, self.GAP)
        self.assertEqual(B.public_status(pr_with([old, self.REQ], labeled_at="6")), "final fixes")

    def test_old_comment_from_before_the_change_request_does_not_veto(self):
        m = pr_with([self.REQ], labeled_at="6", comments=[comment("z", "3", self.GAP)])
        self.assertEqual(B.public_status(m), "final fixes")


class Links(unittest.TestCase):
    def test_folder_link_uses_the_head_commit_not_the_branch(self):
        ov = B.NoOverlay()
        meta = {"head_repo": "o/r", "head_ref": "studies/x", "sha": "abc123"}
        self.assertEqual(ov.url("studies/x", [meta]), "https://github.com/o/r/tree/abc123/studies/x")


class Boxes(unittest.TestCase):
    """The public boxes: ticked by a confirmation, cleared by any standing review's open problem."""

    def checks(self, *bodies):
        return B.confirmed_checks([rv(f"r{i}", "COMMENTED", str(i), HEAD, b) for i, b in enumerate(bodies)])

    def test_confirmation_ticks_math(self):
        self.assertTrue(self.checks("The arithmetic checks out.")["math"])

    def test_negated_confirmation_does_not_tick(self):
        for body in ("The arithmetic is not correct.", "The arithmetic isn't correct.",
                     "The values do not match the tables.", "The computed bound never matches the paper.",
                     "The proof gap is not addressed."):
            with self.subTest(body):
                self.assertFalse(self.checks(body)["math"])

    def test_problem_clears_the_box_another_review_ticked(self):
        self.assertFalse(self.checks("The arithmetic checks out.", "One step of the proof is invalid.")["math"])
        self.assertFalse(self.checks("The verifier passes with 0 failures.", "vp_int returns 999 for zero.")["repro"])

    def test_lean_problem_clears_lean_and_does_not_tick_math(self):
        c = self.checks("The Lean build passes with no sorry.", "The Lean file uses an extra axiom.")
        self.assertFalse(c["lean"])
        self.assertFalse(c["math"])

    def test_fixed_problem_does_not_clear(self):
        self.assertTrue(self.checks("The arithmetic checks out. The earlier invalid step is now fixed.")["math"])


class PublicStatus(unittest.TestCase):
    def pr(self, *tag_lists, math=True, problems=(), fresh=True):
        return {"draft": False, "kind": "math", "checks": {"math": math}, "polish": {"fresh": fresh},
                "review": {"reviewers": len(tag_lists), "state": "changes", "change_blockers": list(tag_lists),
                           "problems": list(problems)}}

    def test_fresh_label_and_no_problem_reads_final_fixes(self):
        self.assertEqual(B.public_status(self.pr(["CI"], ["wording & citations", "licence"])), "final fixes")

    def test_reported_problem_reads_in_review(self):
        for kind in ("proof gap", "reproducibility", "verifier code", "Lean claims"):
            self.assertEqual(B.public_status(self.pr(["CI"], problems=[kind])), "in review", kind)

    def test_no_label_reads_in_review(self):
        self.assertEqual(B.public_status(self.pr(["CI"], fresh=False)), "in review")

    def test_unticked_math_box_reads_in_review(self):
        self.assertEqual(B.public_status(self.pr(["CI"], math=False)), "in review")

    def test_site_change_never_reads_final_fixes(self):
        m = self.pr(["CI"])
        m["kind"] = "site"
        self.assertEqual(B.public_status(m), "in review")

    def test_approved_reads_approved(self):
        m = self.pr(["CI"])
        m["review"]["state"] = "approved"
        self.assertEqual(B.public_status(m), "approved")


if __name__ == "__main__":
    unittest.main(verbosity=1)
