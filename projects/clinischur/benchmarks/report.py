"""Markdown tables for the README, generated from ``results/*.json``.

    python -I -B benchmarks/report.py
"""

import json
import os

RESULTS = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "results")
LABEL = {
    "clinischur": "**CliniSchur**", "stepwise_lda": "stepwise LDA", "l1_logistic": "L1 logistic",
    "sparse_lda": "sparse LDA", "univariate_auc": "univariate AUC", "mrmr_quotient": "mRMR (quotient)",
    "mrmr_difference": "mRMR (difference)", "d_optimal_unwhitened": "D-optimal, unwhitened",
    "known_covariance_bound": "known-parameter reference", "ablation_one_step_greedy": "ablation: one-step greedy",
    "ablation_unshrunk": "ablation: no shrinkage", "clinischur_budget": "**CliniSchur budget**",
    "univariate_per_dollar": "univariate per dollar", "stepwise_lda_per_dollar": "stepwise LDA per dollar",
    "l1_logistic_8": "L1 logistic, 8 assays",
    "static_full_panel": "all 30 assays at once", "static_schur_bundle": "fixed bundle, all at once",
    "cheap_first_one_by_one": "cheapest first, one by one", "cheap_first_tiers": "cheapest first, in tiers",
    "unwhitened_greedy": "unwhitened greedy", "unwhitened_choice_only": "unwhitened choice, whitened posterior",
    "fixed_schur_order": "fixed whitened order", "clinischur_adaptive": "**CliniSchur adaptive**",
    "clinischur_dollars_only": "CliniSchur, dollars only", "clinischur_minutes_only": "CliniSchur, minutes only",
    "known_parameters_bound": "known-parameter reference",
}
SCENARIO = {
    "no_shift": "no shift at new sites", "batch_effects_normalised": "batch variance cut to 10%",
    "no_shared_nuisance": "no shared nuisance at all", "clean_signal_no_sentinels": "no heavily contaminated signal group",
    "sparse_nuisance": "nuisance shared by few assays",
    "confounded_discovery": "inflammation imbalance in discovery", "loading_drift_10pct": "10% loading drift",
    "loading_drift_30pct": "30% loading drift", "loading_drift_70pct": "70% loading drift",
    "no_calibration_samples": "no calibration samples", "tiny_study": "tiny study (90 + 90, no calibration)",
}
ORDER = ("clinischur", "stepwise_lda", "l1_logistic", "sparse_lda", "d_optimal_unwhitened", "univariate_auc",
         "mrmr_quotient", "mrmr_difference")


def _load(name):
    with open(os.path.join(RESULTS, name + ".json"), encoding="utf-8") as fh:
        return json.load(fh)


def _table(head, rows):
    lines = ["| " + " | ".join(head) + " |", "| :--- |" + " ---: |" * (len(head) - 1)]
    return "\n".join(lines + ["| " + " | ".join(r) + " |" for r in rows])


def pct(v):
    return f"{100 * v:.1f}"


def _points(d):
    return f"{100 * d['diff']:+.1f} [{100 * d['lo']:+.1f}, {100 * d['hi']:+.1f}]"


def panel_table(b, k="16"):
    cell = b["primary"][k]
    rows = []
    for m in ORDER + ("known_covariance_bound", "ablation_one_step_greedy", "ablation_unshrunk"):
        c = cell[m]
        diff = c.get("clinischur_minus_this")
        rows.append([LABEL[m], pct(c["sens95"][0]), pct(c["sens98"][0]), f"{c['auc'][0]:.3f}", f"{c['brier'][0]:.3f}",
                     f"${c['cost'][0]:.0f}", f"{c['working_reference'][0]:.1f}", _points(diff["sens95"]) if diff else ""])
    return _table([f"{k} assays", "sens. at 95% spec.", "at 98% spec.", "AUC", "Brier", "cost", "working references",
                   "CliniSchur lead at 95% spec., points"], rows)


def size_table(b):
    sizes = ("4", "8", "12", "16")
    return _table(["sensitivity at 95% / 98% spec."] + [f"{k} assays" for k in sizes],
                  [[LABEL[m]] + [f"{pct(b['primary'][k][m]['sens95'][0])} / {pct(b['primary'][k][m]['sens98'][0])}"
                                 for k in sizes] for m in ORDER + ("known_covariance_bound",)])


def budget_table(b):
    return _table(["equal budget", "sens. at 95% spec.", "at 98% spec.", "AUC", "spent", "assays"],
                  [[LABEL[m], pct(c["sens95"][0]), pct(c["sens98"][0]), f"{c['auc'][0]:.3f}", f"${c['cost'][0]:.0f}",
                    f"{c['size'][0]:.1f}"] for m, c in
                   ((m, b["budget"][m]) for m in ("clinischur_budget", "stepwise_lda_per_dollar", "univariate_per_dollar",
                                                  "l1_logistic_8"))])


def scenario_table(b):
    names = ("clinischur", "stepwise_lda", "l1_logistic", "univariate_auc", "mrmr_quotient", "known_covariance_bound")
    rows = [["as in the main table"] + [pct(b["primary"]["16"][m]["sens95"][0]) for m in names]
            + [_points(b["primary"]["16"]["stepwise_lda"]["clinischur_minus_this"]["sens95"])]]
    for s, text in SCENARIO.items():
        c = b["scenarios"][s]["16"]
        rows.append([text] + [pct(c[m]["sens95"][0]) for m in names]
                    + [_points(c["stepwise_lda"]["clinischur_minus_this"]["sens95"])])
    return _table(["scenario, 16 assays"] + [LABEL[m] for m in names] + ["CliniSchur minus stepwise LDA"], rows)


def triage_table(b, view="matched"):
    rows = []
    for m in ("clinischur_adaptive", "fixed_schur_order", "unwhitened_choice_only", "unwhitened_greedy",
              "static_schur_bundle", "cheap_first_tiers", "cheap_first_one_by_one", "static_full_panel",
              "clinischur_dollars_only", "clinischur_minutes_only", "known_parameters_bound"):
        c = b["policies"][m][view]
        moved = b["policies"][m]["matched_shifted_site"]["miss_rate"][0]
        nominal = b["policies"][m]["same_threshold"]["miss_rate"][0]
        rows.append([LABEL[m], f"${c['dollars_mean'][0]:.0f}", f"{c['minutes_median'][0]:.0f}", f"{c['minutes_p90'][0]:.0f}",
                     pct(c["accuracy"][0]), pct(c["miss_rate"][0]), pct(c["false_rule_in"][0]), pct(c["unresolved"][0]),
                     pct(nominal), pct(moved)])
    return _table(["policy", "mean cost", "median min", "90th pct. min", "correct %", "missed %", "false rule-in %", "unresolved %",
                   "missed % at untuned 99%/95%", "missed % at shifted site"], rows)


def audit_table(b):
    text = {"ignores_follow_up": "ignores the follow-up", "best_single_call": "best single call",
            "four_level_risk": "four-level risk", "full_posterior": "preserves both inputs"}
    rows = []
    for m, label in text.items():
        c = b["grounded"][m]
        rows.append([label] + [f"{c[q]:.4f}" for q in ("gain", "I(X;E|Y)", "I(X;Y,E|Z)")] + [c["bayes_error"]["Z"]])
    c = b["leaking_score"]
    rows.append(["uses the disease label (flagged)"] + [f"{c[q]:.4f}" for q in ("gain", "I(X;E|Y)", "I(X;Y,E|Z)")]
                + [c["bayes_error"]["Z"]])
    return _table(["score of (Y, E)", "gain over Y, nats", "I(X;E\\|Y)", "lost in the score", "exact Bayes error"], rows)


def tables():
    b1, b2, b3 = (_load(n) for n in ("bench1_liquid_biopsy", "bench2_icu_triage", "bench3_grounding_audit"))
    return [panel_table(b1), size_table(b1), budget_table(b1), scenario_table(b1), triage_table(b2), audit_table(b3)]


if __name__ == "__main__":
    print("\n\n".join(tables()))
