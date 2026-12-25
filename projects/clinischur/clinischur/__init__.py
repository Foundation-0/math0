"""CliniSchur: confounder-whitened assay-panel design, bedside triage and information audits.

Statistical design software for research. It is not a medical device.
"""

from .assay_optimizer import (
    AssayProblem,
    PanelDesign,
    SchurState,
    design_budget,
    design_panel,
    greedy,
    information,
    lazy_greedy,
    swap_refine,
)
from .grounding_audit import AuditReport, LogForm, audit, rank_followups
from .nuisance import (
    estimate_nuisance,
    estimate_signal,
    known_nuisance,
    ledoit_wolf,
    select_nuisance_estimator,
)
from .triage import TriageEngine, TriageModel, rollout

__version__ = "0.1.0"

__all__ = [
    "AssayProblem", "AuditReport", "LogForm", "PanelDesign", "SchurState", "TriageEngine",
    "TriageModel", "audit", "design_budget", "design_panel", "estimate_nuisance",
    "estimate_signal", "greedy", "information", "known_nuisance", "lazy_greedy", "ledoit_wolf",
    "rank_followups", "rollout", "select_nuisance_estimator", "swap_refine",
]
