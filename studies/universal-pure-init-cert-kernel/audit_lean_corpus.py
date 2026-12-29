"""Deterministic declaration index and lexical proof census for the supplied sources."""
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re


def tactic_counts(code):
    """Census of standalone tokens, omitting dotted identifiers and attributes."""
    tokens = re.findall(r"(?<![\w.'])\b[a-z_]+\b(?![.'])", re.sub(r"@\[[^\]]*\]", "", code))
    freq = Counter(t for t in tokens if t in TACTICS)
    # Predicate-valued uses here have a parenthesized argument.
    term_decisions = len(re.findall(r"\bdecide\s*\(", code))
    freq["decide"] -= term_decisions
    return dict(+freq), term_decisions

ROOT = Path(__file__).resolve().parent
# The first field names a declaration at the verification boundary.
# These annotations are a manual reading of the pinned texts.
BOUNDARY = {
    "ClockWallObstructions": ("expansion_cap", "Ordered-field cap given the clock law", "Differential equations, geometry, entropy interpretation"),
    "ObserverFlockOperators": ("energy_monotone", "Cleared integer risk and energy identities", "Covariance model, eigenmodes, interpretation of scales"),
    "EquiangularFrames": ("welch", "Integer Gram bounds and finite examples", "Real normalization, general harmonic interpretation"),
    "RationalAbsIntSoundness": ("newton_retains", "Rational transfer and conditional root retention", "Parsing, analytic existence, actual divided differences"),
    "TensorLowerBounds": ("mm_lower", "Decomposition cost and a concrete minor", "Other search outputs, border rank and limiting arguments"),
    "OrthogonalDesigns": ("legendre_hadamard", "Conditional Gram, correlation and parity identities", "Construction search and external candidate tables"),
    "MooreBounds": ("multiplicityObstruction", "Walk counting and conditional degree list", "Spectral trace premises and graph datasets"),
    "RadiiPolynomial": ("radiiPolynomial", "Two scalar margins and conditional expectation bounds", "Analytic estimates, distant-pair positivity and window counts"),
    "SubspaceCoveringBounds": ("dualCertificate", "Incidence implications and embedded dual rows", "Incidence realizability and translation of geometric constraints"),
    "SphericalDesignsCert": ("fixed_unique", "Matrix bounds, uniqueness, moments and characters", "Specific enclosures, completeness and derivative estimates"),
    "FaultTolerantCircuit": ("css_ticks", "Binary propagation, order criterion and distance transfer", "Actual schedules, noise and fault catalogue completeness"),
    "FastMatMulCert": ("sparse335_exact", "Integer coefficient equality and transport to rings", "Search, novelty and optimality"),
    "ExplicitZetaPolynomials": ("fejer_riesz", "Correlation positivity and conditional dual bounds", "Analytic input on zeros, convergence and witness generation"),
}
TACTICS = set("""
apply assumption by_cases by_contra calc cases change clear congr constructor contradiction
decide exact exfalso funext grind grobner have induction intro intros let next
obtain omega rcases refine rename_i repeat revert rintro rw rwa show simp simp_all
simpa specialize split subst suffices trivial unfold generalize injection case all_goals
any_goals try skip ext dsimp exact_mod_cast aesop ring norm_num linarith
""".split())
FORBIDDEN = re.compile(r"\b(?:sorry|admit|axiom|axioms|native_decide|unsafe|implemented_by|extern|sorryAx)\b")
DECL = re.compile(r"(?m)^[ \t]*(?:@\[[^\]\n]*\]\s*)*(?P<mods>(?:(?:private|protected|noncomputable|local|partial)\s+)*)"
                  r"(?P<kind>theorem|lemma|def|abbrev|inductive|structure|class|instance|example)\b"
                  r"(?:[ \t]+(?P<name>[\w'.₀-₉]+))?")
PITFALLS = {
    "if_pos": r"\bif_pos\b", "if_neg": r"\bif_neg\b",
    "Int.ofNat_zero_le": r"\bInt\.ofNat_zero_le\b",
    "function_simp_candidates": r"\bsimp(?:a)?(?: only)?\s*\[[^\]]*?\b(?:ordinary|plus|shear|shift|pureTerm)\b",
    "nested_by_sequence": r":= by omega;",
}
PATTERNS = {
    "finite_fold": r"\b(?:total\w*|sum(?:Aux)?|foldr|foldl|score|dot|integrate)\b",
    "square": r"\^\s*2\b|\bsq_nonneg\b",
    "order": r"[≤≥]|(?<![<])<(?![;=])|(?<![=;])>", "modular": r"%|∣|\b(?:emod|dvd)\w*\b",
    "rational": r"\bRat\b", "integer": r"\bInt\b", "field": r"\bField\b",
    "finite_index": r"\bFin\b", "boolean": r"\bBool\b|\^\^",
    "kernel_decision": r"\bdecide\s*\+kernel\b", "simp_only": r"\bsimp(?:a)?\s+only\b",
    "permutation": r"\b(?:Perm|Nodup)\b",
}


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def locate(pattern):
    files = sorted(ROOT.parent.glob("*/" + pattern))
    require(len(files) == 1, f"expected one sibling input for {pattern}")
    return files[0]


def mask(text):
    """Preserve offsets and lines through nested comments, strings and line comments."""
    out = list(text)
    i = depth = 0
    quoted = False
    while i < len(text):
        start = i
        pair = text[i:i+2]
        if quoted:
            if text[i] == '"':
                quoted = False
            i += 2 if text[i] == '\\' else 1
        elif pair == '/-':
            depth += 1
            i += 2
        elif depth:
            if pair == '-/':
                depth -= 1
                i += 2
            else:
                i += 1
        elif pair == '--':
            i = text.find('\n', i)
            if i < 0:
                i = len(text)
        elif text[i] == '"':
            quoted = True
            i += 1
        else:
            i += 1
            continue
        for k in range(start, min(i, len(text))):
            if out[k] != '\n':
                out[k] = ' '
    require(not depth and not quoted, "unterminated comment or string")
    return ''.join(out)


def lines(code, regex):
    return [code.count("\n", 0, m.start()) + 1 for m in re.finditer(regex, code)]


def analyze(raw):
    text = raw.decode("utf-8")
    code = mask(text)
    require(re.findall(r"(?m)^\s*import\s+([^\n]+)", code) == ["Init"], "imports")
    require(not FORBIDDEN.search(code), "prohibited declaration or escape")
    decls = list(DECL.finditer(code))
    index = []
    for m in decls:
        if m["kind"] in ("theorem", "lemma"):
            require(m["name"], "unnamed theorem")
            index.append([code.count("\n", 0, m.start("kind")) + 1, m["name"], m["mods"].strip()])
    require(len(index) == len(re.findall(r"\b(?:theorem|lemma)\b", code)), "unindexed theorem")
    freq, term_decisions = tactic_counts(code)
    proof_styles = {
        "induction": {"induction"},
        "case_split": {"split", "cases", "by_cases", "rcases"},
        "rewrite_or_simplify": {"rw", "simp", "simpa", "simp_all", "unfold"},
        "grind_or_grobner": {"grind", "grobner"},
        "omega": {"omega"},
        "decision": {"decide"},
        "extensional": {"funext"},
    }
    styles = {k: [] for k in proof_styles}
    styles["kernel_decision"] = []
    for j, m in enumerate(decls):
        if m["kind"] not in ("theorem", "lemma"):
            continue
        stop = decls[j+1].start() if j+1 < len(decls) else len(code)
        block = code[m.start():stop]
        used, _ = tactic_counts(block)
        n = code.count("\n", 0, m.start("kind")) + 1
        for style, keys in proof_styles.items():
            if keys.intersection(used):
                styles[style].append(n)
        if re.search(PATTERNS["kernel_decision"], block):
            styles["kernel_decision"].append(n)
    return {
        "sha256": sha256(raw).hexdigest(), "bytes": len(raw), "lines": len(text.splitlines()),
        "code_lines": sum(bool(s.strip()) for s in code.splitlines()),
        "imports": ["Init"], "declarations": dict(Counter(m["kind"] for m in decls)),
        "proofs": len(index), "private": sum("private" in row[2] for row in index),
        "proof_index": index, "proof_style_lines": styles,
        "tactic_tokens": freq, "decide_terms": term_decisions,
        "patterns": {k: len(re.findall(v, code)) for k, v in PATTERNS.items()},
        "risk_lines": {k: lines(code, v) for k, v in PITFALLS.items()},
        "source_reports_uncompiled": "uncompiled_source" in text,
    }


def audit():
    entries = {}
    for name, (anchor, formal, external) in BOUNDARY.items():
        d = analyze(locate(name + ".lean").read_bytes())
        require(anchor in {p[1] for p in d["proof_index"]}, "missing boundary declaration")
        d["scope"] = dict(anchor=anchor, formal=formal, external=external)
        entries[name] = d
    coding = locate("*LEAN4_CODING_KERNEL_REPORT.md").read_bytes()
    require(b"uncompiled_source" in coding, "coding report changed")
    return {
        "proof_styles": {k: sum(len(d["proof_style_lines"][k]) for d in entries.values())
                         for k in next(iter(entries.values()))["proof_style_lines"]},
        "modules": entries,
        "coding_report": {"sha256": sha256(coding).hexdigest(), "status": "uncompiled_source",
                          "scope": "Ten Python replays. Rank-nullity bridge remains external."},
        "total": {k: sum(d[k] for d in entries.values()) for k in ("lines", "code_lines", "proofs", "private")},
        "tokens": dict(sum((Counter(d["tactic_tokens"]) for d in entries.values()), Counter())),
    }


def encode(obj):
    return json.dumps(obj, ensure_ascii=False, sort_keys=True, indent=2) + "\n"


if __name__ == "__main__":
    print(encode(audit()), end="")
