#!/usr/bin/env python3
"""Static (non-compiling) audit of the Navier-Stokes Lean tree.

usage: python3 -I -B audit_ns_lean_static.py --repo-root LEAN_ROOT [--closure-root DIR] [--jobs N]

LEAN_ROOT     repository root or lean/ directory containing OAI/ and ComparatorChallenges/
--closure-root optional second directory containing an OAI/ tree of the same commit.
              Its files are used ONLY to complete the import closure and to locate
              solution files that are not in the staged checkout.

What this can and cannot show. It tokenises Lean source (nested comments, strings and
character literals removed) and compares text. It does not elaborate or type-check.
An absence of forbidden tokens is necessary, not sufficient, for an axiom-free proof;
only `#print axioms` / the Comparator kernel replay settles that. Exit status is nonzero
when a check marked REQUIRED fails.
"""
import argparse
import collections
import concurrent.futures
import functools
import json
import os
import re
import sys

SCOPE = os.path.join("OAI", "MathematicalPhysics", "NavierStokes")
WORDS = ["sorry", "admit", "axiom", "unsafe", "implemented_by", "native_decide", "extern"]
EXTRA = ["sorryAx", "ofReduceBool", "reduceBool", "trustCompiler", "bv_decide", "csimp",
         "opaque", "partial", "elab", "elab_rules", "macro", "macro_rules", "syntax",
         "initialize", "run_cmd", "run_elab", "run_meta", "modifyEnv", "setEnv",
         "addDecl", "addDeclCore", "addDeclWithoutChecking", "lcProof", "unsafeCast",
         "proof_wanted", "instance_reducible"]
HARD = [w for w in WORDS if w != "admit"] + [
    "sorryAx", "ofReduceBool", "reduceBool", "trustCompiler", "bv_decide", "addDecl",
    "addDeclCore", "addDeclWithoutChecking", "lcProof", "unsafeCast", "setEnv"]
TOK = re.compile(
    r"--[^\n]*|/-|-/|\"(?:\\.|[^\"\\])*\"|(?<![\w'!?\u2080-\u209c])'(?:\\[^\n']+|[^\\\n'])'", re.S)
ANY_WORD = re.compile(r"(?<![\w.'])(" + "|".join(sorted(WORDS + EXTRA, key=len, reverse=True)) + r")(?![\w'])")
ANY_RAW = re.compile(r"\b(" + "|".join(WORDS) + r")\b")
ADMIT_TACTIC = re.compile(r"(?:^|\bby\b|;|=>|\u00b7|\bthen\b|\belse\b)[ \t]*admit[ \t]*(?:$|;|\))", re.M)
SKIP_TC = re.compile(r"\bdebug\.\w+|\bskipKernelTC\b")
IMPORT = re.compile(r"^[ \t]*(?:public[ \t]+)?(?:meta[ \t]+)?import[ \t]+(?:all[ \t]+)?([^\s]+)", re.M)
OPAQUE = re.compile(r"(?<![\w.'])opaque\b")
SETOPT = re.compile(r"\bset_option[ \t]+([\w.]+)")


def strip(text):
    """Remove comments (nested), string bodies and char literals; keep newlines."""
    out, pos, depth = [], 0, 0
    for m in TOK.finditer(text):
        t, a = m.group(0), m.start()
        if a < pos:
            continue
        if depth:
            # strings/line comments have no meaning inside a block comment: rescan it by hand
            continue
        out.append(text[pos:a])
        if t.startswith("--"):
            pos = m.end()
        elif t == "/-":
            depth, i = 1, m.end()
            while depth:
                j, k = text.find("/-", i), text.find("-/", i)
                if k < 0:
                    raise ValueError("unterminated block comment")
                if 0 <= j < k:
                    depth, i = depth + 1, j + 2
                else:
                    depth, i = depth - 1, k + 2
            out.append(" " + "\n" * text.count("\n", a, i))
            pos = i
        elif t == "-/":
            pos = a
            out.append("-/")
            pos = m.end()
        else:
            out.append('""' + "\n" * t.count("\n") if t[0] == '"' else "' '")
            pos = m.end()
    out.append(text[pos:])
    return "".join(out)


@functools.lru_cache(maxsize=None)
def stripped(path):
    return strip(read(path))


def read(path):
    with open(path, encoding="utf-8") as fh:
        return fh.read()


def scan(job):
    path, rel = job
    text = read(path)
    code = strip(text)
    hits = {}
    for m in ANY_WORD.finditer(code):
        hits.setdefault(m.group(1), []).append(code.count("\n", 0, m.start()) + 1)
    bodyless = 0
    for m in OPAQUE.finditer(code):
        # a bodyless opaque would rely only on an Inhabited instance; count for the record
        nxt = re.compile(r"\n\s*\n").search(code, m.end())
        if ":=" not in code[m.end():nxt.start() if nxt else len(code)]:
            bodyless += 1
    return dict(rel=rel, lines=text.count("\n"), bytes=len(text.encode("utf-8")), hits=hits,
                raw=collections.Counter(ANY_RAW.findall(text)),
                admit_tactic=len(ADMIT_TACTIC.findall(code)), skip=len(SKIP_TC.findall(code)),
                imports=IMPORT.findall(code), opts=SETOPT.findall(code), bodyless=bodyless)


def walk(root, sub):
    for d, dirs, files in os.walk(os.path.join(root, sub)):
        dirs.sort()
        for f in sorted(files):
            if f.endswith(".lean"):
                p = os.path.join(d, f)
                yield p, os.path.relpath(p, root)


def module(rel):
    return rel[:-5].replace(os.sep, ".")


def modpath(root, mod):
    return os.path.join(root, *mod.split(".")) + ".lean"


def norm(s):
    s = s.replace("\u2207\u2b1d", "divergence")          # challenge-only notation
    s = re.sub(r"\s+", " ", s)
    s = re.sub(r"\s*([()\[\]{},:])\s*", r"\1", s)
    return s.strip()


HEAD = (r"(?:^|\n)[ \t]*(?:@\[[^\]]*\][ \t\n]*)*(?:public[ \t]+|protected[ \t]+|private[ \t]+|noncomputable\s+)*"
        r"(theorem|lemma|def|structure|abbrev|inductive|class)[ \t\n]+")
NEXT = re.compile(r"\n(?=[ \t]*(?:@\[|public\b|protected\b|private\b|noncomputable\b|theorem\b|lemma\b|def\b|"
                  r"structure\b|abbrev\b|inductive\b|class\b|instance\b|end\b|section\b|namespace\b|open\b|"
                  r"variable\b|local\b|scoped\b|omit\b|include\b|attribute\b|set_option\b))")


def declaration(code, short, statement_only):
    """Text of a declaration; for theorems only the statement, cut at a depth-0 ':='."""
    m = re.search(HEAD + r"(?:[\w.]*\.)?" + re.escape(short) + r"(?![\w.'])", code)
    if not m:
        return None
    i, depth = m.end(), 0
    if statement_only:
        while i < len(code):
            c = code[i]
            if c in "([{\u27e8":
                depth += 1
            elif c in ")]}\u27e9":
                depth -= 1
            elif depth == 0 and code.startswith(":=", i):
                return norm(code[m.end():i])
            i += 1
        return None
    e = NEXT.search(code, m.end())
    return m.group(1) + " " + norm(code[m.end():e.start() if e else len(code)])


def main(argv):
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--repo-root", required=True, help="repository root or lean/ directory containing OAI/ and ComparatorChallenges/")
    parser.add_argument("--closure-root", help="additional checkout for missing imports")
    parser.add_argument("--jobs", type=int, default=4)
    args = parser.parse_args(argv[1:])
    root, extra, jobs = args.repo_root, args.closure_root, args.jobs
    if os.path.isdir(os.path.join(root, "lean", "ComparatorChallenges")):
        root = os.path.join(root, "lean")
    if extra and os.path.isdir(os.path.join(extra, "lean", "OAI")):
        extra = os.path.join(extra, "lean")
    failures = []

    def check(name, ok, detail="", required=True):
        tag = "PASS" if ok else ("FAIL" if required else "NOTE")
        print(f"[{tag}] {name}" + (f" -- {detail}" if detail else ""))
        if required and not ok:
            failures.append(name)

    files = list(walk(root, SCOPE))
    with concurrent.futures.ProcessPoolExecutor(max_workers=jobs) as pool:
        recs = list(pool.map(scan, files, chunksize=64))
    print("== 1. Token census: " + SCOPE)
    print(f"files {len(recs)}  lines {sum(r['lines'] for r in recs)}  bytes {sum(r['bytes'] for r in recs)}")
    print("token            code   raw(incl. comments/strings)")
    code = collections.Counter()
    for r in recs:
        for w, ls in r["hits"].items():
            code[w] += len(ls)
    for w in WORDS:
        print(f"{w:<16}{code[w]:>5}{sum(r['raw'][w] for r in recs):>6}")
    print("other metaprogramming / trust-relevant tokens in code:")
    print("  " + ", ".join(f"{w}={code[w]}" for w in EXTRA))
    for w in ("admit", "opaque", "modifyEnv", "initialize"):
        for r in recs:
            for ln in r["hits"].get(w, []):
                src = read(os.path.join(root, r["rel"])).split("\n")[ln - 1].strip()
                print(f"  {w} @ {os.path.relpath(r['rel'], SCOPE)}:{ln}: {src[:110]}")
    opts = collections.Counter(o for r in recs for o in r["opts"])
    print("  set_option: " + ", ".join(f"{k}={v}" for k, v in sorted(opts.items())))
    for w in HARD:
        check(f"no `{w}` in code", code[w] == 0, str(code[w]))
    check("`admit` never in tactic position", sum(r["admit_tactic"] for r in recs) == 0,
          f"{code['admit']} hits are all identifiers/fields")
    check("no debug.* option / kernel-skipping", sum(r["skip"] for r in recs) == 0)
    check("every `opaque` carries a value", sum(r["bodyless"] for r in recs) == 0)

    # ---- comparator statements
    print("== 2. Comparator challenge vs solution statements")
    cdir = os.path.join(root, "ComparatorChallenges")
    std = {"propext", "Quot.sound", "Classical.choice"}
    names = sorted(f for f in os.listdir(cdir)
                   if f.endswith(".json") and f.startswith(("NavierStokes", "Euler")))
    for f in names:
        with open(os.path.join(cdir, f), encoding="utf-8") as fh:
            cfg = json.load(fh)
        ch = strip(read(modpath(root, cfg["challenge_module"])))
        n_sorry = sum(1 for m in ANY_WORD.finditer(ch) if m.group(1) == "sorry")
        print(f"-- {f}: nanoda={cfg['enable_nanoda']} theorems={len(cfg['theorem_names'])} challenge `sorry`={n_sorry}")
        check(f"{f}: permitted axioms standard", set(cfg["permitted_axioms"]) == std)
        check(f"{f}: challenge sorries = listed theorems", n_sorry == len(cfg["theorem_names"]),
              f"{n_sorry} vs {len(cfg['theorem_names'])}", required=f == "NavierStokes.json")
        sol, stack, seen, todo = {}, [cfg["solution_module"]], set(), set(cfg["theorem_names"])
        while stack:
            m = stack.pop(0)
            if m in seen or not m.startswith("OAI"):
                continue
            seen.add(m)
            p = modpath(root, m)
            if not os.path.exists(p) and extra:
                p = modpath(extra, m)
            if os.path.exists(p):
                sol[m] = stripped(p)
                todo = {t for t in todo if not declaration(sol[m], t.rsplit(".", 1)[1], True)}
                if not todo:
                    break                                 # every listed statement located
                stack = IMPORT.findall(sol[m]) + stack if len(seen) < 60 else stack
        main_mod = sol.get(cfg["solution_module"])
        if main_mod is None:
            check(f"{f}: solution module present", False,
                  cfg["solution_module"] + " not in staged checkout", required=False)
            continue
        for full in cfg["theorem_names"]:
            short = full.rsplit(".", 1)[1]
            a, b = declaration(ch, short, True), None
            for m in [cfg["solution_module"]] + sorted(sol):
                b = declaration(sol[m], short, True) if m in sol else None
                if b is not None:
                    where = m
                    break
            check(f"{f}: {short}: statement text identical", a is not None and a == b,
                  where if b is not None else "not found", required=f == "NavierStokes.json")
        if f == "NavierStokes.json":
            mill = {}
            for p, rel in walk(root, os.path.join(SCOPE, "Millennium")):
                mill[module(rel)] = stripped(p)
            mill[cfg["solution_module"]] = main_mod
            for d in ["divergence", "IsOnePeriodic", "InitialVelocityCondition",
                      "InitialVelocityConditionDecay", "InitialVelocityConditionPeriodic",
                      "ForceCondition", "ForceConditionDecay", "ForceConditionPeriodic",
                      "NavierStokesExistenceAndSmoothness", "NavierStokesExistenceAndSmoothnessRn",
                      "NavierStokesExistenceAndSmoothnessPeriodic"]:
                a = declaration(ch, d, False)
                bs = [(m, declaration(s, d, False)) for m, s in sorted(mill.items())]
                bs = [(m, b) for m, b in bs if b is not None]
                check(f"def {d}: body identical", a is not None and len(bs) == 1 and bs[0][1] == a,
                      bs[0][0] if bs else "not found")

    # ---- import closure
    print("== 3. Import closure of the four Clay theorems")
    recmap = {module(r["rel"]): r for r in recs}
    entry = "OAI.MathematicalPhysics.NavierStokes.Millennium"
    seen, stack, missing, third = set(), [entry], set(), collections.Counter()
    ext = {}
    while stack:
        m = stack.pop()
        if m in seen or m in missing:
            continue
        if m in recmap:
            seen.add(m)
            stack += recmap[m]["imports"]
        elif m.split(".")[0] == "OAI":
            p = modpath(extra, m) if extra else ""
            if extra and os.path.exists(p):
                ext[m] = scan((p, m))
                seen.add(m)
                stack += ext[m]["imports"]
            else:
                missing.add(m)
        else:
            third[m.split(".")[0]] += 1
    inside = [m for m in seen if m in recmap]
    layer = collections.Counter(m.split(".")[3] for m in inside)
    print(f"inside staged tree: {len(inside)} of {len(recs)} files; lines {sum(recmap[m]['lines'] for m in inside)}")
    print("  by layer: " + ", ".join(f"{k}={v}" for k, v in sorted(layer.items(), key=lambda t: (-t[1], t[0]))))
    print(f"OAI modules outside the staged tree: scanned {len(ext)}, unavailable {len(missing)}")
    if ext:
        tot = collections.Counter()
        for r in ext.values():
            for w, ls in r["hits"].items():
                tot[w] += len(ls)
        print(f"  their lines {sum(r['lines'] for r in ext.values())}; " + ", ".join(f"{w}={tot[w]}" for w in WORDS))
        check("closure outside staged tree: no forbidden token", all(tot[w] == 0 for w in HARD))
        check("closure outside staged tree: no tactic `admit`", sum(r["admit_tactic"] for r in ext.values()) == 0)
    check("import closure fully available", not missing, f"{len(missing)} modules unscanned", required=False)
    print("third-party import roots: " + ", ".join(sorted(third)))
    check("only import roots besides OAI are Mathlib and core Lean", set(third) <= {"Mathlib", "Lean"})
    unused = [k for k in ("ViscosityControl", "ReturningProfiles") if layer.get(k, 0) <= 1]
    print("Paper V layers essentially absent from the Clay closure: " + ", ".join(unused))

    # ---- hypothesis-class discharge
    print("== 4. Class-valued theorem interfaces are discharged, not assumed")
    ns = os.path.join(root, SCOPE)
    solo = strip(read(os.path.join(ns, "Singularities", "Assembly", "Solo.lean")))
    kern = strip(read(os.path.join(ns, "Singularities", "Assembly", "Realization", "Links",
                                   "PotentialTheory", "Kernels.lean")))
    asm = strip(read(os.path.join(ns, "Singularities", "Assembly", "Assemble.lean")))
    ub = strip(read(os.path.join(ns, "ClassicalBreakdown", "UnforcedBreakdown.lean")))
    check("StableSingularityTheorem produced by realize_link", "realize_link StableCascade.mainAPI" in solo)
    check("Construction produced by realize_goal", "realize_goal Solo StableCascade.Construction" in solo)
    check("KernelTheory produced by realize_link", "BiotSavart.kernelTheory" in kern)
    check("unforced_breakdown takes no hypothesis",
          norm(ub.split("theorem unforced_breakdown")[1].split(":=")[0]) == ":UnforcedBreakdown")
    emitted = sorted(set(re.findall(r"elabCommand \(\u2190 `\(\s*(?:@\[[^\]]*\] )?(\w+)", asm)))
    check("realize_* commands emit only def/theorem/instance", set(emitted) <= {"def", "theorem", "instance"},
          ",".join(emitted))
    env = [ln.strip() for ln in asm.split("\n") if "modifyEnv" in ln]
    check("sole environment edit is addAlias", len(env) == 1 and "addAlias" in env[0])
    steps = len(re.findall(r"^realize_step\b", solo, re.M))
    print(f"realize_step commands in the final assembly file: {steps}")
    if extra:
        sep = strip(read(modpath(extra, "OAI.Analysis.AsymptoticField.SeparatedParameters.Definition")))
        seqm = strip(read(modpath(extra, "OAI.Analysis.AsymptoticField.Sequence")))
        check("parameter filter is NeBot (steps not vacuous)", "instance : NeBot separated" in sep)
        check("scale class has a model", "theorem exists_scale" in seqm)
    print(f"== RESULT: {'ALL REQUIRED CHECKS PASS' if not failures else 'FAILED: ' + '; '.join(failures)}")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
