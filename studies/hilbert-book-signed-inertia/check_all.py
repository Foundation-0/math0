#!/usr/bin/env python3
"""Rebuild and kernel-verify every Lean 4.36.0 module in this study from scratch.

Compiles all 22 modules with `lean -DwarningAsError=true`, runs `leanchecker -v`
on each compiled `.olean`, scans all sources for forbidden tokens
(`sorry|admit|native_decide|unsafe|^axiom`), and independently audits `#print axioms`
for every named theorem in the final environment.

Note: the theorem enumeration matches non-`private` `theorem`/`lemma` declarations only (private
names are not addressable from the final environment); `private` declarations are therefore
covered only through the public theorems that depend on them.
"""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory


LANES = [
    ["CatZeroCone", "DazeCounting"],
    ["StarPick", "PickDet", "PickPhase", "StarInertia", "Fourteen", "PickInertiaWinding"],
    ["BookPath", "BookMetric", "BookSupport", "Book", "BookStar", "SignedBarrier"],
    ["FoldDefect", "Apex", "FoldStar", "StarBorder"],
]
TAIL = ["BookMaster", "BookMinimum", "HilbertBookMaster", "TiltedSharp"]
ORDER = ["CatZeroCone", "DazeCounting"] + sum(LANES[1:], []) + TAIL


def find_tool(name: str, explicit: str | None) -> Path:
    if explicit:
        return Path(explicit)
    candidate = Path.home() / ".elan/toolchains/leanprover--lean4---v4.36.0/bin" / name
    if candidate.is_file():
        return candidate
    found = shutil.which(name)
    if found:
        return Path(found)
    raise SystemExit(f"Could not locate {name}; pass --{name} or add it to PATH.")


def collect_mathlib_paths(study_root: Path, mathlib_root: str | None) -> list[Path]:
    paths: list[Path] = []
    roots = [Path(mathlib_root)] if mathlib_root else [study_root]
    for base in roots:
        for sub in [base / ".lake/build/lib/lean", *sorted((base / ".lake/packages").glob("*/.lake/build/lib/lean"))]:
            if sub.is_dir():
                paths.append(sub)
    existing = os.environ.get("LEAN_PATH", "")
    for part in existing.split(os.pathsep):
        if part and Path(part).is_dir():
            paths.append(Path(part))
    return paths


def main(argv: list[str]) -> int:
    ap = argparse.ArgumentParser(description="Verify all Lean modules in hilbert-book-signed-inertia.")
    ap.add_argument("--mathlib-root", help="Directory whose .lake/packages contains built Mathlib oleans.")
    ap.add_argument("--lean", help="Path to lean binary.")
    ap.add_argument("--leanchecker", help="Path to leanchecker binary.")
    args = ap.parse_args(argv)

    study_root = Path(__file__).resolve().parent
    lean_dir = study_root / "lean"
    lean_bin = find_tool("lean", args.lean)
    checker_bin = find_tool("leanchecker", args.leanchecker)
    sysroot = lean_bin.resolve().parents[1]

    version = subprocess.check_output([lean_bin, "--version"], text=True).strip()
    print(version)

    sources = {f.stem: f for f in lean_dir.glob("*.lean")}
    if set(ORDER) != set(sources):
        raise SystemExit(f"Unexpected module inventory: {sorted(sources)} vs {sorted(ORDER)}")

    forbidden = re.compile(r"\b(sorry|admit|native_decide|unsafe)\b|^\s*axiom\b", re.M)
    names: list[str] = []
    counts: dict[str, int] = {}
    hashes: dict[str, str] = {}

    for mod in ORDER:
        src = sources[mod].read_text(encoding="utf-8")
        hashes[mod] = sha256(src.encode("utf-8")).hexdigest()
        m_forb = forbidden.search(src)
        if m_forb:
            raise SystemExit(f"Forbidden token in {mod} at offset {m_forb.start()}")
        scopes: list[str] = []
        names_here: list[str] = []
        for line in src.splitlines():
            s = line.strip()
            if s.startswith("namespace "):
                scopes.append(s.split()[1])
            elif re.fullmatch(r"(?:noncomputable )?section(?: \S+)?", s):
                scopes.append("")
            elif s == "end" or s.startswith("end "):
                if scopes:
                    scopes.pop()
            elif m := re.match(r"(?:@\[[^\]]+\]\s+)*(?:theorem|lemma)\s+(\S+)", s):
                names_here.append(".".join(x for x in scopes + [m.group(1)] if x))
        counts[mod] = len(names_here)
        names.extend(names_here)
        print(f"{mod:22s}  {counts[mod]:3d} theorems  sha256 {hashes[mod]}")

    if len(names) != len(set(names)):
        raise SystemExit("Duplicate theorem name detected.")
    print("Forbidden-token scan PASS")

    extra_paths = collect_mathlib_paths(study_root, args.mathlib_root)
    with TemporaryDirectory(prefix="hilbert_book_verify.") as tmp:
        out = Path(tmp)
        lean_path = [out, *extra_paths, sysroot / "lib/lean"]
        env = dict(os.environ, LEAN_SYSROOT=str(sysroot), LEAN_PATH=os.pathsep.join(map(str, lean_path)))

        def call(cmd: list[str | Path], stdin: str | None = None) -> str:
            p = subprocess.run(
                [str(c) for c in cmd],
                env=env,
                text=True,
                input=stdin,
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
            )
            if p.returncode != 0:
                print(p.stdout)
                raise SystemExit(f"Command failed ({p.returncode}): {cmd}")
            return p.stdout

        def build_group(group: list[str]) -> None:
            for mod in group:
                file = sources[mod]
                call([lean_bin, "-DwarningAsError=true", "-R", lean_dir, "-o", out / f"{mod}.olean", file])
                call([checker_bin, "-v", mod])
                print(f"PASS lean (-DwarningAsError=true) + leanchecker -v {mod}")

        # Build foundational dependencies first, then parallel lanes, then tail
        build_group(LANES[0])
        with ThreadPoolExecutor(max_workers=len(LANES) - 1) as pool:
            jobs = [pool.submit(build_group, g) for g in LANES[1:]]
            for job in jobs:
                job.result()
        build_group(TAIL)

        audit = "import TiltedSharp\nset_option pp.fullNames true\n"
        audit += "".join(f"#print axioms {n}\n" for n in names)
        report = call([lean_bin, "--stdin"], audit)
        seen: set[str] = set()
        deps: set[str] = set()
        for n, ax in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", report):
            seen.add(n)
            deps.update(s.strip() for s in ax.split(",") if s.strip())
        seen.update(re.findall(r"'([^']+)' does not depend on any axioms", report))
        if seen != set(names) or not deps <= {"propext", "Classical.choice", "Quot.sound"}:
            print(report)
            raise SystemExit(f"Axiom audit mismatch: diff={seen ^ set(names)}, deps={sorted(deps)}")

        for mod, file in sources.items():
            if sha256(file.read_bytes()).hexdigest() != hashes[mod]:
                raise SystemExit(f"Source modified during build: {mod}")

    print(f"PASS {len(ORDER)}/{len(ORDER)} modules, {len(seen)} audited theorems, axiom union {sorted(deps)}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
