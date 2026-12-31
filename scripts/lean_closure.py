#!/usr/bin/env python3
"""Follow Lean imports from a root module and report what a build of that root reaches.

Usage: scripts/lean_closure.py [options] MODULE...
  --base DIR     directory the module paths start from (default: lean)
  --local ROOTS  comma-separated top-level names whose sources live under --base (default: Math0)
  --allow ROOTS  comma-separated top-level names that may be imported from elsewhere; with this
                 option, an import of any other top-level name is an error
  --list         print the source file of every module reached, one per line
  --tracked      fail unless the files git tracks under the local roots are exactly the files reached

The count is printed to stderr as "N project modules, L lines, B bytes". Lines and bytes include
comments and blank lines, so the count measures source length and nothing else.

Only import headers are read, so no Lean toolchain and no Mathlib build are needed. Each module
is followed once.

Why math0 needs it: scripts/verify.sh builds the modules that lean/Math0.lean and
lean/Math0/Statements.lean import. A tracked file that neither root reaches is never elaborated,
so its audit never runs. `--tracked` turns that into an error in seconds.

Ported from checks/Closure.lean and scripts/check-imports.sh in bsd-further
(https://github.com/1337isnot1337/bsd-further, Apache-2.0), where the same count tracks the size
of a proof of the weak Birch and Swinnerton-Dyer conjecture. The original uses Lean's own header
parser. On that tree at commit 1446e4a this port reports the same 14,016 modules, 1,925,837 lines
and 73,680,086 bytes.
"""
from __future__ import annotations

import argparse
import os
import re
import subprocess
import sys

IMPORT = re.compile(r"(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?(\S+)$")


def strip_comments(src: str) -> str:
    """Remove nested block comments and line comments."""
    out, depth, i, n = [], 0, 0, len(src)
    while i < n:
        if src.startswith("/-", i):
            depth += 1
            i += 2
        elif depth and src.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth:
            i += 1
        elif src.startswith("--", i):
            while i < n and src[i] != "\n":
                i += 1
        else:
            out.append(src[i])
            i += 1
    return "".join(out)


def imports(src: str) -> list[str]:
    """The modules named in the import header. The header ends at the first other command."""
    found = []
    for line in strip_comments(src).split("\n"):
        line = line.strip()
        if not line or line in ("module", "prelude"):
            continue
        match = IMPORT.match(line)
        if not match:
            break
        found.append(match.group(1))
    return found


def source(base: str, module: str) -> str:
    return os.path.join(base, *module.split(".")) + ".lean"


def count_lines(src: str) -> int:
    """Newlines, plus one for a last line that has no newline."""
    return src.count("\n") + (1 if src and not src.endswith("\n") else 0)


def closure(base: str, roots: list[str], local: set[str], allow: set[str] | None = None) -> dict[str, str]:
    """Map every local module reached from `roots` to its source text."""
    seen: dict[str, str] = {}
    todo = list(reversed(roots))
    while todo:
        module = todo.pop()
        if module in seen:
            continue
        path = source(base, module)
        try:
            with open(path, encoding="utf-8", newline="") as f:
                src = f.read()
        except FileNotFoundError:
            raise SystemExit(f"error: {module} is imported but {path} does not exist")
        seen[module] = src
        for dep in imports(src):
            top = dep.split(".")[0]
            if top in local:
                todo.append(dep)
            elif allow is not None and top not in allow:
                raise SystemExit(f"error: unexpected dependency {dep} in {path}")
    return seen


def tracked_sources(base: str, local: set[str]) -> list[str]:
    """Files git tracks under the local roots, relative to `base`."""
    patterns = [p for root in sorted(local) for p in (f"{root}.lean", f"{root}/*.lean")]
    out = subprocess.run(["git", "-c", "core.quotePath=false", "ls-files", "--", *patterns], cwd=base,
                         capture_output=True, text=True, check=True).stdout
    return sorted(out.splitlines())


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("modules", nargs="+", metavar="MODULE")
    parser.add_argument("--base", default=os.path.join(os.path.dirname(os.path.dirname(
        os.path.abspath(__file__))), "lean"))
    parser.add_argument("--local", default="Math0")
    parser.add_argument("--allow")
    parser.add_argument("--list", action="store_true")
    parser.add_argument("--tracked", action="store_true")
    args = parser.parse_args(argv)
    local = set(args.local.split(","))
    allow = set(args.allow.split(",")) if args.allow is not None else None
    seen = closure(args.base, args.modules, local, allow)
    reached = sorted(os.path.relpath(source(args.base, m), args.base).replace(os.sep, "/") for m in seen)
    if args.list:
        print("\n".join(reached))
    lines = sum(count_lines(src) for src in seen.values())
    size = sum(len(src.encode("utf-8")) for src in seen.values())
    print(f"{len(seen)} project modules, {lines} lines, {size} bytes", file=sys.stderr)
    if args.tracked:
        tracked = tracked_sources(args.base, local)
        unreachable = sorted(set(tracked) - set(reached))
        untracked = sorted(set(reached) - set(tracked))
        for path in unreachable:
            print(f"error: {path} is tracked but no root module imports it, so it is never built",
                  file=sys.stderr)
        for path in untracked:
            print(f"error: {path} is imported but git does not track it", file=sys.stderr)
        if unreachable or untracked:
            return 1
        print(f"All {len(tracked)} tracked project modules are reachable. Proofs were not checked.",
              file=sys.stderr)
    return 0


if __name__ == "__main__":
    sys.exit(main())
