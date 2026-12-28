"""Axiom audit of the Lean package.

`--write` regenerates `lean/PrintAxioms.lean` with one `#print axioms` line for every theorem in
the sources. Without options the script checks that this file is complete, that the sources use
no forbidden keyword, and that `data/lean_axioms_receipt.txt` (the output of Lean on that file)
names every theorem and only the three standard axioms.
"""

import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LEAN = ROOT / "lean"
PACKAGE = "DiophantineReciprocity"
SCRIPT = LEAN / "PrintAxioms.lean"
RECEIPT = ROOT / "data" / "lean_axioms_receipt.txt"
PERMITTED = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN = ("sorry", "admit", "axiom", "unsafe", "implemented_by", "extern", "native_decide",
             "partial", "private", "opaque", "csimp", "ofReduceBool", "trustCompiler",
             "skipKernelTC", "set_option", "lemma")


def fail(message):
    print("FAILED:", message)
    sys.exit(1)


def strip_comments(text):
    text = re.sub(r"/-.*?-/", " ", text, flags=re.S)
    return re.sub(r"--[^\n]*", " ", text)


def theorems(code):
    scopes, names = [], []
    for line in code.splitlines():
        opened = re.match(r"namespace\s+(\S+)", line)
        closed = re.match(r"end\s+(\S+)", line)
        found = re.match(r"\s*(?:@\[[^\]]*\]\s*)?theorem\s+(\S+)", line)
        if opened:
            scopes.append(opened.group(1))
        elif closed:
            if not scopes or scopes.pop() != closed.group(1):
                fail("unbalanced namespace: " + line)
        elif found:
            names.append(".".join(scopes + [found.group(1)]))
    if len(names) != len(re.findall(r"\btheorem\b", code)):
        fail("a theorem was not parsed")
    return names


def collect():
    counts = {}
    names = []
    for path in [LEAN / (PACKAGE + ".lean")] + sorted((LEAN / PACKAGE).glob("*.lean")):
        code = strip_comments(path.read_text(encoding="utf-8"))
        for word in FORBIDDEN:
            if re.search(r"\b" + word + r"\b", code):
                fail("forbidden word " + word + " in " + path.name)
        for target in re.findall(r"^import\s+(\S+)", code, flags=re.M):
            if not target.startswith(PACKAGE + "."):
                fail("outside import " + target + " in " + path.name)
        found = theorems(code)
        counts[path.stem] = len(found)
        names += found
    if len(names) != len(set(names)):
        fail("duplicate theorem names")
    return names, counts


def main():
    names, counts = collect()
    script = "import " + PACKAGE + "\n\n" + "".join("#print axioms " + n + "\n" for n in names)
    if sys.argv[1:] == ["--write"]:
        SCRIPT.write_text(script, encoding="utf-8")
        print("wrote", SCRIPT.name, "with", len(names), "theorems")
        return
    if SCRIPT.read_text(encoding="utf-8") != script:
        fail("PrintAxioms.lean is out of date")
    text = re.sub(r"\s+", " ", RECEIPT.read_text(encoding="utf-8"))
    pattern = r"'([^' ]+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])"
    used = {}
    for match in re.finditer(pattern, text):
        used[match.group(1)] = {a.strip() for a in (match.group(2) or "").split(",") if a.strip()}
    if re.sub(pattern, "", text).strip():
        fail("the receipt has unexpected text")
    if set(used) != set(names):
        fail("the receipt does not cover the same theorems")
    for name, axioms in used.items():
        if not axioms <= PERMITTED:
            fail(name + " uses " + ", ".join(sorted(axioms - PERMITTED)))
    for module, count in counts.items():
        if count:
            print(module + ":", count)
    print("theorems audited:", len(names))
    print("without any axiom:", sum(1 for axioms in used.values() if not axioms))
    print("axioms used:", ", ".join(sorted(set().union(*used.values()))))
    print("forbidden axioms: 0")


main()
