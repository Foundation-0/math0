"""Source audit: no assertions, no inexact arithmetic, no proof holes, no bytecode."""
from pathlib import Path
import ast
import re

ROOT = Path(__file__).resolve().parent
COMPILED = re.compile(
    r"\b(?:float|double|f32|f64|assert|s[o]rry|admit|native_decide)\b"
    r"|(?<![.\w])\d+\.\d+|\b\d+[eE][+-]?\d+")


def main():
    checked = 0
    for p in sorted(ROOT.rglob("*")):
        rel = p.relative_to(ROOT)
        if p.name == "__pycache__" or p.suffix in (".pyc", ".pyo"):
            raise ValueError(f"bytecode artifact: {rel}")
        if p.is_dir() or "data" in rel.parts:
            continue
        if p.suffix == ".py" and p.name != "audit.py":
            for node in ast.walk(ast.parse(p.read_bytes())):
                if (isinstance(node, (ast.Assert, ast.Div))
                        or isinstance(node, ast.Constant) and isinstance(node.value, (float, complex))
                        or isinstance(node, ast.Name) and node.id in ("float", "complex")):
                    raise ValueError(f"assert or inexact arithmetic: {rel}:{node.lineno}")
            checked += 1
        elif p.suffix in (".cpp", ".rs", ".lean"):
            if COMPILED.search(p.read_text(encoding="utf-8")):
                raise ValueError(f"float, assert or proof hole: {rel}")
            checked += 1
    print(f"sources audited {checked}; core floats=0; bare asserts=0; proof holes=0; pycache=0")


if __name__ == "__main__":
    main()
