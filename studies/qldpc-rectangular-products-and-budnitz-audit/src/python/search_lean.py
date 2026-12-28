"""Generate the independent Init-only signed-lift certificate module."""
import json
from pathlib import Path
import sys


ROOT = Path(__file__).resolve().parents[2]


def certificate(entry, suffix=''):
    name = 'signed' + str(entry["spec"][0]) + suffix
    p = entry["spec"][1]
    table = [(j,0) for j in entry["pi"]]
    mat = [[tuple(q) for q in row] for row in entry["rows"]]
    yield ""
    yield f"def {name} : Code := ⟨{p}, {table}, {mat}⟩"
    d = len(entry["X"])
    projected = "blocksX" in entry
    for key in (("X", "Z") if projected else ("X", "Z", "dualX", "dualZ")):
        row = [divmod(q, p) for q in entry[key]]
        yield f"def {name}_{key} : Row := {row}"
    if projected:
        for key in ("blocksX", "blocksZ"):
            yield f"def {name}_{key} : List Nat := {entry[key]}"
    yield f"theorem {name}_certificate : {name}.certified {d} {name}_X {name}_Z := by"
    if projected:
        yield f"  apply Code.projectSound (bx := {name}_blocksX) (bz := {name}_blocksZ)"
    else:
        yield f"  apply Code.sound (dx := {name}_dualX) (dz := {name}_dualZ)"
    yield "  decide +kernel"
    yield f"#print axioms {name}_certificate"


def module():
    # Keep the same logical predicate as the basic lift proofs. Repeat
    # the needed definitions here to keep the sole import Init.
    src = (ROOT/'lean/Pairs.lean').read_text()
    projection = src[src.index('/- Normalizing a sparse vector'):src.index('def sProject ')]
    src = src[:src.index('/- Every shift in the two templates')]
    src = src[:src.index('def D (p : Int)')] + src[src.index('def reflected '):]
    src = src[:src.index('theorem reflection_lift ')] + src[src.index('def cycle '):]
    src = src[:src.index('theorem d_involutive ')] + src[src.index('structure Code where'):]
    yield src.replace('namespace Pairs', 'namespace Twists').rstrip()
    yield ""
    yield projection.rstrip()
    yield ""
    yield """def projectionTest (p : Int) (columns d : Nat) (a b : Matrix) (v : Row)
    (blocks : List Nat) : Bool :=
  decide v.Nodup && (v.length == d) && checkCycle p columns b v &&
    (a.all fun x => !(parity (projects blocks) x)) && parity (projects blocks) v

theorem projected_logical {p : Int} {columns d : Nat} {a b : Matrix} {v : Row}
    {blocks : List Nat} (h : projectionTest p columns d a b v blocks = true) :
    logical p columns d a b v := by
  simp only [projectionTest, Bool.and_eq_true_iff] at h
  obtain ⟨⟨⟨⟨hn, hl⟩, hc⟩, hp⟩, ho⟩ := h
  refine ⟨(Bool.and_eq_true_iff.mp hc).1, of_decide_eq_true hn, beq_iff_eq.mp hl,
    checked_cycle hc, ?_⟩
  intro hspan
  have hz : ∀ x ∈ a, parity (projects blocks) x = false := by
    intro x hx
    simpa only [Bool.not_eq_true'] using List.all_eq_true.mp hp x hx
  rw [projection_annihilates hz hspan] at ho
  contradiction

def Code.projectCheck (c : Code) (d : Nat) (x z : Row) (bx bz : List Nat) : Bool :=
  decide (0 < c.period) && exchanges c.table && partition c.period c.xRows c.zRows &&
  projectionTest c.period c.table.length d c.xRows c.zRows x bx &&
  projectionTest c.period c.table.length d c.zRows c.xRows z bz

theorem Code.projectSound {c : Code} {d : Nat} {x z : Row} {bx bz : List Nat}
    (h : c.projectCheck d x z bx bz = true) : c.certified d x z := by
  simp only [projectCheck, Bool.and_eq_true_iff] at h
  obtain ⟨⟨⟨⟨hp, he⟩, hc⟩, hx⟩, hz⟩ := h
  exact ⟨of_decide_eq_true hp, he, partition_css hc, projected_logical hx, projected_logical hz⟩"""
    yield "set_option maxHeartbeats 8000000"
    yield "set_option maxRecDepth 20000"
    yield from certificate(json.loads((ROOT/'data/search_witness.json').read_text()))
    yield ""
    yield from certificate(json.loads((ROOT/'data/search_witness6.json').read_text()))
    yield ""
    yield from certificate(json.loads((ROOT/'data/search_witness6-b.json').read_text()), 'B')
    yield ""
    yield "end Twists" 


if __name__ == '__main__':
    content = '\n'.join(module()) + '\n'
    if sys.argv[1:] == ['--emit']:
        sys.stdout.write(content)
    elif sys.argv[1:]:
        raise SystemExit('Usage: search_lean.py [--emit]')
    elif content != (ROOT/'lean/Twists.lean').read_text():
        raise SystemExit('The signed-lift certificate differs from the supplied data')
    else:
        print('Signed-lift certificate source matches the supplied data')
