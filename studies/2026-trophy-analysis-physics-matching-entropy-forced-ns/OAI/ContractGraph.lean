import OAI.Cuts
import OAI.Attainment

namespace OAI.MatchingEntropy

variable {V E : Type*} [DecidableEq V] [Fintype E] (G : LooplessGraph V E)

/-- Keep edges with at least one endpoint inside the designated shore. -/
def retained (A : Finset V) : Finset E :=
  Finset.univ.filter (fun e => G.left e ∈ A ∨ G.right e ∈ A)

@[simp] lemma mem_retained {A : Finset V} {e : E} :
    e ∈ retained G A ↔ G.left e ∈ A ∨ G.right e ∈ A := by
  simp [retained]

def collapseVertex (A : Finset V) (v : V) : Option ↥A :=
  if h : v ∈ A then some ⟨v,h⟩ else none

@[simp] lemma collapseVertex_none {A : Finset V} {v : V} :
    collapseVertex A v = none ↔ v ∉ A := by
  unfold collapseVertex
  split <;> simp_all

@[simp] lemma collapseVertex_some {A : Finset V} {v : V} {a : ↥A} :
    collapseVertex A v = some a ↔ v = a.val := by
  unfold collapseVertex
  split
  · simp [Subtype.ext_iff]
  · have ha := a.property
    simp_all
    grind

/-- Contract the opposite shore to a single new vertex. Every surviving
edge is still labeled by its original edge, including parallel edges. -/
def contract (A : Finset V) : LooplessGraph (Option ↥A) ↥(retained G A) where
  left e := collapseVertex A (G.left e.val)
  right e := collapseVertex A (G.right e.val)
  loopless e := by
    intro heq
    rcases (mem_retained G).mp e.property with h | h
    · have h' : collapseVertex A (G.right e.val) = some ⟨_, h⟩ :=
        heq.symm.trans (collapseVertex_some.mpr rfl)
      exact G.loopless _ (collapseVertex_some.mp h').symm
    · have h' : collapseVertex A (G.left e.val) = some ⟨_, h⟩ :=
        heq.trans (collapseVertex_some.mpr rfl)
      exact G.loopless _ (collapseVertex_some.mp h')

end OAI.MatchingEntropy
