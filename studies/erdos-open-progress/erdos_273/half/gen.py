"""Emit a stand-alone Lean proof for the single q>=3 covering."""
from math import gcd
from pathlib import Path
rows=[tuple(map(int,l.split())) for l in Path('rows.txt').read_text().splitlines()]
def emit(b,k):
    L=[]
    for q,a in rows:
        g=gcd(k,q)
        if b%g==a%g:
            if q==g:
                return f'(leaf {b} {k} {q} {a} mem{q} rfl rfl)'
            L.append(q//g)
    p=next(p for p in (2,3,5,7)if min(L)%p==0)
    args=' '.join(emit(b+k*j,k*p)for j in range(p))
    return f'(sp{p} {b} {k}\n {args})'

print('''import Mathlib.Tactic.NormNum.Prime

/- A single cover of the integers with q >= 3 and 2q+1 prime.
   This certifies only one half of the parity reduction. -/
set_option maxRecDepth 4000
set_option maxHeartbeats 8000000
namespace Half273
def rows : List (ℕ × ℕ) := [''')
print(',\n'.join(f'  ({q},{a})' for q,a in rows)+']')
print('''
def Hit (x : ℤ) := ∃ q a : ℕ, (q,a) ∈ rows ∧ x % (q : ℤ) = (a : ℤ)
def Cell (b k : ℕ) := ∀ t : ℤ, Hit (↑b + ↑k * t)

theorem leaf (b k q a : ℕ) (hr : (q,a) ∈ rows)
    (hk : k % q = 0) (hb : b % q = a) : Cell b k := by
  intro t
  refine ⟨q,a,hr,?_⟩
  rw [Int.add_emod, Int.mul_emod, ← Int.natCast_emod k, hk, Int.natCast_zero,
      zero_mul, Int.zero_emod, add_zero, Int.emod_emod, ← Int.natCast_emod, hb]

theorem step (b k j p : ℕ) (x t : ℤ) (e : x = ↑j + ↑p * t)
    (h : Cell (b+k*j) (k*p)) : Hit (↑b + ↑k*x) := by
  have h' := h t
  rw [e, mul_add, ← add_assoc, ← mul_assoc]
  rw [Int.natCast_add, Int.natCast_mul, Int.natCast_mul] at h'
  exact h'
''')
for p in [2,3,5,7]:
    print(f'theorem sp{p} (b k : ℕ)')
    for j in range(p):
        print(f'    (h{j} : Cell (b+k*{j}) (k*{p}))')
    print('    : Cell b k := by\n  intro x')
    print('  have e : '+' ∨ '.join(f'x = {j} + {p} * (x/{p})' for j in range(p))+' := by omega')
    print('  rcases e with '+' | '.join('e' for _ in range(p)))
    for j in range(p):
        print(f'  · exact step b k {j} {p} x (x/{p}) e h{j}')
for q,a in rows:
    print(f'theorem mem{q} : ({q},{a}) ∈ rows := by decide')
print('theorem covered : Cell 0 1 :=')
print(emit(0,1))
print('''
def Sound (r : ℕ × ℕ) := 3 ≤ r.1 ∧ r.2 < r.1 ∧ Nat.Prime (2*r.1+1)

theorem goodCons {xs : List (ℕ × ℕ)} {q a : ℕ}
    (lo : 3 ≤ q) (sm : a < q) (pr : Nat.Prime (2*q+1))
    (tail : ∀ r ∈ xs, Sound r) : ∀ r ∈ (q,a)::xs, Sound r := by
  intro r hr
  rcases List.mem_cons.mp hr with rfl | h
  · exact ⟨lo,sm,pr⟩
  · exact tail r h

theorem valid : ∀ r ∈ rows, Sound r := by
  unfold rows''')
for q,a in rows:
    print(f'  refine goodCons (q := {q}) (a := {a}) (by decide) (by decide) (by norm_num) ?_')
print('''  simp

theorem parity_cover :
    (rows.map Prod.fst).Nodup ∧
    (∀ r ∈ rows, 3 ≤ r.1 ∧ r.2 < r.1 ∧ Nat.Prime (2*r.1+1)) ∧
    (∀ x : ℤ, ∃ q a : ℕ, (q,a) ∈ rows ∧ x % (q : ℤ) = (a : ℤ)) := by
  refine ⟨by decide, valid, ?_⟩
  intro x
  have h : Hit (↑(0 : ℕ) + ↑(1 : ℕ)*x) := covered x
  simpa [Hit] using h
#print axioms parity_cover
end Half273''')
