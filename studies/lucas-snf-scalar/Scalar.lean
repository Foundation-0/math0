import Init

namespace LucasSnfTorsion

def neg1 : Nat → Int
  | 0 => 1
  | n + 1 => -neg1 n

def fibN : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fibN (n + 1) + fibN n

def lucasN : Nat → Nat
  | 0 => 2
  | 1 => 1
  | n + 2 => lucasN (n + 1) + lucasN n

def fib (n : Nat) : Int := fibN n
def lucas (n : Nat) : Int := lucasN n

/-- `fibShift n = F_{n-2}` with `F_{-2} = -1` and `F_{-1} = 1`. -/
def fibShift : Nat → Int
  | 0 => -1
  | 1 => 1
  | n + 2 => fib n

/-- `fibPrev n = F_{n-1}` with `F_{-1} = 1`. -/
def fibPrev : Nat → Int
  | 0 => 1
  | n + 1 => fib n

/-- `lucasShift n = L_{n-2}` with `L_{-2} = 3` and `L_{-1} = -1`. -/
def lucasShift : Nat → Int
  | 0 => 3
  | 1 => -1
  | n + 2 => lucas n

theorem fib_zero : fib 0 = 0 := rfl
theorem fib_one : fib 1 = 1 := rfl
theorem fib_two : fib 2 = 1 := by decide
theorem lucas_zero : lucas 0 = 2 := rfl
theorem lucas_one : lucas 1 = 1 := rfl
theorem neg1_succ (n : Nat) : neg1 (n + 1) = -neg1 n := rfl
theorem fibShift_succ_succ (n : Nat) : fibShift (n + 2) = fib n := rfl
theorem fibPrev_succ (n : Nat) : fibPrev (n + 1) = fib n := rfl
theorem lucasShift_succ_succ (n : Nat) : lucasShift (n + 2) = lucas n := rfl

theorem fibN_rec (n : Nat) : fibN (n + 2) = fibN (n + 1) + fibN n := rfl

theorem fib_rec (n : Nat) : fib (n + 2) = fib (n + 1) + fib n := by
  simp [fib, fibN, Int.natCast_add]

theorem lucas_rec (n : Nat) : lucas (n + 2) = lucas (n + 1) + lucas n := by
  simp [lucas, lucasN, Int.natCast_add]

theorem neg1_two (n : Nat) : neg1 (n + 2) = neg1 n := by
  calc
    neg1 (n + 2) = -neg1 (n + 1) := rfl
    _ = -(-neg1 n) := rfl
    _ = neg1 n := by grind

theorem cassini (n : Nat) :
    fib (n + 2) * fib n - fib (n + 1) * fib (n + 1) = neg1 (n + 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h3 : fib (n + 3) = fib (n + 2) + fib (n + 1) := fib_rec (n + 1)
    have h2 : fib (n + 2) = fib (n + 1) + fib n := fib_rec n
    calc
      fib ((n + 1) + 2) * fib (n + 1) - fib ((n + 1) + 1) * fib ((n + 1) + 1)
          = fib (n + 3) * fib (n + 1) - fib (n + 2) * fib (n + 2) := rfl
      _ = (fib (n + 2) + fib (n + 1)) * fib (n + 1) - fib (n + 2) * fib (n + 2) := by rw [h3]
      _ = fib (n + 2) * fib (n + 1) + fib (n + 1) * fib (n + 1) - fib (n + 2) * fib (n + 2) := by
        grind
      _ = fib (n + 2) * fib (n + 1) + (fib (n + 2) * fib n - neg1 (n + 1))
            - fib (n + 2) * fib (n + 2) := by grind
      _ = -neg1 (n + 1) := by grind
      _ = neg1 ((n + 1) + 1) := rfl

theorem fib_add (m n : Nat) :
    fib (m + n + 1) = fib (m + 1) * fib (n + 1) + fib m * fib n := by
  induction n using Nat.strongRecOn generalizing m with
  | ind n ih =>
    match n with
    | 0 => simp [fib_zero, fib_one]
    | 1 =>
      have hm : m + 1 + 1 = m + 2 := by omega
      calc
        fib (m + 1 + 1) = fib (m + 2) := by rw [hm]
        _ = fib (m + 1) + fib m := fib_rec m
        _ = fib (m + 1) * fib 2 + fib m * fib 1 := by simp [fib_one, fib_two]
    | n + 2 =>
      have ih0 := ih n (by omega) m
      have ih1 := ih (n + 1) (by omega) m
      have step : fib (m + (n + 2) + 1) = fib (m + (n + 1) + 1) + fib (m + n + 1) := by
        have e1 : m + (n + 2) + 1 = (m + n + 1) + 2 := by omega
        have e2 : m + (n + 1) + 1 = (m + n + 1) + 1 := by omega
        rw [e1, fib_rec (m + n + 1), e2]
      have fn : fib ((n + 2) + 1) = fib (n + 2) + fib (n + 1) := fib_rec (n + 1)
      have fn1 : fib (n + 2) = fib (n + 1) + fib n := fib_rec n
      calc
        fib (m + (n + 2) + 1)
            = fib (m + (n + 1) + 1) + fib (m + n + 1) := step
        _ = (fib (m + 1) * fib ((n + 1) + 1) + fib m * fib (n + 1))
              + (fib (m + 1) * fib (n + 1) + fib m * fib n) := by rw [ih1, ih0]
        _ = fib (m + 1) * (fib (n + 2) + fib (n + 1)) + fib m * (fib (n + 1) + fib n) := by grind
        _ = fib (m + 1) * fib ((n + 2) + 1) + fib m * fib (n + 2) := by rw [← fn, ← fn1]

theorem fib_add_euclid (m n : Nat) (hm : 1 ≤ m) :
    fib (m + n) = fib m * fib (n + 1) + fib (m - 1) * fib n := by
  have h := fib_add (m - 1) n
  have e : (m - 1) + n + 1 = m + n := by omega
  have e1 : (m - 1) + 1 = m := by omega
  simpa [e, e1] using h

theorem lucas_bridge (n : Nat) : lucas n = 2 * fib (n + 1) - fib n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => decide
    | 1 => decide
    | n + 2 =>
      have ih0 := ih n (by omega)
      have ih1 := ih (n + 1) (by omega)
      calc
        lucas (n + 2) = lucas (n + 1) + lucas n := lucas_rec n
        _ = (2 * fib (n + 2) - fib (n + 1)) + (2 * fib (n + 1) - fib n) := by rw [ih1, ih0]
        _ = 2 * fib (n + 3) - fib (n + 2) := by
          have h1 := fib_rec (n + 1)
          have h0 := fib_rec n
          grind

theorem lucas_neighbor (n : Nat) (hn : 1 ≤ n) :
    lucas n = fib (n + 1) + fib (n - 1) := by
  have hb := lucas_bridge n
  have e : n + 1 = (n - 1) + 2 := by omega
  have e1 : (n - 1) + 1 = n := by omega
  have hr : fib (n + 1) = fib n + fib (n - 1) := by
    rw [e, fib_rec (n - 1), e1]
  calc
    lucas n = 2 * fib (n + 1) - fib n := hb
    _ = 2 * (fib n + fib (n - 1)) - fib n := by rw [hr]
    _ = fib n + 2 * fib (n - 1) := by grind
    _ = (fib n + fib (n - 1)) + fib (n - 1) := by grind
    _ = fib (n + 1) + fib (n - 1) := by rw [← hr]

theorem fib_prev_eq (n : Nat) (hn : 1 ≤ n) : fibPrev n = fib (n - 1) := by
  have e : n = (n - 1) + 1 := by omega
  rw [e]
  exact fibPrev_succ (n - 1)

theorem lucas_as_prev (n : Nat) (hn : 1 ≤ n) :
    lucas n = fib n + 2 * fibPrev n := by
  have hl := lucas_neighbor n hn
  have hr : fib (n + 1) = fib n + fib (n - 1) := by
    have e : n + 1 = (n - 1) + 2 := by omega
    have e1 : (n - 1) + 1 = n := by omega
    rw [e, fib_rec (n - 1), e1]
  calc
    lucas n = fib (n + 1) + fib (n - 1) := hl
    _ = (fib n + fib (n - 1)) + fib (n - 1) := by rw [hr]
    _ = fib n + 2 * fib (n - 1) := by grind
    _ = fib n + 2 * fibPrev n := by rw [fib_prev_eq n hn]

theorem fib_double (n : Nat) : fib (2 * n) = fib n * lucas n := by
  cases n with
  | zero => simp [fib_zero]
  | succ k =>
    have hadd := fib_add_euclid (k + 1) (k + 1) (by omega)
    have em : (k + 1) - 1 = k := by omega
    simp only [em] at hadd
    have es : (k + 1) + (k + 1) = 2 * (k + 1) := by omega
    have hl := lucas_neighbor (k + 1) (by omega)
    have ep : (k + 1) + 1 = k + 2 := by omega
    simp only [em, ep] at hl
    calc
      fib (2 * (k + 1)) = fib ((k + 1) + (k + 1)) := by rw [es]
      _ = fib (k + 1) * fib (k + 2) + fib k * fib (k + 1) := hadd
      _ = fib (k + 1) * (fib (k + 2) + fib k) := by grind
      _ = fib (k + 1) * lucas (k + 1) := by rw [hl]

theorem fib_odd_double (n : Nat) :
    fib (2 * n + 1) = fib (n + 1) * fib (n + 1) + fib n * fib n := by
  have h := fib_add n n
  have e : n + n + 1 = 2 * n + 1 := by omega
  rw [← e]
  exact h

theorem docagne (m n : Nat) :
    fib (m + n) * fib (n + 1) - fib (m + n + 1) * fib n = neg1 n * fib m := by
  induction n with
  | zero =>
    simp [fib_zero, fib_one, neg1]
  | succ n ih =>
    have hr := fib_rec (m + n)
    have hs := fib_rec n
    have ea : (n + 1) + 1 = n + 2 := by omega
    have eb : m + n + 1 + 1 = m + n + 2 := by omega
    have ec : m + (n + 1) = m + n + 1 := by omega
    calc
      fib (m + (n + 1)) * fib ((n + 1) + 1) - fib (m + (n + 1) + 1) * fib (n + 1)
          = fib (m + n + 1) * fib (n + 2) - fib (m + n + 2) * fib (n + 1) := by
            rw [ea, ec, eb]
      _ = fib (m + n + 1) * (fib (n + 1) + fib n)
            - (fib (m + n + 1) + fib (m + n)) * fib (n + 1) := by rw [hs, hr]
      _ = fib (m + n + 1) * fib n - fib (m + n) * fib (n + 1) := by grind
      _ = -(fib (m + n) * fib (n + 1) - fib (m + n + 1) * fib n) := by grind
      _ = -(neg1 n * fib m) := by rw [ih]
      _ = neg1 (n + 1) * fib m := by rw [neg1_succ, Int.neg_mul_eq_neg_mul]

theorem fib_split (n : Nat) : fib n = fibPrev n + fibShift n := by
  cases n with
  | zero => decide
  | succ n =>
    cases n with
    | zero => decide
    | succ n =>
      change fib (n + 2) = fib (n + 1) + fib n
      exact fib_rec n

theorem fib_triple (n : Nat) : fib (n + 2) = 3 * fib n - fibShift n := by
  cases n with
  | zero => decide
  | succ n =>
    cases n with
    | zero => decide
    | succ k =>
      have a := fib_rec (k + 2)
      have b := fib_rec (k + 1)
      have c := fib_rec k
      have hs : fibShift (k + 2) = fib k := rfl
      calc
        fib ((k + 2) + 2) = fib (k + 4) := rfl
        _ = fib (k + 3) + fib (k + 2) := a
        _ = fib (k + 2) + fib (k + 1) + fib (k + 2) := by rw [b]
        _ = 2 * fib (k + 2) + fib (k + 1) := by grind
        _ = 2 * fib (k + 2) + (fib (k + 2) - fib k) := by
          have hk : fib (k + 1) = fib (k + 2) - fib k := by grind
          rw [hk]
        _ = 3 * fib (k + 2) - fib k := by grind
        _ = 3 * fib (k + 2) - fibShift (k + 2) := by rw [hs]

theorem catalan (n : Nat) :
    fib n * fib n - fib (n + 2) * fibShift n = neg1 n := by
  cases n with
  | zero => decide
  | succ n =>
    cases n with
    | zero => decide
    | succ k =>
      have hc := cassini k
      have h2 := fib_rec k
      have h3 := fib_rec (k + 1)
      have h4 := fib_rec (k + 2)
      have hs : fibShift (k + 2) = fib k := rfl
      have hexp : fib (k + 4) = 3 * fib (k + 1) + 2 * fib k := by
        calc
          fib (k + 4) = fib (k + 3) + fib (k + 2) := h4
          _ = (fib (k + 2) + fib (k + 1)) + fib (k + 2) := by rw [h3]
          _ = 2 * fib (k + 2) + fib (k + 1) := by grind
          _ = 2 * (fib (k + 1) + fib k) + fib (k + 1) := by rw [h2]
          _ = 3 * fib (k + 1) + 2 * fib k := by grind
      have hq :
          fib (k + 2) * fib (k + 2) - fib (k + 4) * fib k = neg1 k := by
        calc
          fib (k + 2) * fib (k + 2) - fib (k + 4) * fib k
              = (fib (k + 1) + fib k) * (fib (k + 1) + fib k)
                  - (3 * fib (k + 1) + 2 * fib k) * fib k := by rw [h2, hexp]
          _ = fib (k + 1) * fib (k + 1) - fib (k + 1) * fib k - fib k * fib k := by grind
          _ = -((fib (k + 1) + fib k) * fib k - fib (k + 1) * fib (k + 1)) := by grind
          _ = -(fib (k + 2) * fib k - fib (k + 1) * fib (k + 1)) := by rw [h2]
          _ = -neg1 (k + 1) := by rw [hc]
          _ = neg1 (k + 2) := rfl
          _ = neg1 k := neg1_two k
      calc
        fib (k + 2) * fib (k + 2) - fib ((k + 2) + 2) * fibShift (k + 2)
            = fib (k + 2) * fib (k + 2) - fib (k + 4) * fib k := by rw [hs]
        _ = neg1 k := hq
        _ = neg1 (k + 2) := by rw [neg1_two]

theorem idA (m : Nat) : fib (2 * m + 2) + neg1 m = lucas m * fib (m + 2) := by
  cases m with
  | zero => decide
  | succ k =>
    have hadd := fib_add_euclid (k + 2) (k + 2) (by omega)
    have em : (k + 2) - 1 = k + 1 := by omega
    simp only [em] at hadd
    have es : (k + 2) + (k + 2) = 2 * (k + 1) + 2 := by omega
    have hl := lucas_neighbor (k + 1) (by omega)
    have eprev : (k + 1) - 1 = k := by omega
    have enext : (k + 1) + 1 = k + 2 := by omega
    simp only [eprev, enext] at hl
    have hc := cassini k
    have h3 : fib (k + 3) = fib (k + 2) + fib (k + 1) := fib_rec (k + 1)
    have h2 : fib (k + 2) = fib (k + 1) + fib k := fib_rec k
    have hdiff :
        lucas (k + 1) * fib (k + 3) - fib (2 * (k + 1) + 2) = neg1 (k + 1) := by
      calc
        lucas (k + 1) * fib (k + 3) - fib (2 * (k + 1) + 2)
            = (fib (k + 2) + fib k) * fib (k + 3) - fib ((k + 2) + (k + 2)) := by
              rw [hl, es]
        _ = (fib (k + 2) + fib k) * fib (k + 3)
              - (fib (k + 2) * fib (k + 3) + fib (k + 1) * fib (k + 2)) := by rw [hadd]
        _ = fib k * fib (k + 3) - fib (k + 1) * fib (k + 2) := by grind
        _ = fib k * (fib (k + 2) + fib (k + 1)) - fib (k + 1) * fib (k + 2) := by rw [h3]
        _ = fib k * fib (k + 2) + fib k * fib (k + 1) - fib (k + 1) * fib (k + 2) := by grind
        _ = fib k * fib (k + 2) - fib (k + 1) * fib (k + 1) := by rw [h2]; grind
        _ = neg1 (k + 1) := by grind
    calc
      fib (2 * (k + 1) + 2) + neg1 (k + 1)
          = lucas (k + 1) * fib (k + 3) := by grind
      _ = lucas (k + 1) * fib ((k + 1) + 2) := rfl

theorem idB (n : Nat) : fibShift (2 * n) - neg1 n = lucas n * fibShift n := by
  have hA := idA n
  have hD := fib_double n
  have hT : fibShift (2 * n) = 3 * fib (2 * n) - fib (2 * n + 2) := by
    have h := fib_triple (2 * n)
    grind
  have hS : fibShift n = 3 * fib n - fib (n + 2) := by
    have h := fib_triple n
    grind
  calc
    fibShift (2 * n) - neg1 n
        = 3 * fib (2 * n) - fib (2 * n + 2) - neg1 n := by rw [hT]
    _ = 3 * fib (2 * n) - (fib (2 * n + 2) + neg1 n) := by grind
    _ = 3 * (fib n * lucas n) - lucas n * fib (n + 2) := by rw [hD, hA]
    _ = lucas n * (3 * fib n - fib (n + 2)) := by grind
    _ = lucas n * fibShift n := by rw [← hS]

theorem lucas_fib_bridge (n : Nat) :
    lucas n * fib (n + 2) - lucas (n + 2) * fib n = 2 * neg1 n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hL3 := lucas_rec (n + 1)
    have hF3 := fib_rec (n + 1)
    have hF2 := fib_rec n
    have hLrec := lucas_rec n
    have hsubL : lucas (n + 1) = lucas (n + 2) - lucas n := by grind
    have hsubF : fib n = fib (n + 2) - fib (n + 1) := by grind
    calc
      lucas (n + 1) * fib ((n + 1) + 2) - lucas ((n + 1) + 2) * fib (n + 1)
          = lucas (n + 1) * fib (n + 3) - lucas (n + 3) * fib (n + 1) := rfl
      _ = lucas (n + 1) * (fib (n + 2) + fib (n + 1))
            - (lucas (n + 2) + lucas (n + 1)) * fib (n + 1) := by rw [hF3, hL3]
      _ = lucas (n + 1) * fib (n + 2) - lucas (n + 2) * fib (n + 1) := by grind
      _ = (lucas (n + 2) - lucas n) * fib (n + 2) - lucas (n + 2) * fib (n + 1) := by rw [hsubL]
      _ = lucas (n + 2) * fib n - lucas n * fib (n + 2) := by rw [hsubF]; grind
      _ = -(lucas n * fib (n + 2) - lucas (n + 2) * fib n) := by grind
      _ = -(2 * neg1 n) := by rw [ih]
      _ = 2 * neg1 (n + 1) := by rw [neg1_succ, Int.neg_mul_eq_mul_neg, Int.mul_neg]

theorem lucas_fib_bridge_shift (n : Nat) :
    lucasShift n * fib n - lucas n * fibShift n = 2 * neg1 n := by
  cases n with
  | zero => decide
  | succ n =>
    cases n with
    | zero => decide
    | succ k =>
      calc
        lucasShift (k + 2) * fib (k + 2) - lucas (k + 2) * fibShift (k + 2)
            = lucas k * fib (k + 2) - lucas (k + 2) * fib k := rfl
        _ = 2 * neg1 k := lucas_fib_bridge k
        _ = 2 * neg1 (k + 2) := by rw [neg1_two]

theorem idC (n : Nat) : fib (2 * n + 2) - neg1 n = lucas (n + 2) * fib n := by
  have hA := idA n
  have hB := lucas_fib_bridge n
  calc
    fib (2 * n + 2) - neg1 n
        = (fib (2 * n + 2) + neg1 n) - 2 * neg1 n := by grind
    _ = lucas n * fib (n + 2) - (lucas n * fib (n + 2) - lucas (n + 2) * fib n) := by
          rw [hA, hB]
    _ = lucas (n + 2) * fib n := by grind

theorem idD (n : Nat) : fibShift (2 * n) + neg1 n = lucasShift n * fib n := by
  have hB := idB n
  have hS := lucas_fib_bridge_shift n
  calc
    fibShift (2 * n) + neg1 n
        = (fibShift (2 * n) - neg1 n) + 2 * neg1 n := by grind
    _ = lucas n * fibShift n + (lucasShift n * fib n - lucas n * fibShift n) := by rw [hB, hS]
    _ = lucasShift n * fib n := by grind

theorem cassini_shift (n : Nat) :
    fib (n + 1) * fib (n + 1) - fib (n + 1) * fib n - fib n * fib n = neg1 n := by
  have hc := cassini n
  have h2 := fib_rec n
  calc
    fib (n + 1) * fib (n + 1) - fib (n + 1) * fib n - fib n * fib n
        = -((fib (n + 1) + fib n) * fib n - fib (n + 1) * fib (n + 1)) := by grind
    _ = -(fib (n + 2) * fib n - fib (n + 1) * fib (n + 1)) := by rw [h2]
    _ = -neg1 (n + 1) := by rw [hc]
    _ = neg1 (n + 2) := rfl
    _ = neg1 n := neg1_two n

theorem lucas_disc (n : Nat) :
    lucas n * lucas n - 5 * fib n * fib n = 4 * neg1 n := by
  have hb := lucas_bridge n
  have hp := cassini_shift n
  calc
    lucas n * lucas n - 5 * fib n * fib n
        = (2 * fib (n + 1) - fib n) * (2 * fib (n + 1) - fib n) - 5 * fib n * fib n := by rw [hb]
    _ = 4 * (fib (n + 1) * fib (n + 1) - fib (n + 1) * fib n - fib n * fib n) := by grind
    _ = 4 * neg1 n := by rw [hp]

theorem lucas_double (n : Nat) :
    lucas (2 * n) = lucas n * lucas n - 2 * neg1 n := by
  have hb := lucas_bridge (2 * n)
  have ho := fib_odd_double n
  have hd := fib_double n
  have hl := lucas_bridge n
  have hp := cassini_shift n
  have hexp :
      lucas (2 * n) =
        2 * fib (n + 1) * fib (n + 1) - 2 * fib n * fib (n + 1) + 3 * fib n * fib n := by
    calc
      lucas (2 * n) = 2 * fib (2 * n + 1) - fib (2 * n) := hb
      _ = 2 * (fib (n + 1) * fib (n + 1) + fib n * fib n) - fib n * lucas n := by rw [ho, hd]
      _ = 2 * (fib (n + 1) * fib (n + 1) + fib n * fib n)
            - fib n * (2 * fib (n + 1) - fib n) := by rw [hl]
      _ = 2 * fib (n + 1) * fib (n + 1) - 2 * fib n * fib (n + 1) + 3 * fib n * fib n := by grind
  have hsame :
      2 * fib (n + 1) * fib (n + 1) - 2 * fib n * fib (n + 1) + 3 * fib n * fib n
        = (2 * fib (n + 1) - fib n) * (2 * fib (n + 1) - fib n)
          - 2 * (fib (n + 1) * fib (n + 1) - fib (n + 1) * fib n - fib n * fib n) := by grind
  calc
    lucas (2 * n)
        = (2 * fib (n + 1) - fib n) * (2 * fib (n + 1) - fib n)
            - 2 * (fib (n + 1) * fib (n + 1) - fib (n + 1) * fib n - fib n * fib n) := by
          rw [hexp, hsame]
    _ = (2 * fib (n + 1) - fib n) * (2 * fib (n + 1) - fib n) - 2 * neg1 n := by rw [hp]
    _ = lucas n * lucas n - 2 * neg1 n := by rw [← hl]

theorem neg1_even (k : Nat) : neg1 (2 * k) = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have e : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [e, neg1_two, ih]

theorem neg1_odd (k : Nat) : neg1 (2 * k + 1) = -1 := by
  rw [neg1_succ, neg1_even]

theorem wheel_order_even (k : Nat) :
    lucas (2 * (2 * k)) - 2 = 5 * fib (2 * k) * fib (2 * k) := by
  have hL := lucas_double (2 * k)
  have hD := lucas_disc (2 * k)
  rw [neg1_even] at hL hD
  calc
    lucas (2 * (2 * k)) - 2 = lucas (2 * k) * lucas (2 * k) - 2 * (1 : Int) - 2 := by rw [hL]
    _ = lucas (2 * k) * lucas (2 * k) - 4 := by grind
    _ = 5 * fib (2 * k) * fib (2 * k) := by grind

theorem wheel_order_odd (k : Nat) :
    lucas (2 * (2 * k + 1)) - 2 = lucas (2 * k + 1) * lucas (2 * k + 1) := by
  have hL := lucas_double (2 * k + 1)
  rw [neg1_odd] at hL
  calc
    lucas (2 * (2 * k + 1)) - 2
        = lucas (2 * k + 1) * lucas (2 * k + 1) - 2 * (-1 : Int) - 2 := by rw [hL]
    _ = lucas (2 * k + 1) * lucas (2 * k + 1) := by grind

theorem even_or_odd (n : Nat) : (∃ k, n = 2 * k) ∨ (∃ k, n = 2 * k + 1) := by
  induction n with
  | zero => exact Or.inl ⟨0, rfl⟩
  | succ n ih =>
    cases ih with
    | inl h =>
      obtain ⟨k, hk⟩ := h
      exact Or.inr ⟨k, by omega⟩
    | inr h =>
      obtain ⟨k, hk⟩ := h
      exact Or.inl ⟨k + 1, by omega⟩

theorem wheel_factor_even (n : Nat) (h : ∃ k, n = 2 * k) :
    lucas (2 * n) - 2 = 5 * fib n * fib n := by
  obtain ⟨k, hk⟩ := h
  rw [hk]
  exact wheel_order_even k

theorem wheel_factor_odd (n : Nat) (h : ∃ k, n = 2 * k + 1) :
    lucas (2 * n) - 2 = lucas n * lucas n := by
  obtain ⟨k, hk⟩ := h
  rw [hk]
  exact wheel_order_odd k

theorem fib_lucas_gap (n : Nat) : fib (n + 2) - fibShift n = lucas n := by
  cases n with
  | zero => decide
  | succ n =>
    cases n with
    | zero => decide
    | succ k =>
      have hs : fibShift (k + 2) = fib k := rfl
      have h3 : fib (k + 3) = 2 * fib (k + 2) - fib k := by
        have h31 := fib_rec (k + 1)
        have h2 := fib_rec k
        grind
      calc
        fib ((k + 2) + 2) - fibShift (k + 2) = fib (k + 4) - fib k := by rw [hs]
        _ = fib (k + 3) + fib (k + 2) - fib k := by rw [fib_rec (k + 2)]
        _ = 2 * fib (k + 3) - fib (k + 2) := by grind
        _ = lucas (k + 2) := by rw [lucas_bridge (k + 2)]

theorem trace_closed (n : Nat) : fib (2 * n + 2) - fibShift (2 * n) = lucas (2 * n) :=
  fib_lucas_gap (2 * n)

theorem fibN_step3 (n : Nat) : fibN (n + 3) = fibN n + 2 * fibN (n + 1) := by
  have e : n + 3 = (n + 1) + 2 := by omega
  rw [e, fibN_rec (n + 1), fibN_rec n]
  omega

theorem two_dvd_fibN_iff (n : Nat) : 2 ∣ fibN n ↔ 3 ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | n + 3 =>
      have hd := Nat.dvd_add_iff_left (m := fibN n) (n := 2 * fibN (n + 1))
        (Nat.dvd_mul_right 2 (fibN (n + 1)))
      rw [← fibN_step3 n] at hd
      have h3 := Nat.dvd_add_iff_left (m := n) (n := 3) (Nat.dvd_refl 3)
      calc
        2 ∣ fibN (n + 3) ↔ 2 ∣ fibN n := hd.symm
        _ ↔ 3 ∣ n := ih n (by omega)
        _ ↔ 3 ∣ n + 3 := h3

theorem nat_gcd_two (a : Nat) : Nat.gcd a 2 = if 2 ∣ a then 2 else 1 := by
  by_cases h : 2 ∣ a
  · rw [ite_eq_left h]
    exact Nat.gcd_eq_right h
  · rw [ite_eq_right h]
    have hle : Nat.gcd a 2 ≤ 2 := Nat.le_of_dvd (by decide) (Nat.gcd_dvd_right a 2)
    have hne : Nat.gcd a 2 ≠ 0 := by
      intro hz
      have hz' : a = 0 ∧ (2 : Nat) = 0 := Nat.gcd_eq_zero_iff.mp hz
      omega
    match hg : Nat.gcd a 2 with
    | 0 => exact absurd hg hne
    | 1 => rfl
    | 2 =>
      have h2 : 2 ∣ a := by
        rw [← hg]
        exact Nat.gcd_dvd_left a 2
      exact absurd h2 h
    | r + 3 =>
      simp [hg] at hle

theorem gcd_fib_two (n : Nat) : Int.gcd (fib n) 2 = if 3 ∣ n then 2 else 1 := by
  calc
    Int.gcd (fib n) 2 = Int.gcd (↑(fibN n)) (↑(2 : Nat)) := by simp [fib]
    _ = Nat.gcd (fibN n) 2 := Int.gcd_natCast_natCast _ _
    _ = if 2 ∣ fibN n then 2 else 1 := nat_gcd_two _
    _ = if 3 ∣ n then 2 else 1 := by simp [two_dvd_fibN_iff]

theorem fib_succ_coprime (n : Nat) : Int.gcd (fib n) (fib (n + 1)) = 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h : fib (n + 2) = fib n + fib (n + 1) := by
      rw [fib_rec n]
      grind
    calc
      Int.gcd (fib (n + 1)) (fib (n + 2))
          = Int.gcd (fib (n + 1)) (fib n + fib (n + 1)) := by rw [h]
      _ = Int.gcd (fib (n + 1)) (fib n) := Int.gcd_add_self_right _ _
      _ = Int.gcd (fib n) (fib (n + 1)) := Int.gcd_comm _ _
      _ = 1 := ih

theorem gcd_fib_add (m n : Nat) :
    Int.gcd (fib (m + n)) (fib n) = Int.gcd (fib m) (fib n) := by
  cases m with
  | zero => rw [Nat.zero_add, fib_zero, Int.gcd_self, Int.gcd_zero_left]
  | succ m =>
    have hadd := fib_add_euclid (m + 1) n (by omega)
    have em : (m + 1) - 1 = m := by omega
    simp only [em] at hadd
    have hgcd :=
      Int.gcd_add_mul_right_left (fib n) (fib (m + 1) * fib (n + 1)) (fib m)
    have hcop : Int.gcd (fib (n + 1)) (fib n) = 1 := by
      rw [Int.gcd_comm]
      exact fib_succ_coprime n
    have hmul := Int.gcd_mul_left_left_of_gcd_eq_one (k := fib (m + 1)) hcop
    calc
      Int.gcd (fib ((m + 1) + n)) (fib n)
          = Int.gcd (fib (m + 1) * fib (n + 1) + fib m * fib n) (fib n) := by rw [hadd]
      _ = Int.gcd (fib (m + 1) * fib (n + 1)) (fib n) := hgcd
      _ = Int.gcd (fib (m + 1)) (fib n) := hmul

theorem gcd_fib_linear (q r m : Nat) :
    Int.gcd (fib (m * q + r)) (fib m) = Int.gcd (fib r) (fib m) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have e1 : m * (q + 1) = m * q + m := Nat.mul_succ m q
    have e : m * (q + 1) + r = m * q + r + m := by
      rw [e1]
      omega
    calc
      Int.gcd (fib (m * (q + 1) + r)) (fib m)
          = Int.gcd (fib (m * q + r + m)) (fib m) := by rw [e]
      _ = Int.gcd (fib (m * q + r)) (fib m) := gcd_fib_add (m * q + r) m
      _ = Int.gcd (fib r) (fib m) := ih

theorem fib_gcd (m n : Nat) : Int.gcd (fib m) (fib n) = fibN (Nat.gcd m n) := by
  induction m, n using Nat.gcd.induction with
  | H0 n => rw [Nat.gcd_zero_left, fib_zero, Int.gcd_zero_left, fib, Int.natAbs_natCast]
  | H1 m n _ ih =>
    rw [Nat.gcd_rec, Int.gcd_comm]
    have hmod : m * (n / m) + n % m = n := Nat.div_add_mod n m
    have hlin := gcd_fib_linear (n / m) (n % m) m
    rw [hmod] at hlin
    rw [hlin, ih]

theorem gcd_fib_lucas (n : Nat) :
    Int.gcd (fib n) (lucas n) = if 3 ∣ n then 2 else 1 := by
  cases n with
  | zero => decide
  | succ n =>
    have hl : lucas (n + 1) = fib (n + 1) + 2 * fib n := by
      have h := lucas_as_prev (n + 1) (by omega)
      rw [show fibPrev (n + 1) = fib n from rfl] at h
      exact h
    have hcop : Int.gcd (fib (n + 1)) (fib n) = 1 := by
      rw [Int.gcd_comm]
      exact fib_succ_coprime n
    have hmul := Int.gcd_mul_left_right_of_gcd_eq_one (k := 2) hcop
    calc
      Int.gcd (fib (n + 1)) (lucas (n + 1))
          = Int.gcd (fib (n + 1)) (fib (n + 1) + 2 * fib n) := by rw [hl]
      _ = Int.gcd (fib (n + 1)) (2 * fib n) := Int.gcd_self_add_right _ _
      _ = Int.gcd (fib (n + 1)) 2 := hmul
      _ = if 3 ∣ n + 1 then 2 else 1 := gcd_fib_two (n + 1)

theorem gcd_fib_lucas_dichotomy (n : Nat) :
    Int.gcd (fib n) (lucas n) = 1 ∨ Int.gcd (fib n) (lucas n) = 2 := by
  rw [gcd_fib_lucas]
  by_cases h : 3 ∣ n
  · rw [ite_eq_left h]
    exact Or.inr rfl
  · rw [ite_eq_right h]
    exact Or.inl rfl

/-- Continuant `D_0 = 1`, `D_1 = 3`, `D_{n+2} = 3 D_{n+1} - D_n`. -/
def triDet : Nat → Int
  | 0 => 1
  | 1 => 3
  | n + 2 => 3 * triDet (n + 1) - triDet n

theorem triDet_eq_fib (n : Nat) : triDet n = fib (2 * n + 2) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => decide
    | 1 => decide
    | n + 2 =>
      have ih0 := ih n (by omega)
      have ih1 := ih (n + 1) (by omega)
      have hs : fibShift (2 * n + 4) = fib (2 * n + 2) := rfl
      have e : 2 * (n + 2) + 2 = (2 * n + 4) + 2 := by omega
      have e1 : 2 * (n + 1) + 2 = 2 * n + 4 := by omega
      calc
        triDet (n + 2) = 3 * triDet (n + 1) - triDet n := rfl
        _ = 3 * fib (2 * n + 4) - fib (2 * n + 2) := by rw [ih1, e1, ih0]
        _ = fib ((2 * n + 4) + 2) := by
          rw [fib_triple (2 * n + 4), hs]
        _ = fib (2 * (n + 2) + 2) := by rw [← e]

/-- For `n ≥ 1`, the fan count `F_{2n}` is the previous path-with-sink continuant. -/
theorem fan_count (n : Nat) (hn : 1 ≤ n) : triDet (n - 1) = fib (2 * n) := by
  have e : 2 * (n - 1) + 2 = 2 * n := by omega
  rw [triDet_eq_fib, e]

structure Mat2 where
  a : Int
  b : Int
  c : Int
  d : Int

namespace Mat2

def mul (X Y : Mat2) : Mat2 where
  a := X.a * Y.a + X.b * Y.c
  b := X.a * Y.b + X.b * Y.d
  c := X.c * Y.a + X.d * Y.c
  d := X.c * Y.b + X.d * Y.d

def det (X : Mat2) : Int := X.a * X.d - X.b * X.c

def smul (k : Int) (X : Mat2) : Mat2 where
  a := k * X.a
  b := k * X.b
  c := k * X.c
  d := k * X.d

def id2 : Mat2 := ⟨1, 0, 0, 1⟩
def diag (p q : Int) : Mat2 := ⟨p, 0, 0, q⟩
def adj (X : Mat2) : Mat2 where
  a := X.d
  b := -X.b
  c := -X.c
  d := X.a

theorem ext_iff (X Y : Mat2) : X = Y ↔ X.a = Y.a ∧ X.b = Y.b ∧ X.c = Y.c ∧ X.d = Y.d := by
  constructor
  · intro h
    cases h
    exact ⟨rfl, rfl, rfl, rfl⟩
  · intro h
    cases X
    cases Y
    grind

theorem det_mul (X Y : Mat2) : (X.mul Y).det = X.det * Y.det := by
  cases X; cases Y; simp only [mul, det]; grind

theorem mul_id (X : Mat2) : X.mul id2 = X := by
  cases X; simp [mul, id2]

theorem id_mul (X : Mat2) : id2.mul X = X := by
  cases X; simp [mul, id2]

theorem mul_assoc (X Y Z : Mat2) : (X.mul Y).mul Z = X.mul (Y.mul Z) := by
  cases X; cases Y; cases Z; simp only [mul]; grind

theorem smul_mul (k : Int) (X Y : Mat2) : (smul k X).mul Y = smul k (X.mul Y) := by
  cases X; cases Y; simp only [smul, mul]; grind

theorem mul_smul (k : Int) (X Y : Mat2) : X.mul (smul k Y) = smul k (X.mul Y) := by
  cases X; cases Y; simp only [smul, mul]; grind

theorem smul_mul_smul (k : Int) (X Y : Mat2) : (smul k X).mul (smul k Y) = smul (k * k) (X.mul Y) := by
  cases X; cases Y; simp only [smul, mul]; grind

theorem smul_one (X : Mat2) : smul 1 X = X := by
  cases X; simp [smul]

theorem smul_id (k : Int) : smul k id2 = diag k k := by
  simp [smul, id2, diag]

theorem det_id : id2.det = 1 := by
  decide

theorem det_diag (p q : Int) : (diag p q).det = p * q := by
  simp [diag, det]

theorem mul_adj (X : Mat2) : X.mul (smul X.det (adj X)) = smul (X.det * X.det) id2 := by
  cases X; simp only [mul, smul, det, adj, id2]; grind

theorem adj_mul (X : Mat2) : (smul X.det (adj X)).mul X = smul (X.det * X.det) id2 := by
  cases X; simp only [mul, smul, det, adj, id2]; grind

def transfer : Mat2 := ⟨3, -1, 1, 0⟩

theorem transfer_det : transfer.det = 1 := by
  decide

def transferPow : Nat → Mat2
  | 0 => id2
  | n + 1 => transfer.mul (transferPow n)

def transferClosed (n : Nat) : Mat2 where
  a := fib (2 * n + 2)
  b := -fib (2 * n)
  c := fib (2 * n)
  d := -fibShift (2 * n)

theorem transferPow_closed (n : Nat) : transferPow n = transferClosed n := by
  induction n with
  | zero => simp [transferPow, transferClosed, id2, fib, fibShift, fibN]
  | succ n ih =>
    rw [transferPow, ih]
    refine (ext_iff _ _).2 ?_
    refine ⟨?_, ?_, ?_, ?_⟩
    · have e : 2 * (n + 1) + 2 = 2 * n + 4 := by omega
      have hs : fibShift (2 * n + 2) = fib (2 * n) := rfl
      have h := fib_triple (2 * n + 2)
      simp [mul, transfer, transferClosed, e]
      grind
    · have h := fib_triple (2 * n)
      simp [mul, transfer, transferClosed]
      grind
    · simp only [mul, transfer, transferClosed]
      have e : 2 * (n + 1) = 2 * n + 2 := by omega
      rw [e]; grind
    · have e : 2 * (n + 1) = 2 * n + 2 := by omega
      simp only [mul, transfer, transferClosed, e, fibShift]; grind

def pres (n : Nat) : Mat2 where
  a := fib (2 * n + 2) - 1
  b := -fib (2 * n)
  c := fib (2 * n)
  d := -fibShift (2 * n) - 1

theorem transferPow_det (n : Nat) : (transferPow n).det = 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [transferPow, det_mul, transfer_det, ih]; rfl

theorem pres_det (n : Nat) : (pres n).det = 2 - lucas (2 * n) := by
  have htr : fib (2 * n + 2) + -fibShift (2 * n) = lucas (2 * n) := by
    have h := trace_closed n
    grind
  have hd : (transferClosed n).det = 1 := by
    rw [← transferPow_closed]
    exact transferPow_det n
  simp only [transferClosed, det] at hd
  simp only [pres, det]
  grind

def oddCore (n : Nat) : Mat2 where
  a := fib (n + 2)
  b := -fib n
  c := fib n
  d := -fibShift n

def evenCore (n : Nat) : Mat2 where
  a := lucas (n + 2)
  b := -lucas n
  c := lucas n
  d := -lucasShift n

theorem oddCore_det (n : Nat) : (oddCore n).det = neg1 n := by
  simp [oddCore, det]
  have h := catalan n
  grind

theorem pres_odd (n : Nat) (h : ∃ k, n = 2 * k + 1) :
    pres n = smul (lucas n) (oddCore n) := by
  obtain ⟨k, hk⟩ := h
  have hsign : neg1 n = -1 := by rw [hk, neg1_odd]
  refine (ext_iff _ _).2 ?_
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hA := idA n
    rw [hsign] at hA
    simp [pres, oddCore, smul]
    grind
  · have hD := fib_double n
    simp [pres, oddCore, smul]
    grind
  · have hD := fib_double n
    simp [pres, oddCore, smul]
    grind
  · have hB := idB n
    rw [hsign] at hB
    simp [pres, oddCore, smul]
    grind

theorem pres_even (n : Nat) (h : ∃ k, n = 2 * k) :
    pres n = smul (fib n) (evenCore n) := by
  obtain ⟨k, hk⟩ := h
  have hsign : neg1 n = 1 := by rw [hk, neg1_even]
  refine (ext_iff _ _).2 ?_
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hC := idC n
    rw [hsign] at hC
    simp [pres, evenCore, smul]
    grind
  · have hD := fib_double n
    simp [pres, evenCore, smul]
    grind
  · have hD := fib_double n
    simp [pres, evenCore, smul]
    grind
  · have hD := idD n
    rw [hsign] at hD
    simp [pres, evenCore, smul]
    grind

def oddV (n : Nat) : Mat2 := smul (neg1 n) (adj (oddCore n))

theorem odd_right_inv (n : Nat) (h : ∃ k, n = 2 * k + 1) :
    (oddCore n).mul (oddV n) = id2 := by
  obtain ⟨k, hk⟩ := h
  have hdet : (oddCore n).det = -1 := by rw [oddCore_det, hk, neg1_odd]
  have hmul := mul_adj (oddCore n)
  rw [hdet] at hmul
  have hdet' : neg1 n = -1 := by rw [hk, neg1_odd]
  rw [oddV, hdet']
  simpa [hdet, smul_one] using hmul

theorem odd_left_inv (n : Nat) (h : ∃ k, n = 2 * k + 1) :
    (oddV n).mul (oddCore n) = id2 := by
  obtain ⟨k, hk⟩ := h
  have hdet : (oddCore n).det = -1 := by rw [oddCore_det, hk, neg1_odd]
  have hmul := adj_mul (oddCore n)
  rw [hdet] at hmul
  have hdet' : neg1 n = -1 := by rw [hk, neg1_odd]
  rw [oddV, hdet']
  simpa [hdet, smul_one] using hmul

theorem pres_snf_odd (n : Nat) (h : ∃ k, n = 2 * k + 1) :
    id2.mul ((pres n).mul (oddV n)) = diag (lucas n) (lucas n) := by
  have hp := pres_odd n h
  have hi := odd_right_inv n h
  calc
    id2.mul ((pres n).mul (oddV n)) = (pres n).mul (oddV n) := by rw [id_mul]
    _ = (smul (lucas n) (oddCore n)).mul (oddV n) := by rw [hp]
    _ = smul (lucas n) ((oddCore n).mul (oddV n)) := by rw [smul_mul]
    _ = smul (lucas n) id2 := by rw [hi]
    _ = diag (lucas n) (lucas n) := smul_id _

theorem odd_div (n : Nat) : lucas n ∣ lucas n := Int.dvd_refl _

def vbase (n : Nat) : Mat2 where
  a := fibPrev n
  b := fibShift n
  c := fib (n + 1)
  d := fib n

def v0 : Mat2 := ⟨1, 3, 0, 1⟩
def v0inv : Mat2 := ⟨1, -3, 0, 1⟩
def uEven : Mat2 := ⟨1, 0, -1, -1⟩
def mEven : Mat2 := ⟨1, -3, -1, -2⟩

def bezoutM (n : Nat) : Mat2 where
  a := neg1 n
  b := -3 * neg1 n
  c := neg1 (n + 1)
  d := -2 * neg1 n

theorem v0_inv_right : v0.mul v0inv = id2 := by
  rfl

theorem v0_inv_left : v0inv.mul v0 = id2 := by
  rfl

theorem uEven_inv : uEven.mul uEven = id2 := by
  rfl

theorem uEven_det : uEven.det = -1 := by
  decide

theorem v0_det : v0.det = 1 := by
  decide

theorem mEven_reduce : uEven.mul (mEven.mul v0) = diag 1 5 := by
  rfl

theorem basis_neg1 (n : Nat) (hn : 2 ≤ n) :
    fibPrev n * fib n + fibPrev n * fibPrev n - fib n * fib n = neg1 n := by
  have hc := cassini (n - 1)
  have hp := fib_prev_eq n (by omega)
  have e2 : (n - 1) + 2 = n + 1 := by omega
  have e1 : (n - 1) + 1 = n := by omega
  have hr : fib (n + 1) = fib n + fibPrev n := by
    rw [← e2, fib_rec (n - 1), e1, hp]
  calc
    fibPrev n * fib n + fibPrev n * fibPrev n - fib n * fib n
        = (fib n + fibPrev n) * fibPrev n - fib n * fib n := by grind
    _ = fib (n + 1) * fib (n - 1) - fib n * fib n := by rw [hr, hp]
    _ = neg1 ((n - 1) + 1) := by
      rw [← e2, ← e1]
      exact hc
    _ = neg1 n := by
      have : (n - 1) + 1 = n := e1
      rw [this]

theorem vbase_det (n : Nat) : (vbase n).det = neg1 n := by
  cases n with
  | zero => decide
  | succ n =>
    cases n with
    | zero => decide
    | succ k =>
      have hn : 2 ≤ k + 2 := by omega
      have hb := basis_neg1 (k + 2) hn
      have hp : fibPrev (k + 2) = fib (k + 1) := rfl
      have hs : fibShift (k + 2) = fib k := rfl
      have h2 : fib (k + 2) = fib (k + 1) + fib k := fib_rec k
      have h3 : fib (k + 3) = fib (k + 2) + fib (k + 1) := fib_rec (k + 1)
      simp [vbase, det]
      grind

end Mat2

end LucasSnfTorsion
