import Init

namespace TowellOne

def M (a b c d : Bool) : Prop :=
  a = b ∧ b = c ∧ c = d

def Valid (N x y z w : Nat) : Prop :=
  1 ≤ x ∧ x ≤ N ∧
  1 ≤ y ∧ y ≤ N ∧
  1 ≤ z ∧ z ≤ N ∧
  1 ≤ w ∧ w ≤ N ∧
  x ≠ y ∧ x ≠ z ∧ x ≠ w ∧
  y ≠ z ∧ y ≠ w ∧ z ≠ w

def Hit (k N : Nat) (C : Nat → Bool) : Prop :=
  ∃ x y z w : Nat,
    Valid N x y z w ∧
    x + y = z + k * w ∧
    M (C x) (C y) (C z) (C w)

def Exact (k N : Nat) : Prop :=
  (∀ C : Nat → Bool, Hit k N C) ∧
  (∃ C : Nat → Bool, ¬ Hit k (N - 1) C)

def paint (m k x : Nat) : Bool :=
  decide (x ≤ m ∨ x = k ∨ x = 2 * k)

theorem monoCases (a b c d : Bool) :
    M a b c d ↔
      (a = true ∧ b = true ∧ c = true ∧ d = true) ∨
      (a = false ∧ b = false ∧ c = false ∧ d = false) := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [M]

private theorem monoNot {a b c d : Bool} (h : M (!a) (!b) (!c) (!d)) :
    M a b c d := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [M] at h ⊢

private theorem forceFalse
    (a : Bool) (ha : a = false)
    (b c d e f g h i j k l m n o p q r s t u v w : Bool) :
    M a s v k ∨
    M a r b l ∨
    M a h v l ∨
    M b h t a ∨
    M j t d k ∨
    M j g c l ∨
    M k u f j ∨
    M k u w a ∨
    M k r s a ∨
    M k h q a ∨
    M k g d l ∨
    M l m v b ∨
    M l s d k ∨
    M l s o j ∨
    M l u m j ∨
    M l h o k ∨
    M v s e k ∨
    M v u b l ∨
    M i e b a ∨
    M i p f a ∨
    M i q w a ∨
    M i r p j ∨
    M c d b a ∨
    M c m d b ∨
    M c m o a ∨
    M c p m a ∨
    M c r o k ∨
    M d f o a ∨
    M d m e b ∨
    M d w o j ∨
    M d u v l ∨
    M d r e l ∨
    M e u t a ∨
    M n m p a ∨
    M n q f k ∨
    M n u k v ∨
    M n r q b ∨
    M o w d l ∨
    M o q b v ∨
    M o u g a ∨
    M o r e v ∨
    M f s l v ∨
    M f r m l ∨
    M m s g a ∨
    M m q d v ∨
    M m h g b ∨
    M p u h b ∨
    M w s h j ∨
    M w h l c ∨
    M w h s l ∨
    M w g v c ∨
    M s u r k ∨
    M s r v c ∨
    M s h d c ∨
    M s h o i ∨
    M s g e c ∨
    M q u l c ∨
    M q u s l ∨
    M q r d c ∨
    M u h a d ∨
    M u h m i ∨
    M u g b d ∨
    M r h v d ∨
    M r h g l ∨
    M r g t v ∨
    M h g e d := by
  subst ha
  apply Classical.byContradiction
  intro H
  have h1 := fun h => H (.inl h); replace H := fun h => H (.inr h)
  have h2 := fun h => H (.inl h); replace H := fun h => H (.inr h)
  have h3 := fun h => H (.inl h); replace H := fun h => H (.inr h)
  have h4 := fun h => H (.inl h); replace H := fun h => H (.inr h)
  have h5 := fun h => H (.inl h); replace H := fun h => H (.inr h)
  have h6 := fun h => H (.inl h); replace H := fun h => H (.inr h)
  have h7 := fun h => H (.inl h); replace H := fun h => H (.inr h)
  have h8 := fun h => H (.inl h); replace H := fun h => H (.inr h)
  have h9 := fun h => H (.inl h); replace H := fun h => H (.inr h)
  have h10 := fun h => H (.inl h); replace H := fun h => H (.inr h)
  have h11 := fun h => H (.inl h); replace H := fun h => H (.inr h)
  have h12 := fun h => H (.inl h); replace H := fun h => H (.inr h)
  have h13 := fun h => H (.inl h); replace H := fun h => H (.inr h)
  have h14 := fun h => H (.inl h); replace H := fun h => H (.inr h)
  have h15 := fun h => H (.inl h); replace H := fun h => H (.inr h)
  have h16 := fun h => H (.inl h); replace H := fun h => H (.inr h)
  have h17 := fun h => H (.inl h); replace H := fun h => H (.inr h)
  have h18 := fun h => H (.inl h); replace H := fun h => H (.inr h)
  have h19 := fun h => H (.inl h); replace H := fun h => H (.inr h)
  have h20 := fun h => H (.inl h); replace H := fun h => H (.inr h)
  have h21 := fun h => H (.inl h); replace H := fun h => H (.inr h)
  have h22 := fun h => H (.inl h); replace H := fun h => H (.inr h)
  have h23 := fun h => H (.inl h); replace H := fun h => H (.inr h)
  have h24 := fun h => H (.inl h); replace H := fun h => H (.inr h)
  have h25 := fun h => H (.inl h); replace H := fun h => H (.inr h)
  have h26 := fun h => H (.inl h); replace H := fun h => H (.inr h)
  have h27 := fun h => H (.inl h); replace H := fun h => H (.inr h)
  have h28 := fun h => H (.inl h); replace H := fun h => H (.inr h)
  have h29 := fun h => H (.inl h); replace H := fun h => H (.inr h)
  have h30 := fun h => H (.inl h); replace H := fun h => H (.inr h)
  have h31 := fun h => H (.inl h); replace H := fun h => H (.inr h)
  have h32 := fun h => H (.inl h); replace H := fun h => H (.inr h)
  have h33 := fun h => H (.inl h); replace H := fun h => H (.inr h)
  have h34 := fun h => H (.inl h); replace H := fun h => H (.inr h)
  have h35 := fun h => H (.inl h); replace H := fun h => H (.inr h)
  have h36 := fun h => H (.inl h); replace H := fun h => H (.inr h)
  have h37 := fun h => H (.inl h); replace H := fun h => H (.inr h)
  have h38 := fun h => H (.inl h); replace H := fun h => H (.inr h)
  have h39 := fun h => H (.inl h); replace H := fun h => H (.inr h)
  have h40 := fun h => H (.inl h); replace H := fun h => H (.inr h)
  have h41 := fun h => H (.inl h); replace H := fun h => H (.inr h)
  have h42 := fun h => H (.inl h); replace H := fun h => H (.inr h)
  have h43 := fun h => H (.inl h); replace H := fun h => H (.inr h)
  have h44 := fun h => H (.inl h); replace H := fun h => H (.inr h)
  have h45 := fun h => H (.inl h); replace H := fun h => H (.inr h)
  have h46 := fun h => H (.inl h); replace H := fun h => H (.inr h)
  have h47 := fun h => H (.inl h); replace H := fun h => H (.inr h)
  have h48 := fun h => H (.inl h); replace H := fun h => H (.inr h)
  have h49 := fun h => H (.inl h); replace H := fun h => H (.inr h)
  have h50 := fun h => H (.inl h); replace H := fun h => H (.inr h)
  have h51 := fun h => H (.inl h); replace H := fun h => H (.inr h)
  have h52 := fun h => H (.inl h); replace H := fun h => H (.inr h)
  have h53 := fun h => H (.inl h); replace H := fun h => H (.inr h)
  have h54 := fun h => H (.inl h); replace H := fun h => H (.inr h)
  have h55 := fun h => H (.inl h); replace H := fun h => H (.inr h)
  have h56 := fun h => H (.inl h); replace H := fun h => H (.inr h)
  have h57 := fun h => H (.inl h); replace H := fun h => H (.inr h)
  have h58 := fun h => H (.inl h); replace H := fun h => H (.inr h)
  have h59 := fun h => H (.inl h); replace H := fun h => H (.inr h)
  have h60 := fun h => H (.inl h); replace H := fun h => H (.inr h)
  have h61 := fun h => H (.inl h); replace H := fun h => H (.inr h)
  have h62 := fun h => H (.inl h); replace H := fun h => H (.inr h)
  have h63 := fun h => H (.inl h); replace H := fun h => H (.inr h)
  have h64 := fun h => H (.inl h); replace H := fun h => H (.inr h)
  have h65 := fun h => H (.inl h); replace H := fun h => H (.inr h)
  have h66 := H; clear H
  cases h
  · cases l
    · cases v; exact h3 ⟨rfl, rfl, rfl⟩
      cases k
      · cases q; exact h10 ⟨rfl, rfl, rfl⟩
        cases o; exact h16 ⟨rfl, rfl, rfl⟩
        cases b; rotate_left; exact h39 ⟨rfl, rfl, rfl⟩
        cases r; exact h2 ⟨rfl, rfl, rfl⟩
        cases t; exact h4 ⟨rfl, rfl, rfl⟩
        cases e; rotate_left; exact h41 ⟨rfl, rfl, rfl⟩
        cases g; rotate_left; exact h65 ⟨rfl, rfl, rfl⟩
        cases d; exact h66 ⟨rfl, rfl, rfl⟩
        cases i; exact h19 ⟨rfl, rfl, rfl⟩
        cases m; rotate_left; exact h45 ⟨rfl, rfl, rfl⟩
        exact h46 ⟨rfl, rfl, rfl⟩
      · cases u
        · cases d; exact h60 ⟨rfl, rfl, rfl⟩
          cases m
          · cases j; exact h15 ⟨rfl, rfl, rfl⟩
            cases i; exact h61 ⟨rfl, rfl, rfl⟩
            cases t; rotate_left; exact h5 ⟨rfl, rfl, rfl⟩
            cases e; exact h33 ⟨rfl, rfl, rfl⟩
            cases b; exact h4 ⟨rfl, rfl, rfl⟩
            cases s; rotate_left; exact h17 ⟨rfl, rfl, rfl⟩
            cases g; exact h44 ⟨rfl, rfl, rfl⟩
            cases w; exact h50 ⟨rfl, rfl, rfl⟩
            cases c; rotate_left; exact h51 ⟨rfl, rfl, rfl⟩
            cases q; exact h57 ⟨rfl, rfl, rfl⟩
            cases o; exact h25 ⟨rfl, rfl, rfl⟩
            cases p; exact h26 ⟨rfl, rfl, rfl⟩
            exact h30 ⟨rfl, rfl, rfl⟩
          · cases q; rotate_left; exact h45 ⟨rfl, rfl, rfl⟩
            cases c; exact h57 ⟨rfl, rfl, rfl⟩
            cases s; exact h58 ⟨rfl, rfl, rfl⟩
            cases e; rotate_left; exact h17 ⟨rfl, rfl, rfl⟩
            cases b; rotate_left; exact h24 ⟨rfl, rfl, rfl⟩
            cases t; exact h33 ⟨rfl, rfl, rfl⟩
            cases p; exact h47 ⟨rfl, rfl, rfl⟩
            cases r; rotate_left; exact h53 ⟨rfl, rfl, rfl⟩
            cases g; exact h64 ⟨rfl, rfl, rfl⟩
            exact h2 ⟨rfl, rfl, rfl⟩
        · cases n; rotate_left; exact h36 ⟨rfl, rfl, rfl⟩
          cases r
          · cases b; exact h2 ⟨rfl, rfl, rfl⟩
            cases g; exact h64 ⟨rfl, rfl, rfl⟩
            cases d; rotate_left; exact h62 ⟨rfl, rfl, rfl⟩
            cases e; exact h32 ⟨rfl, rfl, rfl⟩
            cases s; rotate_left; exact h17 ⟨rfl, rfl, rfl⟩
            cases w; exact h50 ⟨rfl, rfl, rfl⟩
            cases c; rotate_left; exact h51 ⟨rfl, rfl, rfl⟩
            exact h54 ⟨rfl, rfl, rfl⟩
          · cases s; rotate_left; exact h52 ⟨rfl, rfl, rfl⟩
            cases w; exact h50 ⟨rfl, rfl, rfl⟩
            cases o
            · cases j; exact h14 ⟨rfl, rfl, rfl⟩
              cases i; exact h55 ⟨rfl, rfl, rfl⟩
              cases f; rotate_left; exact h7 ⟨rfl, rfl, rfl⟩
              cases p; rotate_left; exact h22 ⟨rfl, rfl, rfl⟩
              cases d; exact h28 ⟨rfl, rfl, rfl⟩
              cases m; exact h34 ⟨rfl, rfl, rfl⟩
              cases q; rotate_left; exact h45 ⟨rfl, rfl, rfl⟩
              cases t; rotate_left; exact h5 ⟨rfl, rfl, rfl⟩
              cases b; exact h4 ⟨rfl, rfl, rfl⟩
              cases c; rotate_left; exact h24 ⟨rfl, rfl, rfl⟩
              cases e; rotate_left; exact h29 ⟨rfl, rfl, rfl⟩
              cases g; exact h56 ⟨rfl, rfl, rfl⟩
              exact h62 ⟨rfl, rfl, rfl⟩
            · cases c; rotate_left; exact h27 ⟨rfl, rfl, rfl⟩
              cases e; rotate_left; exact h41 ⟨rfl, rfl, rfl⟩
              cases d; exact h54 ⟨rfl, rfl, rfl⟩
              cases g; exact h56 ⟨rfl, rfl, rfl⟩
              cases b; rotate_left; exact h62 ⟨rfl, rfl, rfl⟩
              cases t; rotate_left; exact h65 ⟨rfl, rfl, rfl⟩
              exact h4 ⟨rfl, rfl, rfl⟩
    · cases d
      · cases u; exact h60 ⟨rfl, rfl, rfl⟩
        cases c
        · cases b; exact h23 ⟨rfl, rfl, rfl⟩
          cases s; exact h54 ⟨rfl, rfl, rfl⟩
          cases q; rotate_left; exact h58 ⟨rfl, rfl, rfl⟩
          cases r; exact h59 ⟨rfl, rfl, rfl⟩
          cases k; exact h10 ⟨rfl, rfl, rfl⟩
          cases v; rotate_left; exact h18 ⟨rfl, rfl, rfl⟩
          cases m; exact h45 ⟨rfl, rfl, rfl⟩
          exact h52 ⟨rfl, rfl, rfl⟩
        · cases q; rotate_left; exact h57 ⟨rfl, rfl, rfl⟩
          cases k; exact h10 ⟨rfl, rfl, rfl⟩
          cases v
          · cases m; exact h45 ⟨rfl, rfl, rfl⟩
            cases r; exact h63 ⟨rfl, rfl, rfl⟩
            cases j; rotate_left; exact h15 ⟨rfl, rfl, rfl⟩
            cases o; rotate_left; exact h27 ⟨rfl, rfl, rfl⟩
            cases f; exact h28 ⟨rfl, rfl, rfl⟩
            cases w; exact h30 ⟨rfl, rfl, rfl⟩
            cases b; exact h39 ⟨rfl, rfl, rfl⟩
            exact h43 ⟨rfl, rfl, rfl⟩
          · cases b; rotate_left; exact h18 ⟨rfl, rfl, rfl⟩
            cases n; rotate_left; exact h36 ⟨rfl, rfl, rfl⟩
            cases r; exact h37 ⟨rfl, rfl, rfl⟩
            cases s; rotate_left; exact h52 ⟨rfl, rfl, rfl⟩
            cases t; exact h4 ⟨rfl, rfl, rfl⟩
            cases o; rotate_left; exact h27 ⟨rfl, rfl, rfl⟩
            cases f; exact h28 ⟨rfl, rfl, rfl⟩
            cases m; rotate_left; exact h43 ⟨rfl, rfl, rfl⟩
            cases g; exact h44 ⟨rfl, rfl, rfl⟩
            cases w; rotate_left; exact h51 ⟨rfl, rfl, rfl⟩
            cases i; exact h55 ⟨rfl, rfl, rfl⟩
            exact h65 ⟨rfl, rfl, rfl⟩
      · cases k
        · cases q; exact h10 ⟨rfl, rfl, rfl⟩
          cases u
          · cases w; exact h8 ⟨rfl, rfl, rfl⟩
            cases o; rotate_left; exact h38 ⟨rfl, rfl, rfl⟩
            cases g; exact h40 ⟨rfl, rfl, rfl⟩
            cases r
            · cases s; exact h9 ⟨rfl, rfl, rfl⟩
              cases c; exact h27 ⟨rfl, rfl, rfl⟩
              cases v; rotate_left; exact h51 ⟨rfl, rfl, rfl⟩
              cases e; rotate_left; exact h56 ⟨rfl, rfl, rfl⟩
              cases j; rotate_left; exact h6 ⟨rfl, rfl, rfl⟩
              cases f; exact h7 ⟨rfl, rfl, rfl⟩
              cases t; exact h33 ⟨rfl, rfl, rfl⟩
              cases n; exact h36 ⟨rfl, rfl, rfl⟩
              exact h41 ⟨rfl, rfl, rfl⟩
            · cases e; rotate_left; exact h32 ⟨rfl, rfl, rfl⟩
              cases t; exact h33 ⟨rfl, rfl, rfl⟩
              cases c; rotate_left; exact h59 ⟨rfl, rfl, rfl⟩
              cases v; rotate_left; exact h65 ⟨rfl, rfl, rfl⟩
              cases s; exact h1 ⟨rfl, rfl, rfl⟩
              cases m; exact h25 ⟨rfl, rfl, rfl⟩
              cases n; exact h36 ⟨rfl, rfl, rfl⟩
              cases b; rotate_left; exact h37 ⟨rfl, rfl, rfl⟩
              cases f; rotate_left; exact h43 ⟨rfl, rfl, rfl⟩
              cases p; exact h47 ⟨rfl, rfl, rfl⟩
              cases j; exact h7 ⟨rfl, rfl, rfl⟩
              cases i; exact h19 ⟨rfl, rfl, rfl⟩
              exact h22 ⟨rfl, rfl, rfl⟩
          · cases v; rotate_left; exact h31 ⟨rfl, rfl, rfl⟩
            cases c; rotate_left; exact h57 ⟨rfl, rfl, rfl⟩
            cases s; rotate_left; exact h58 ⟨rfl, rfl, rfl⟩
            exact h1 ⟨rfl, rfl, rfl⟩
        · cases g; rotate_left; exact h11 ⟨rfl, rfl, rfl⟩
          cases s; rotate_left; exact h13 ⟨rfl, rfl, rfl⟩
          cases m; exact h44 ⟨rfl, rfl, rfl⟩
          cases b
          · cases t; exact h4 ⟨rfl, rfl, rfl⟩
            cases j; rotate_left; exact h5 ⟨rfl, rfl, rfl⟩
            cases w; exact h48 ⟨rfl, rfl, rfl⟩
            cases o; rotate_left; exact h38 ⟨rfl, rfl, rfl⟩
            cases u; exact h40 ⟨rfl, rfl, rfl⟩
            cases i; exact h55 ⟨rfl, rfl, rfl⟩
            cases v; rotate_left; exact h31 ⟨rfl, rfl, rfl⟩
            cases q; exact h39 ⟨rfl, rfl, rfl⟩
            cases c; rotate_left; exact h57 ⟨rfl, rfl, rfl⟩
            cases r; exact h53 ⟨rfl, rfl, rfl⟩
            cases e; exact h56 ⟨rfl, rfl, rfl⟩
            exact h32 ⟨rfl, rfl, rfl⟩
          · cases v; rotate_left; exact h12 ⟨rfl, rfl, rfl⟩
            cases c; rotate_left; exact h24 ⟨rfl, rfl, rfl⟩
            cases e; rotate_left; exact h29 ⟨rfl, rfl, rfl⟩
            cases w; exact h51 ⟨rfl, rfl, rfl⟩
            cases r; exact h53 ⟨rfl, rfl, rfl⟩
            exact h56 ⟨rfl, rfl, rfl⟩
  · cases s
    · cases k
      · cases v; exact h1 ⟨rfl, rfl, rfl⟩
        cases r; exact h9 ⟨rfl, rfl, rfl⟩
        cases d; rotate_left; exact h63 ⟨rfl, rfl, rfl⟩
        cases l; exact h13 ⟨rfl, rfl, rfl⟩
        cases g; rotate_left; exact h64 ⟨rfl, rfl, rfl⟩
        cases m; exact h44 ⟨rfl, rfl, rfl⟩
        cases b; rotate_left; exact h12 ⟨rfl, rfl, rfl⟩
        cases c; exact h23 ⟨rfl, rfl, rfl⟩
        cases f; rotate_left; exact h43 ⟨rfl, rfl, rfl⟩
        cases w; rotate_left; exact h49 ⟨rfl, rfl, rfl⟩
        cases u; exact h62 ⟨rfl, rfl, rfl⟩
        cases j; rotate_left; exact h15 ⟨rfl, rfl, rfl⟩
        cases o; exact h28 ⟨rfl, rfl, rfl⟩
        cases e; rotate_left; exact h41 ⟨rfl, rfl, rfl⟩
        cases q; rotate_left; exact h57 ⟨rfl, rfl, rfl⟩
        cases i; rotate_left; exact h61 ⟨rfl, rfl, rfl⟩
        cases t; exact h5 ⟨rfl, rfl, rfl⟩
        exact h19 ⟨rfl, rfl, rfl⟩
      · cases l
        · cases u
          · cases q; exact h58 ⟨rfl, rfl, rfl⟩
            cases v
            · cases b; exact h18 ⟨rfl, rfl, rfl⟩
              cases d; exact h31 ⟨rfl, rfl, rfl⟩
              cases f; exact h42 ⟨rfl, rfl, rfl⟩
              cases n; rotate_left; exact h35 ⟨rfl, rfl, rfl⟩
              cases m
              · cases j; exact h15 ⟨rfl, rfl, rfl⟩
                cases p; exact h34 ⟨rfl, rfl, rfl⟩
                cases g; exact h44 ⟨rfl, rfl, rfl⟩
                cases e; rotate_left; exact h66 ⟨rfl, rfl, rfl⟩
                cases t; rotate_left; exact h5 ⟨rfl, rfl, rfl⟩
                exact h33 ⟨rfl, rfl, rfl⟩
              · cases c; rotate_left; exact h24 ⟨rfl, rfl, rfl⟩
                cases e; rotate_left; exact h29 ⟨rfl, rfl, rfl⟩
                cases t; exact h33 ⟨rfl, rfl, rfl⟩
                cases g; rotate_left; exact h46 ⟨rfl, rfl, rfl⟩
                cases w; exact h51 ⟨rfl, rfl, rfl⟩
                cases r; exact h53 ⟨rfl, rfl, rfl⟩
                exact h56 ⟨rfl, rfl, rfl⟩
            · cases m
              · cases j; exact h15 ⟨rfl, rfl, rfl⟩
                cases g; exact h44 ⟨rfl, rfl, rfl⟩
                cases r
                · cases b; exact h2 ⟨rfl, rfl, rfl⟩
                  cases o; rotate_left; exact h39 ⟨rfl, rfl, rfl⟩
                  cases f; exact h43 ⟨rfl, rfl, rfl⟩
                  cases c; exact h25 ⟨rfl, rfl, rfl⟩
                  cases n; rotate_left; exact h35 ⟨rfl, rfl, rfl⟩
                  cases w; rotate_left; exact h51 ⟨rfl, rfl, rfl⟩
                  cases p; exact h34 ⟨rfl, rfl, rfl⟩
                  cases d; exact h38 ⟨rfl, rfl, rfl⟩
                  cases e; rotate_left; exact h66 ⟨rfl, rfl, rfl⟩
                  cases t; rotate_left; exact h5 ⟨rfl, rfl, rfl⟩
                  exact h33 ⟨rfl, rfl, rfl⟩
                · cases d; rotate_left; exact h63 ⟨rfl, rfl, rfl⟩
                  cases t; rotate_left; exact h65 ⟨rfl, rfl, rfl⟩
                  cases e; exact h33 ⟨rfl, rfl, rfl⟩
                  cases o; rotate_left; exact h41 ⟨rfl, rfl, rfl⟩
                  cases c; exact h25 ⟨rfl, rfl, rfl⟩
                  cases f; exact h28 ⟨rfl, rfl, rfl⟩
                  cases n; rotate_left; exact h35 ⟨rfl, rfl, rfl⟩
                  cases w; exact h38 ⟨rfl, rfl, rfl⟩
                  exact h51 ⟨rfl, rfl, rfl⟩
              · cases d; rotate_left; exact h45 ⟨rfl, rfl, rfl⟩
                cases o
                · cases j; exact h14 ⟨rfl, rfl, rfl⟩
                  cases f; exact h28 ⟨rfl, rfl, rfl⟩
                  cases n; rotate_left; exact h35 ⟨rfl, rfl, rfl⟩
                  cases w; exact h38 ⟨rfl, rfl, rfl⟩
                  cases g; exact h40 ⟨rfl, rfl, rfl⟩
                  cases b; rotate_left; exact h46 ⟨rfl, rfl, rfl⟩
                  cases c; rotate_left; exact h51 ⟨rfl, rfl, rfl⟩
                  cases r; exact h2 ⟨rfl, rfl, rfl⟩
                  exact h23 ⟨rfl, rfl, rfl⟩
                · cases b; rotate_left; exact h39 ⟨rfl, rfl, rfl⟩
                  cases g; exact h62 ⟨rfl, rfl, rfl⟩
                  cases r; exact h2 ⟨rfl, rfl, rfl⟩
                  cases c; exact h23 ⟨rfl, rfl, rfl⟩
                  exact h27 ⟨rfl, rfl, rfl⟩
          · cases m
            · cases g; exact h44 ⟨rfl, rfl, rfl⟩
              cases b
              · cases r; exact h2 ⟨rfl, rfl, rfl⟩
                cases v; exact h12 ⟨rfl, rfl, rfl⟩
                cases n; rotate_left; exact h36 ⟨rfl, rfl, rfl⟩
                cases d; rotate_left; exact h63 ⟨rfl, rfl, rfl⟩
                cases t; rotate_left; exact h65 ⟨rfl, rfl, rfl⟩
                cases c; exact h23 ⟨rfl, rfl, rfl⟩
                cases o; rotate_left; exact h27 ⟨rfl, rfl, rfl⟩
                cases f; exact h28 ⟨rfl, rfl, rfl⟩
                cases e; exact h29 ⟨rfl, rfl, rfl⟩
                cases p; exact h34 ⟨rfl, rfl, rfl⟩
                cases w; exact h38 ⟨rfl, rfl, rfl⟩
                exact h51 ⟨rfl, rfl, rfl⟩
              · cases p; rotate_left; exact h47 ⟨rfl, rfl, rfl⟩
                cases d; rotate_left; exact h62 ⟨rfl, rfl, rfl⟩
                cases c; exact h26 ⟨rfl, rfl, rfl⟩
                cases n; exact h34 ⟨rfl, rfl, rfl⟩
                cases v; rotate_left; exact h36 ⟨rfl, rfl, rfl⟩
                cases f; exact h42 ⟨rfl, rfl, rfl⟩
                cases q; exact h45 ⟨rfl, rfl, rfl⟩
                cases j; rotate_left; exact h7 ⟨rfl, rfl, rfl⟩
                cases o; exact h14 ⟨rfl, rfl, rfl⟩
                cases r; rotate_left; exact h27 ⟨rfl, rfl, rfl⟩
                cases e; exact h32 ⟨rfl, rfl, rfl⟩
                exact h35 ⟨rfl, rfl, rfl⟩
            · cases i; rotate_left; exact h61 ⟨rfl, rfl, rfl⟩
              cases b
              · cases r; exact h2 ⟨rfl, rfl, rfl⟩
                cases e; exact h19 ⟨rfl, rfl, rfl⟩
                cases v
                · cases f; exact h42 ⟨rfl, rfl, rfl⟩
                  cases j; rotate_left; exact h7 ⟨rfl, rfl, rfl⟩
                  cases o; exact h14 ⟨rfl, rfl, rfl⟩
                  cases c; rotate_left; exact h27 ⟨rfl, rfl, rfl⟩
                  cases g; exact h6 ⟨rfl, rfl, rfl⟩
                  cases d; exact h23 ⟨rfl, rfl, rfl⟩
                  exact h66 ⟨rfl, rfl, rfl⟩
                · cases n; rotate_left; exact h36 ⟨rfl, rfl, rfl⟩
                  cases o; rotate_left; exact h41 ⟨rfl, rfl, rfl⟩
                  cases d; rotate_left; exact h63 ⟨rfl, rfl, rfl⟩
                  cases j; exact h14 ⟨rfl, rfl, rfl⟩
                  cases c; exact h23 ⟨rfl, rfl, rfl⟩
                  cases f; exact h28 ⟨rfl, rfl, rfl⟩
                  cases w; exact h38 ⟨rfl, rfl, rfl⟩
                  cases g; rotate_left; exact h51 ⟨rfl, rfl, rfl⟩
                  exact h7 ⟨rfl, rfl, rfl⟩
              · cases g; rotate_left; exact h46 ⟨rfl, rfl, rfl⟩
                cases p; rotate_left; exact h47 ⟨rfl, rfl, rfl⟩
                cases f; exact h20 ⟨rfl, rfl, rfl⟩
                cases j; rotate_left; exact h7 ⟨rfl, rfl, rfl⟩
                cases o; exact h14 ⟨rfl, rfl, rfl⟩
                cases r; exact h22 ⟨rfl, rfl, rfl⟩
                cases c; rotate_left; exact h27 ⟨rfl, rfl, rfl⟩
                cases e; exact h56 ⟨rfl, rfl, rfl⟩
                exact h6 ⟨rfl, rfl, rfl⟩
        · cases o; rotate_left; exact h16 ⟨rfl, rfl, rfl⟩
          cases g
          · cases u; exact h40 ⟨rfl, rfl, rfl⟩
            cases m; exact h44 ⟨rfl, rfl, rfl⟩
            cases i; rotate_left; exact h61 ⟨rfl, rfl, rfl⟩
            cases j; rotate_left; exact h15 ⟨rfl, rfl, rfl⟩
            cases v
            · cases c
              · cases w; exact h51 ⟨rfl, rfl, rfl⟩
                cases r; exact h53 ⟨rfl, rfl, rfl⟩
                cases e; exact h56 ⟨rfl, rfl, rfl⟩
                cases d; rotate_left; exact h32 ⟨rfl, rfl, rfl⟩
                cases f; rotate_left; exact h43 ⟨rfl, rfl, rfl⟩
                cases p; exact h20 ⟨rfl, rfl, rfl⟩
                cases b; exact h23 ⟨rfl, rfl, rfl⟩
                exact h28 ⟨rfl, rfl, rfl⟩
              · cases w; rotate_left; exact h49 ⟨rfl, rfl, rfl⟩
                cases q; rotate_left; exact h57 ⟨rfl, rfl, rfl⟩
                exact h21 ⟨rfl, rfl, rfl⟩
            · cases b; rotate_left; exact h12 ⟨rfl, rfl, rfl⟩
              cases e; exact h19 ⟨rfl, rfl, rfl⟩
              cases d; rotate_left; exact h31 ⟨rfl, rfl, rfl⟩
              cases n; rotate_left; exact h36 ⟨rfl, rfl, rfl⟩
              cases c; exact h23 ⟨rfl, rfl, rfl⟩
              cases f; exact h28 ⟨rfl, rfl, rfl⟩
              cases w; exact h30 ⟨rfl, rfl, rfl⟩
              cases r; rotate_left; exact h43 ⟨rfl, rfl, rfl⟩
              exact h49 ⟨rfl, rfl, rfl⟩
          · cases d; rotate_left; exact h11 ⟨rfl, rfl, rfl⟩
            cases f; exact h28 ⟨rfl, rfl, rfl⟩
            cases r; rotate_left; exact h64 ⟨rfl, rfl, rfl⟩
            cases c
            · cases b; exact h23 ⟨rfl, rfl, rfl⟩
              cases m; exact h25 ⟨rfl, rfl, rfl⟩
              exact h46 ⟨rfl, rfl, rfl⟩
            · cases j; rotate_left; exact h6 ⟨rfl, rfl, rfl⟩
              cases w; exact h30 ⟨rfl, rfl, rfl⟩
              exact h49 ⟨rfl, rfl, rfl⟩
    · cases w
      · cases i
        · cases q; exact h21 ⟨rfl, rfl, rfl⟩
          cases u
          · cases k; exact h8 ⟨rfl, rfl, rfl⟩
            cases d
            · cases o
              · cases f; exact h28 ⟨rfl, rfl, rfl⟩
                cases j; exact h30 ⟨rfl, rfl, rfl⟩
                cases n; rotate_left; exact h35 ⟨rfl, rfl, rfl⟩
                cases l; exact h38 ⟨rfl, rfl, rfl⟩
                cases g; exact h40 ⟨rfl, rfl, rfl⟩
                cases v; rotate_left; exact h42 ⟨rfl, rfl, rfl⟩
                cases r; rotate_left; exact h64 ⟨rfl, rfl, rfl⟩
                cases c; rotate_left; exact h6 ⟨rfl, rfl, rfl⟩
                cases b; exact h23 ⟨rfl, rfl, rfl⟩
                cases m; exact h25 ⟨rfl, rfl, rfl⟩
                cases e; exact h41 ⟨rfl, rfl, rfl⟩
                exact h46 ⟨rfl, rfl, rfl⟩
              · cases l; rotate_left; exact h16 ⟨rfl, rfl, rfl⟩
                cases v; exact h31 ⟨rfl, rfl, rfl⟩
                cases b; rotate_left; exact h39 ⟨rfl, rfl, rfl⟩
                cases g; exact h62 ⟨rfl, rfl, rfl⟩
                cases r; exact h2 ⟨rfl, rfl, rfl⟩
                cases e; rotate_left; exact h17 ⟨rfl, rfl, rfl⟩
                exact h19 ⟨rfl, rfl, rfl⟩
            · cases l; rotate_left; exact h13 ⟨rfl, rfl, rfl⟩
              cases c; rotate_left; exact h54 ⟨rfl, rfl, rfl⟩
              cases v
              · cases b; exact h18 ⟨rfl, rfl, rfl⟩
                cases g; exact h51 ⟨rfl, rfl, rfl⟩
                cases e; rotate_left; exact h66 ⟨rfl, rfl, rfl⟩
                cases t; exact h33 ⟨rfl, rfl, rfl⟩
                cases m; rotate_left; exact h46 ⟨rfl, rfl, rfl⟩
                cases j; rotate_left; exact h5 ⟨rfl, rfl, rfl⟩
                exact h15 ⟨rfl, rfl, rfl⟩
              · cases e; rotate_left; exact h17 ⟨rfl, rfl, rfl⟩
                cases b; exact h19 ⟨rfl, rfl, rfl⟩
                cases t; exact h33 ⟨rfl, rfl, rfl⟩
                cases o; rotate_left; exact h39 ⟨rfl, rfl, rfl⟩
                cases g; exact h40 ⟨rfl, rfl, rfl⟩
                cases m; rotate_left; exact h45 ⟨rfl, rfl, rfl⟩
                cases r; rotate_left; exact h63 ⟨rfl, rfl, rfl⟩
                cases j; rotate_left; exact h5 ⟨rfl, rfl, rfl⟩
                exact h15 ⟨rfl, rfl, rfl⟩
          · cases l; rotate_left; exact h58 ⟨rfl, rfl, rfl⟩
            cases b
            · cases r; exact h2 ⟨rfl, rfl, rfl⟩
              cases e; exact h19 ⟨rfl, rfl, rfl⟩
              cases k; rotate_left; exact h52 ⟨rfl, rfl, rfl⟩
              cases d
              · cases g; exact h11 ⟨rfl, rfl, rfl⟩
                cases c; exact h23 ⟨rfl, rfl, rfl⟩
                cases o; exact h38 ⟨rfl, rfl, rfl⟩
                cases v; rotate_left; exact h41 ⟨rfl, rfl, rfl⟩
                exact h56 ⟨rfl, rfl, rfl⟩
              · cases c; rotate_left; exact h54 ⟨rfl, rfl, rfl⟩
                cases v; rotate_left; exact h63 ⟨rfl, rfl, rfl⟩
                cases g; rotate_left; exact h66 ⟨rfl, rfl, rfl⟩
                cases j; exact h6 ⟨rfl, rfl, rfl⟩
                cases m; exact h12 ⟨rfl, rfl, rfl⟩
                exact h51 ⟨rfl, rfl, rfl⟩
            · cases p; rotate_left; exact h47 ⟨rfl, rfl, rfl⟩
              cases f; exact h20 ⟨rfl, rfl, rfl⟩
              cases d
              · cases o; exact h38 ⟨rfl, rfl, rfl⟩
                cases v; rotate_left; exact h39 ⟨rfl, rfl, rfl⟩
                cases k
                · cases g; exact h11 ⟨rfl, rfl, rfl⟩
                  cases m; rotate_left; exact h46 ⟨rfl, rfl, rfl⟩
                  cases c; exact h26 ⟨rfl, rfl, rfl⟩
                  cases n; exact h34 ⟨rfl, rfl, rfl⟩
                  cases r; rotate_left; exact h37 ⟨rfl, rfl, rfl⟩
                  cases e; rotate_left; exact h56 ⟨rfl, rfl, rfl⟩
                  cases j; exact h22 ⟨rfl, rfl, rfl⟩
                  exact h32 ⟨rfl, rfl, rfl⟩
                · cases j; rotate_left; exact h7 ⟨rfl, rfl, rfl⟩
                  cases r; exact h22 ⟨rfl, rfl, rfl⟩
                  cases c; rotate_left; exact h27 ⟨rfl, rfl, rfl⟩
                  cases n; rotate_left; exact h35 ⟨rfl, rfl, rfl⟩
                  cases g; exact h51 ⟨rfl, rfl, rfl⟩
                  exact h52 ⟨rfl, rfl, rfl⟩
              · cases c; rotate_left; exact h54 ⟨rfl, rfl, rfl⟩
                cases g; rotate_left; exact h62 ⟨rfl, rfl, rfl⟩
                cases j; exact h6 ⟨rfl, rfl, rfl⟩
                cases k; rotate_left; exact h7 ⟨rfl, rfl, rfl⟩
                cases m; exact h26 ⟨rfl, rfl, rfl⟩
                cases e; rotate_left; exact h29 ⟨rfl, rfl, rfl⟩
                cases v; rotate_left; exact h45 ⟨rfl, rfl, rfl⟩
                exact h51 ⟨rfl, rfl, rfl⟩
        · cases o; rotate_left; exact h55 ⟨rfl, rfl, rfl⟩
          cases d
          · cases f; exact h28 ⟨rfl, rfl, rfl⟩
            cases j; exact h30 ⟨rfl, rfl, rfl⟩
            cases l; exact h38 ⟨rfl, rfl, rfl⟩
            cases v; rotate_left; exact h42 ⟨rfl, rfl, rfl⟩
            cases u
            · cases k; exact h8 ⟨rfl, rfl, rfl⟩
              cases g; exact h40 ⟨rfl, rfl, rfl⟩
              cases r; rotate_left; exact h64 ⟨rfl, rfl, rfl⟩
              cases c; rotate_left; exact h6 ⟨rfl, rfl, rfl⟩
              cases b; exact h23 ⟨rfl, rfl, rfl⟩
              cases m; exact h25 ⟨rfl, rfl, rfl⟩
              cases e; exact h41 ⟨rfl, rfl, rfl⟩
              exact h46 ⟨rfl, rfl, rfl⟩
            · cases k; rotate_left; exact h7 ⟨rfl, rfl, rfl⟩
              cases m; rotate_left; exact h15 ⟨rfl, rfl, rfl⟩
              cases c; exact h25 ⟨rfl, rfl, rfl⟩
              cases q; exact h45 ⟨rfl, rfl, rfl⟩
              exact h57 ⟨rfl, rfl, rfl⟩
          · cases c; rotate_left; exact h54 ⟨rfl, rfl, rfl⟩
            cases m; exact h25 ⟨rfl, rfl, rfl⟩
            cases u; rotate_left; exact h61 ⟨rfl, rfl, rfl⟩
            cases k; exact h8 ⟨rfl, rfl, rfl⟩
            cases l; rotate_left; exact h13 ⟨rfl, rfl, rfl⟩
            cases g; exact h40 ⟨rfl, rfl, rfl⟩
            cases b; rotate_left; exact h46 ⟨rfl, rfl, rfl⟩
            cases q; exact h57 ⟨rfl, rfl, rfl⟩
            cases e; rotate_left; exact h66 ⟨rfl, rfl, rfl⟩
            cases r; exact h2 ⟨rfl, rfl, rfl⟩
            cases v; exact h18 ⟨rfl, rfl, rfl⟩
            cases t; exact h33 ⟨rfl, rfl, rfl⟩
            exact h45 ⟨rfl, rfl, rfl⟩
      · cases j; rotate_left; exact h48 ⟨rfl, rfl, rfl⟩
        cases l; rotate_left; exact h50 ⟨rfl, rfl, rfl⟩
        cases c
        · cases g; exact h6 ⟨rfl, rfl, rfl⟩
          cases m
          · cases u; exact h15 ⟨rfl, rfl, rfl⟩
            cases o; exact h25 ⟨rfl, rfl, rfl⟩
            cases p; exact h26 ⟨rfl, rfl, rfl⟩
            cases b; rotate_left; exact h47 ⟨rfl, rfl, rfl⟩
            cases i; rotate_left; exact h55 ⟨rfl, rfl, rfl⟩
            cases r; exact h2 ⟨rfl, rfl, rfl⟩
            cases v; exact h12 ⟨rfl, rfl, rfl⟩
            cases e; exact h19 ⟨rfl, rfl, rfl⟩
            cases d; exact h23 ⟨rfl, rfl, rfl⟩
            exact h41 ⟨rfl, rfl, rfl⟩
          · cases b; rotate_left; exact h46 ⟨rfl, rfl, rfl⟩
            cases r; exact h2 ⟨rfl, rfl, rfl⟩
            cases d; exact h23 ⟨rfl, rfl, rfl⟩
            cases v; rotate_left; exact h63 ⟨rfl, rfl, rfl⟩
            cases e; rotate_left; exact h66 ⟨rfl, rfl, rfl⟩
            cases u; exact h18 ⟨rfl, rfl, rfl⟩
            cases i; exact h19 ⟨rfl, rfl, rfl⟩
            cases k; rotate_left; exact h52 ⟨rfl, rfl, rfl⟩
            cases o; rotate_left; exact h55 ⟨rfl, rfl, rfl⟩
            exact h61 ⟨rfl, rfl, rfl⟩
        · cases d; rotate_left; exact h54 ⟨rfl, rfl, rfl⟩
          cases v
          · cases u; exact h31 ⟨rfl, rfl, rfl⟩
            cases r
            · cases b; exact h2 ⟨rfl, rfl, rfl⟩
              cases e; exact h32 ⟨rfl, rfl, rfl⟩
              cases p; rotate_left; exact h47 ⟨rfl, rfl, rfl⟩
              cases g; rotate_left; exact h56 ⟨rfl, rfl, rfl⟩
              cases t; exact h65 ⟨rfl, rfl, rfl⟩
              cases k; exact h11 ⟨rfl, rfl, rfl⟩
              cases i; exact h22 ⟨rfl, rfl, rfl⟩
              cases o; rotate_left; exact h55 ⟨rfl, rfl, rfl⟩
              cases m; rotate_left; exact h61 ⟨rfl, rfl, rfl⟩
              cases f; exact h28 ⟨rfl, rfl, rfl⟩
              cases n; exact h34 ⟨rfl, rfl, rfl⟩
              cases q; rotate_left; exact h35 ⟨rfl, rfl, rfl⟩
              exact h45 ⟨rfl, rfl, rfl⟩
            · cases k; rotate_left; exact h52 ⟨rfl, rfl, rfl⟩
              cases t; exact h5 ⟨rfl, rfl, rfl⟩
              cases g; exact h11 ⟨rfl, rfl, rfl⟩
              cases e; rotate_left; exact h56 ⟨rfl, rfl, rfl⟩
              cases b
              · cases m; exact h12 ⟨rfl, rfl, rfl⟩
                cases i; exact h19 ⟨rfl, rfl, rfl⟩
                cases o; rotate_left; exact h55 ⟨rfl, rfl, rfl⟩
                exact h61 ⟨rfl, rfl, rfl⟩
              · cases m; rotate_left; exact h46 ⟨rfl, rfl, rfl⟩
                cases p; rotate_left; exact h47 ⟨rfl, rfl, rfl⟩
                cases n; exact h34 ⟨rfl, rfl, rfl⟩
                cases q; rotate_left; exact h37 ⟨rfl, rfl, rfl⟩
                exact h45 ⟨rfl, rfl, rfl⟩
          · cases g; rotate_left; exact h51 ⟨rfl, rfl, rfl⟩
            cases r; rotate_left; exact h53 ⟨rfl, rfl, rfl⟩
            cases b; exact h2 ⟨rfl, rfl, rfl⟩
            cases k; exact h11 ⟨rfl, rfl, rfl⟩
            cases e; rotate_left; exact h17 ⟨rfl, rfl, rfl⟩
            exact h32 ⟨rfl, rfl, rfl⟩

theorem force
    (a b c d e f g h i j k l m n o p q r s t u v w : Bool) :
    M a s v k ∨
    M a r b l ∨
    M a h v l ∨
    M b h t a ∨
    M j t d k ∨
    M j g c l ∨
    M k u f j ∨
    M k u w a ∨
    M k r s a ∨
    M k h q a ∨
    M k g d l ∨
    M l m v b ∨
    M l s d k ∨
    M l s o j ∨
    M l u m j ∨
    M l h o k ∨
    M v s e k ∨
    M v u b l ∨
    M i e b a ∨
    M i p f a ∨
    M i q w a ∨
    M i r p j ∨
    M c d b a ∨
    M c m d b ∨
    M c m o a ∨
    M c p m a ∨
    M c r o k ∨
    M d f o a ∨
    M d m e b ∨
    M d w o j ∨
    M d u v l ∨
    M d r e l ∨
    M e u t a ∨
    M n m p a ∨
    M n q f k ∨
    M n u k v ∨
    M n r q b ∨
    M o w d l ∨
    M o q b v ∨
    M o u g a ∨
    M o r e v ∨
    M f s l v ∨
    M f r m l ∨
    M m s g a ∨
    M m q d v ∨
    M m h g b ∨
    M p u h b ∨
    M w s h j ∨
    M w h l c ∨
    M w h s l ∨
    M w g v c ∨
    M s u r k ∨
    M s r v c ∨
    M s h d c ∨
    M s h o i ∨
    M s g e c ∨
    M q u l c ∨
    M q u s l ∨
    M q r d c ∨
    M u h a d ∨
    M u h m i ∨
    M u g b d ∨
    M r h v d ∨
    M r h g l ∨
    M r g t v ∨
    M h g e d := by
  cases a with
  | false =>
    exact forceFalse false rfl b c d e f g h i j k l m n o p q r s t u v w
  | true =>
    have H := forceFalse (!true) rfl (!b) (!c) (!d) (!e) (!f) (!g) (!h) (!i)
      (!j) (!k) (!l) (!m) (!n) (!o) (!p) (!q) (!r) (!s) (!t) (!u) (!v) (!w)
    repeat'
      refine Or.imp monoNot ?_ H
      clear H; intro H
    exact monoNot H

theorem liftEdge
    {K N x y z w : Nat}
    (C : Nat → Bool)
    (hm : M (C x) (C y) (C z) (C w))
    (hv : Valid N x y z w)
    (he : x + y = z + K * w) :
    Hit K N C :=
  ⟨x, y, z, w, hv, he, hm⟩

theorem upperShift (S : Nat) (C : Nat → Bool) :
    Hit (4 * S + 9)
      (4 * (S * S) + 22 * S + 31) C := by
  let a : Nat := 1
  let b : Nat := 2
  let c := 2 * S + 5
  let d := 2 * S + 6
  let e := 2 * S + 7
  let f := 8 * S + 18
  let g := 4 * (S * S) + 22 * S + 31
  let h := 4 * (S * S) + 22 * S + 30
  let i := 2 * S + 4
  let j := S + 1
  let k := S + 2
  let l := S + 3
  let m := 8 * S + 19
  let n := 6 * S + 13
  let o := 6 * S + 15
  let p := 10 * S + 23
  let q := 4 * (S * S) + 19 * S + 23
  let r := 4 * (S * S) + 21 * S + 28
  let s := 4 * (S * S) + 18 * S + 21
  let t := 4 * (S * S) + 18 * S + 23
  let u := 4 * (S * S) + 20 * S + 25
  let v := S + 4
  let w := 4 * (S * S) + 17 * S + 18
  have H := force
    (C a) (C b) (C c) (C d) (C e) (C f)
    (C g) (C h) (C i) (C j) (C k) (C l)
    (C m) (C n) (C o) (C p) (C q) (C r)
    (C s) (C t) (C u) (C v) (C w)
  repeat' (apply Or.elim H <;> clear H <;> intro H)
  all_goals
    refine liftEdge C H ?_ ?_
    · clear H
      dsimp only [Valid, a, b, c, d, e, f, g, h, i, j,
        k, l, m, n, o, p, q, r, s, t, u, v, w]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
    · clear H
      dsimp only [a, b, c, d, e, f, g, h, i, j,
        k, l, m, n, o, p, q, r, s, t, u, v, w]
      grind

theorem redImpossible
    (m k x y z w : Nat)
    (hk : 2 * m = k + 1)
    (hm : 5 ≤ m)
    (hx : 1 ≤ x)
    (hy : 1 ≤ y)
    (hz : 1 ≤ z)
    (hw : 1 ≤ w)
    (hxy : x ≠ y)
    (hxz : x ≠ z)
    (hyz : y ≠ z)
    (rx : x ≤ m ∨ x = k ∨ x = 2 * k)
    (ry : y ≤ m ∨ y = k ∨ y = 2 * k)
    (rz : z ≤ m ∨ z = k ∨ z = 2 * k)
    (he : x + y = z + k * w) :
    False := by
  have hs : x + y ≤ 3 * k := by omega
  have hw2 : w ≤ 2 := by
    by_cases h : 3 ≤ w
    · have hh := Nat.mul_le_mul_left k h
      omega
    · omega
  have hw' : w = 1 ∨ w = 2 := by omega
  cases hw' with
  | inl h =>
    subst w
    rw [Nat.mul_one] at he
    omega
  | inr h =>
    subst w
    rw [Nat.mul_comm k 2] at he
    omega

theorem blueImpossible
    (m k B x y z w : Nat)
    (hk : 1 ≤ k)
    (hb : k * (m + 1) + m + 2 = 2 * B + 1)
    (hx : x ≤ B)
    (hy : y ≤ B)
    (hxy : x ≠ y)
    (hzw : z ≠ w)
    (bz : m < z)
    (bw : m < w)
    (he : x + y = z + k * w) :
    False := by
  have hsum : x + y < 2 * B := by omega
  by_cases h : w = m + 1
  · rw [h] at he
    omega
  · have hw : m + 2 ≤ w := by omega
    have hh := Nat.mul_le_mul_left k hw
    have heq : k * (m + 2) = k * (m + 1) + k := by
      rw [Nat.mul_succ]
    omega

theorem lowerGeneral
    (m k B : Nat)
    (hm : 5 ≤ m)
    (hk : 2 * m = k + 1)
    (hb : k * (m + 1) + m + 2 = 2 * B + 1) :
    ¬ Hit k B (paint m k) := by
  intro H
  obtain ⟨x, y, z, w, hv, he, hc⟩ := H
  obtain ⟨hx, hX, hy, hY, hz, _hZ, hw, _hW,
    hxy, hxz, _hxw, hyz, _hyw, hzw⟩ := hv
  rw [monoCases] at hc
  cases hc with
  | inl red =>
    obtain ⟨rx, ry, rz, _rw⟩ := red
    simp [paint] at rx ry rz
    exact redImpossible m k x y z w hk hm
      hx hy hz hw hxy hxz hyz rx ry rz he
  | inr blue =>
    obtain ⟨_bx, _by, bz, bw⟩ := blue
    simp [paint] at bz bw
    exact blueImpossible m k B x y z w
      (by omega) hb hX hY hxy hzw
      (by omega) (by omega) he

theorem exactShift (S : Nat) :
    Exact (4 * S + 9)
      (4 * (S * S) + 22 * S + 31) := by
  constructor
  · exact upperShift S
  · refine ⟨paint (2 * S + 5) (4 * S + 9), ?_⟩
    apply lowerGeneral
    · omega
    · omega
    · have hb :
          (4 * S + 9) * (2 * S + 5 + 1) +
            (2 * S + 5) + 2 =
          2 * (4 * (S * S) + 22 * S + 30) + 1 := by
        grind
      omega

theorem exactOne (t : Nat) (ht : 2 ≤ t) :
    Exact (4 * t + 1) (4 * (t * t) + 6 * t + 3) := by
  obtain ⟨S, hS⟩ := Nat.exists_eq_add_of_le ht
  subst t
  have hk : 4 * (2 + S) + 1 = 4 * S + 9 := by
    omega
  have hn :
      4 * ((2 + S) * (2 + S)) + 6 * (2 + S) + 3 =
      4 * (S * S) + 22 * S + 31 := by
    grind
  rw [hk, hn]
  exact exactShift S

def paintFive (x : Nat) : Bool :=
  decide (x ≤ 3 ∨ x = 5 ∨ x = 9 ∨ x = 10)

theorem thresholdControl :
    ¬ Hit 5 13 paintFive := by
  intro H
  obtain ⟨x, y, z, w, hv, he, hc⟩ := H
  obtain ⟨hx, hX, hy, hY, hz, hZ, hw, hW,
    hxy, hxz, hxw, hyz, hyw, hzw⟩ := hv
  rw [monoCases] at hc
  cases hc with
  | inl red =>
    obtain ⟨rx, ry, rz, rw'⟩ := red
    simp [paintFive] at rx ry rz rw'
    omega
  | inr blue =>
    obtain ⟨bx, by', bz, bw⟩ := blue
    simp [paintFive] at bx by' bz bw
    omega

end TowellOne
