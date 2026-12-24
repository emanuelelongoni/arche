import Arche.Lessons.Counting.Catalan
import Mathlib.Tactic

/-! Paths with the steps up and down that never go below `0`, used by both proofs of the
determinants of Catalan numbers. -/

namespace Arche.Lessons.LatticePaths.SharedB

/-- `Stays h k l`: from the height `h` the steps `l` (`true` is a step up, `false` is a step down)
lead to the height `k`. The heights are natural numbers, so the path never goes below `0`. -/
def Stays : ℕ → ℕ → List Bool → Prop
  | h, k, [] => h = k
  | h, k, true :: l => Stays (h+1) k l
  | h, k, false :: l => ∃ g, h = g+1 ∧ Stays g k l

lemma stays_append {h k : ℕ} {x y : List Bool} :
    Stays h k (x ++ y) ↔ ∃ u, Stays h u x ∧ Stays u k y := by
  induction x generalizing h with
  | nil => simp [Stays]
  | cons s x ih =>
    cases s
    · simp only [List.cons_append, Stays, ih]
      constructor
      · rintro ⟨g, e, u, a, b⟩; exact ⟨u, ⟨g, e, a⟩, b⟩
      · rintro ⟨u, ⟨g, e, a⟩, b⟩; exact ⟨g, e, u, a, b⟩
    · simp only [List.cons_append, Stays, ih]

lemma stays_end {h k k' : ℕ} {x : List Bool} (a : Stays h k x) (b : Stays h k' x) : k = k' := by
  induction x generalizing h with
  | nil => exact a.symm.trans b
  | cons s x ih =>
    cases s
    · obtain ⟨g, rfl, a⟩ := a
      obtain ⟨g', e, b⟩ := b
      obtain rfl : g = g' := by omega
      exact ih a b
    · exact ih a b

/-- The height changes by at most the number of steps, and has the parity of this number. -/
lemma stays_height {h k : ℕ} {x : List Bool} (a : Stays h k x) :
    k ≤ h + x.length ∧ h ≤ k + x.length ∧ (h + k + x.length) % 2 = 0 := by
  induction x generalizing h with
  | nil => obtain rfl : h = k := a; simp; omega
  | cons s x ih =>
    cases s
    · obtain ⟨g, rfl, a⟩ := a
      have := ih a
      simp only [List.length_cons]; omega
    · have := ih a
      simp only [List.length_cons]; omega

/-- The path reaches the greatest possible height exactly if it goes up only. -/
lemma stays_up {h m : ℕ} {x : List Bool} (len : x.length = m) :
    Stays h (h+m) x ↔ x = List.replicate m true := by
  subst len
  induction x generalizing h with
  | nil => simp [Stays]
  | cons s x ih =>
    cases s
    · simp only [List.length_cons, List.replicate_succ, List.cons.injEq, Bool.false_eq_true,
        false_and, iff_false]
      rintro ⟨g, e, a⟩
      have := (stays_height a).1
      omega
    · simp only [Stays, List.length_cons, List.replicate_succ, List.cons.injEq, true_and]
      rw [← ih (h := h+1), show h+1+x.length = h+(x.length+1) by omega]

/-- The path read backwards. -/
def back (x : List Bool) : List Bool := (x.map not).reverse

lemma back_back (x : List Bool) : back (back x) = x := by
  simp [back, List.map_reverse, Function.comp_def]

lemma length_back (x : List Bool) : (back x).length = x.length := by simp [back]

lemma stays_back {h k : ℕ} {x : List Bool} (a : Stays h k x) : Stays k h (back x) := by
  induction x generalizing h with
  | nil => exact Eq.symm a
  | cons s x ih =>
    rw [back, List.map_cons, List.reverse_cons, stays_append]
    cases s
    · obtain ⟨g, rfl, a⟩ := a
      exact ⟨g, ih a, rfl⟩
    · exact ⟨h+1, ih a, h, rfl, rfl⟩

/-- The paths with `m` steps from the height `h` to the height `k` that never go below `0`. -/
abbrev Path (m h k : ℕ) := {x : List Bool // x.length = m ∧ Stays h k x}

instance (m h k : ℕ) : Finite (Path m h k) :=
  Finite.of_injective (β := List.Vector Bool m) (fun x => ⟨x.1, x.2.1⟩)
    fun _ _ e => Subtype.ext (Subtype.mk.inj e)

/-- The number of these paths. -/
noncomputable def number (m h k : ℕ) : ℕ := Nat.card (Path m h k)

lemma number_back (m h k : ℕ) : number m h k = number m k h :=
  Nat.card_congr ⟨fun x => ⟨back x.1, by simpa [back] using x.2.1, stays_back x.2.2⟩,
    fun x => ⟨back x.1, by simpa [back] using x.2.1, stays_back x.2.2⟩,
    fun x => Subtype.ext (back_back _), fun x => Subtype.ext (back_back _)⟩

lemma number_zero {m h k : ℕ} (e : k < h → h ≤ k + m → (h + k + m) % 2 = 0 → False)
    (e' : h ≤ k → k ≤ h + m → (h + k + m) % 2 = 0 → False) : number m h k = 0 := by
  refine Nat.card_eq_zero.mpr (.inl ⟨fun ⟨x, len, a⟩ => ?_⟩)
  have := stays_height a
  rw [len] at this
  rcases lt_or_ge k h with l | l
  · exact e l this.2.1 this.2.2
  · exact e' l this.1 this.2.2

lemma number_top (m : ℕ) : number m 0 m = 1 := by
  refine Nat.card_eq_one_iff_unique.mpr ⟨⟨fun x y => Subtype.ext ?_⟩,
    ⟨⟨List.replicate m true, by simp, ?_⟩⟩⟩
  · have key : ∀ z : Path m 0 m, z.1 = List.replicate m true := fun z =>
      (stays_up (h := 0) z.2.1).mp (by simpa using z.2.2)
    rw [key x, key y]
  · simpa using (stays_up (h := 0) (x := List.replicate m true) (by simp)).mpr rfl

/-- The Catalan number `binom(2n, n)/(n+1)`. -/
def cat (n : ℕ) : ℚ := (2*n).choose n / (n+1)

/-- From a positive height the first step of a path is a step up or a step down. -/
def firstStep (m h k : ℕ) : Path (m+1) (h+1) k ≃ Path m (h+2) k ⊕ Path m h k where
  toFun
    | ⟨true :: x, a⟩ => .inl ⟨x, by simpa using a.1, a.2⟩
    | ⟨false :: x, a⟩ => .inr ⟨x, by simpa using a.1, by
        obtain ⟨g, e, b⟩ := a.2
        obtain rfl : h = g := by omega
        exact b⟩
  invFun
    | .inl x => ⟨true :: x.1, by simp [x.2.1], x.2.2⟩
    | .inr x => ⟨false :: x.1, by simp [x.2.1], h, rfl, x.2.2⟩
  left_inv := by rintro ⟨_ | ⟨_ | _, x⟩, a⟩ <;> first | rfl | simp at a
  right_inv := by rintro (x | x) <;> rfl

/-- At the height `0` the first step goes up. -/
def firstStepZero (m k : ℕ) : Path (m+1) 0 k ≃ Path m 1 k where
  toFun
    | ⟨true :: x, a⟩ => ⟨x, by simpa using a.1, a.2⟩
    | ⟨false :: x, a⟩ => (by obtain ⟨g, e, b⟩ := a.2; omega : False).elim
  invFun x := ⟨true :: x.1, by simp [x.2.1], x.2.2⟩
  left_inv := by
    rintro ⟨_ | ⟨_ | _, x⟩, a⟩
    · simp at a
    · obtain ⟨g, e, b⟩ := a.2; omega
    · rfl
  right_inv _ := rfl

/-- These are the paths of the certificate of comb.count.catalan. -/
lemma number_safe (m h : ℕ) : number m h 0 = Nat.card (Counting.Catalan.Safe m h) := by
  induction m generalizing h with
  | zero =>
    unfold Counting.Catalan.Safe Counting.Catalan.Walk
    by_cases e : h = 0
    · subst e
      simp [number_top 0]
    · rw [ite_eq_right (by exact_mod_cast e), number_zero (by omega) (by omega)]
      simp
  | succ m ih =>
    unfold Counting.Catalan.Safe
    rw [ite_eq_right (by omega), Nat.card_sum]
    cases h with
    | zero =>
      have low : Nat.card (Counting.Catalan.Safe m (((0 : ℕ) : ℤ) - 1)) = 0 := by
        cases m <;> simp [Counting.Catalan.Safe, Counting.Catalan.Walk]
      rw [low, number, Nat.card_congr (firstStepZero m 0)]
      exact ih 1
    | succ h =>
      rw [number, Nat.card_congr (firstStep m h 0), Nat.card_sum]
      have := ih (h+2)
      have := ih h
      unfold number at *
      rw [show ((h+1 : ℕ) : ℤ) + 1 = (h+2 : ℕ) by push_cast; ring,
        show ((h+1 : ℕ) : ℤ) - 1 = h by push_cast; ring]
      omega

/-- comb.count.catalan, a cited fact: there are `C_n` paths with `2n` steps from `0` to `0` that
never go below `0`. -/
lemma number_catalan (n : ℕ) : (number (2*n) 0 0 : ℚ) = cat n := by
  have := Counting.Catalan.reflection n
  rw [← Nat.cast_zero, ← number_safe] at this
  rw [cat, eq_div_iff (by positivity)]
  exact_mod_cast this

end Arche.Lessons.LatticePaths.SharedB
