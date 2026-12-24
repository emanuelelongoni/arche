import Arche.Lessons.Modal.Bisimulation

/-! Two models in which the same formulas are true at `r`, although the states are not
bisimilar. -/

namespace Arche.Lessons.Modal.FalseEquivalence
open Basic Fm Bisimulation

/-- The states `r, 0, 1, 2, …` -/
inductive W where
  | r : W
  | num : ℕ → W

/-- The states `r, 0, 1, 2, …` and `∞` -/
inductive W' where
  | r : W'
  | num : ℕ → W'
  | inf : W'

/-- `r` sees all numbers, `n + 1` sees only `n`, and `0` sees nothing. -/
def R : W → W → Prop
  | .r, .num _ => True
  | .num n, .num m => n = m + 1
  | _, .r => False

/-- The same relation, and `r` and `∞` see `∞`. -/
def R' : W' → W' → Prop
  | .r, .num _ => True
  | .num n, .num m => n = m + 1
  | .r, .inf => True
  | .inf, .inf => True
  | _, _ => False

variable {α : Type*}

/-- All variables are false. -/
def V : α → Set W := fun _ => ∅
/-- All variables are false. -/
def V' : α → Set W' := fun _ => ∅

/-- The largest number of nested boxes. -/
def depth : Fm α → ℕ
  | var _ => 0
  | bot => 0
  | imp A B => max (depth A) (depth B)
  | box A => depth A + 1

lemma box_zero (A : Fm α) : Truth R' V' (.num 0) (box A) := by
  rintro (_ | m | _) h
  · exact h.elim
  · exact absurd h (Nat.succ_ne_zero m).symm
  · exact h.elim

/-- `n + 1` sees exactly `n`. -/
lemma box_succ (A : Fm α) (n : ℕ) :
    Truth R' V' (.num (n + 1)) (box A) ↔ Truth R' V' (.num n) A := by
  constructor
  · exact fun h => h (.num n) rfl
  · rintro h (_ | m | _) k
    · exact k.elim
    · obtain rfl : n = m := Nat.succ_injective k
      exact h
    · exact k.elim

/-- `∞` sees exactly `∞`. -/
lemma box_inf (A : Fm α) : Truth R' V' .inf (box A) ↔ Truth R' V' .inf A := by
  constructor
  · exact fun h => h .inf trivial
  · rintro h (_ | m | _) k
    · exact k.elim
    · exact k.elim
    · exact h

/-- At a number the same formulas are true in both models. -/
lemma same_num (A : Fm α) (n : ℕ) : Truth R V (.num n) A ↔ Truth R' V' (.num n) A := by
  induction A generalizing n with
  | var | bot => rfl
  | imp A B i j => simp only [truth_imp, i, j]
  | box A i =>
    constructor
    · rintro h (_ | m | _) k
      · exact k.elim
      · exact (i m).mp (h (.num m) k)
      · exact k.elim
    · rintro h (_ | m) k
      · exact k.elim
      · exact (i m).mpr (h (.num m) k)

/-- For `n ≥ d(A)` the truth value of `A` at `n` is that at `∞`. -/
lemma stable (A : Fm α) (n : ℕ) (h : depth A ≤ n) :
    Truth R' V' (.num n) A ↔ Truth R' V' .inf A := by
  induction A generalizing n with
  | var | bot => rfl
  | imp A B i j =>
    simp only [truth_imp, i n (le_of_max_le_left h), j n (le_of_max_le_right h)]
  | box A i =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp only [depth] at h; omega⟩
    rw [box_succ, box_inf]
    exact i m (by simpa [depth] using h)

/-- The same formulas are true at `r` in both models. -/
lemma same_r (A : Fm α) : Truth R V .r A ↔ Truth R' V' .r A := by
  induction A with
  | var | bot => rfl
  | imp A B i j => simp only [truth_imp, i, j]
  | box A =>
    constructor
    · rintro h (_ | m | _) k
      · exact k.elim
      · exact (same_num A m).mp (h (.num m) trivial)
      · exact (stable A (depth A) le_rfl).mp ((same_num A _).mp (h (.num _) trivial))
    · rintro h (_ | m) k
      · exact k.elim
      · exact (same_num A m).mpr (h (.num m) trivial)

/-- The two states `r` are not bisimilar. -/
lemma not_bisimilar : ¬ Bisimilar R (V (α := α)) R' V' .r .r := by
  classical
  rintro ⟨Z, h, z⟩
  have ex : ∃ n, Z (.num n) .inf := by
    obtain ⟨_ | n, k, y⟩ := h.back z .inf trivial
    · exact k.elim
    · exact ⟨n, y⟩
  -- the smallest such number
  obtain ⟨_ | m, k, y⟩ := h.back (Nat.find_spec ex) .inf trivial
  · exact k.elim
  · have k : Nat.find ex = m + 1 := k
    exact Nat.find_min ex (by omega) y

/-- `logic.modal.false-equivalence.witness`: the claim is false, over every type of variables,
also for models on frames in the lowest universe. -/
theorem false_equivalence (α : Type*) :
    ¬ ∀ (W W' : Type) (R : W → W → Prop) (V : α → Set W) (R' : W' → W' → Prop) (V' : α → Set W')
      (w : W) (w' : W'), (∀ A : Fm α, Truth R V w A ↔ Truth R' V' w' A) →
        Bisimilar R V R' V' w w' :=
  fun h => not_bisimilar (h W W' R V R' V' .r .r same_r)

end Arche.Lessons.Modal.FalseEquivalence
