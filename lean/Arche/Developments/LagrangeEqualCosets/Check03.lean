import Mathlib.Data.Int.Order.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace Arche.Developments.LagrangeEqualCosets.Check03

/-!
Certificate for the check `dev.grp.cosets.lagrange.equal-cosets.check-03`.

In the integers under addition, `M = {n | 0 ≤ n}` contains 0 and is closed under
addition but not under negation. The relation `a ∼ b` iff `-a + b ∈ M` is reflexive and
transitive but not symmetric (`0 ∼ 1` and not `1 ∼ 0`), hence not an equivalence
relation; it is the order relation `a ≤ b`.
-/

/-- The submonoid candidate: the non-negative integers. -/
def M : Set ℤ := {n | 0 ≤ n}

/-- The relation `a ∼ b` iff `-a + b ∈ M`. -/
def R (a b : ℤ) : Prop := -a + b ∈ M

/-- Characterisation of membership in `M`. -/
theorem mem_M_iff : ∀ n : ℤ, n ∈ M ↔ 0 ≤ n := fun _ => Iff.rfl

/-- Characterisation of `R`. -/
theorem R_iff : ∀ a b : ℤ, R a b ↔ -a + b ∈ M := fun _ _ => Iff.rfl

/-- `M` contains 0. -/
theorem zero_mem : (0 : ℤ) ∈ M := by simp [M]

/-- `M` is closed under addition. -/
theorem add_mem : ∀ a b : ℤ, a ∈ M → b ∈ M → a + b ∈ M := by
  intro a b ha hb; simp only [M, Set.mem_ofPred_eq] at *; omega

/-- `M` is not closed under negation. -/
theorem not_neg_closed : ¬ ∀ a : ℤ, a ∈ M → -a ∈ M := by
  intro h
  have := h 1 (by simp [M])
  simp [M] at this

/-- `R` is reflexive: `∀ a, R a a`. -/
theorem refl_R : ∀ a : ℤ, R a a := by
  intro a; simp [R, M]

/-- `R` is transitive. -/
theorem trans_R : ∀ a b c : ℤ, R a b → R b c → R a c := by
  intro a b c hab hbc; simp only [R, M, Set.mem_ofPred_eq] at *; omega

/-- `R 0 1` holds and `R 1 0` fails. -/
theorem instance_R : R 0 1 ∧ ¬ R 1 0 := by
  simp [R, M]

/-- `R` is not symmetric: `¬ ∀ a b, R a b → R b a`. -/
theorem not_symm_R : ¬ ∀ a b : ℤ, R a b → R b a := by
  intro h
  exact instance_R.2 (h 0 1 instance_R.1)

/-- `R` is not an equivalence relation. -/
theorem not_equiv_R : ¬ Equivalence R := fun h => not_symm_R (fun _ _ hab => h.symm hab)

/-- `R a b` is `a ≤ b`. -/
theorem R_iff_le : ∀ a b : ℤ, R a b ↔ a ≤ b := by
  intro a b; simp only [R, M, Set.mem_ofPred_eq]; omega

/-- All claims of the check together. -/
theorem certificate :
    (∀ n : ℤ, n ∈ M ↔ 0 ≤ n) ∧
    (∀ a b : ℤ, R a b ↔ -a + b ∈ M) ∧
    (0 : ℤ) ∈ M ∧
    (∀ a b : ℤ, a ∈ M → b ∈ M → a + b ∈ M) ∧
    (¬ ∀ a : ℤ, a ∈ M → -a ∈ M) ∧
    (∀ a : ℤ, R a a) ∧
    (∀ a b c : ℤ, R a b → R b c → R a c) ∧
    (¬ ∀ a b : ℤ, R a b → R b a) ∧
    (R 0 1 ∧ ¬ R 1 0) ∧
    ¬ Equivalence R ∧
    (∀ a b : ℤ, R a b ↔ a ≤ b) :=
  ⟨mem_M_iff, R_iff, zero_mem, add_mem, not_neg_closed, refl_R, trans_R, not_symm_R,
    instance_R, not_equiv_R, R_iff_le⟩

end Arche.Developments.LagrangeEqualCosets.Check03
