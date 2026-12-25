import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Arche.Developments.FromWhatYouKnow.Claim4

/-!
Certificate for the claim `m4` of `dev.lin.rank.factor.from-what-you-know`, stated in
the section "Undoing".

The finitely supported real sequences are `ℕ →₀ ℝ`: the functions on 0, 1, 2, ... that are different
from 0 at finitely many places only.
-/

/-- The map `x ↦ (x, 2x)`. -/
def double : ℝ →ₗ[ℝ] ℝ × ℝ where
  toFun x := (x, 2 * x)
  map_add' x y := by ext <;> simp; ring
  map_smul' r x := by ext <;> simp; ring

/-- Every entry moves one place to the right. -/
noncomputable def right : (ℕ →₀ ℝ) →ₗ[ℝ] (ℕ →₀ ℝ) := Finsupp.lmapDomain ℝ ℝ Nat.succ

/-- Every entry moves one place to the left, and the first one is dropped. -/
noncomputable def left : (ℕ →₀ ℝ) →ₗ[ℝ] (ℕ →₀ ℝ) :=
  Finsupp.lcomapDomain Nat.succ Nat.succ_injective

/-- After the move to the right the first entry is 0. -/
theorem right_zero (a : ℕ →₀ ℝ) : right a 0 = 0 :=
  Finsupp.mapDomain_of_notMem_range a 0 (by simp)

/-- After the move to the right the entry `n + 1` is the old entry `n`. -/
theorem right_succ (a : ℕ →₀ ℝ) (n : ℕ) : right a (n + 1) = a n :=
  Finsupp.mapDomain_apply_of_injective Nat.succ_injective a n

/-- After the move to the left the entry `n` is the old entry `n + 1`. -/
theorem left_apply (a : ℕ →₀ ℝ) (n : ℕ) : left a n = a (n + 1) := rfl

/-- The claim `m4`. -/
theorem certificate :
    -- the map of the first part
    (∀ x : ℝ, double x = (x, 2 * x)) ∧
    -- a linear `R` undoes it exactly if `R (a, b) = α a + β b` with `α + 2 β = 1`
    (∀ R : ℝ × ℝ →ₗ[ℝ] ℝ, (∀ x, R (double x) = x) ↔
      ∃ α β : ℝ, α + 2 * β = 1 ∧ ∀ a b, R (a, b) = α * a + β * b) ∧
    -- and each such pair `α`, `β` does give a linear map that undoes it
    (∀ α β : ℝ, α + 2 * β = 1 → ∃ R : ℝ × ℝ →ₗ[ℝ] ℝ,
      (∀ a b, R (a, b) = α * a + β * b) ∧ ∀ x, R (double x) = x) ∧
    -- what the two moves do with the entries
    (∀ a, right a 0 = 0 ∧ ∀ n, right a (n + 1) = a n) ∧
    (∀ a n, left a n = a (n + 1)) ∧
    -- first right and then left changes nothing; first left and then right does
    left ∘ₗ right = LinearMap.id ∧
    right ∘ₗ left ≠ LinearMap.id := by
  refine ⟨fun _ => rfl, fun R => ⟨fun h => ?_, ?_⟩, fun α β h => ?_,
    fun a => ⟨right_zero a, right_succ a⟩, left_apply, ?_, fun h => ?_⟩
  · have key : ∀ a b, R (a, b) = R (1, 0) * a + R (0, 1) * b := by
      intro a b
      have h1 : ((a, b) : ℝ × ℝ) = a • ((1, 0) : ℝ × ℝ) + b • ((0, 1) : ℝ × ℝ) := by
        ext <;> simp
      rw [h1, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      ring
    refine ⟨R (1, 0), R (0, 1), ?_, key⟩
    have h1 : R (1, 2 * 1) = 1 := h 1
    rw [key] at h1
    linarith
  · rintro ⟨α, β, h, hR⟩ x
    change R (x, 2 * x) = x
    rw [hR]
    linear_combination x * h
  · refine ⟨α • LinearMap.fst ℝ ℝ ℝ + β • LinearMap.snd ℝ ℝ ℝ, fun a b => by simp, fun x => ?_⟩
    change α * x + β * (2 * x) = x
    linear_combination x * h
  · refine LinearMap.ext fun a => Finsupp.ext fun n => ?_
    exact right_succ a n
  · have h1 := DFunLike.congr_fun (LinearMap.congr_fun h (Finsupp.single 0 1)) 0
    have h2 : right (left (Finsupp.single 0 1)) 0 = (Finsupp.single 0 1 : ℕ →₀ ℝ) 0 := h1
    rw [right_zero] at h2
    simp at h2

end Arche.Developments.FromWhatYouKnow.Claim4
