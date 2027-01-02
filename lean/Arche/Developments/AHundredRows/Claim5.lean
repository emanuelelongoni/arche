import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import TauCeti.Algebra.Ring.Units

set_option autoImplicit false

namespace Arche.Developments.AHundredRows.Claim5

/-!
Certificate for the claim `m5` of `dev.ring.cancel.rectangular.a-hundred-rows`, stated in the
section "Where did we need the one?".

The algebra need not be commutative. The scalar `c` in `c - ab` stands for `c` times the `1` of the
algebra.
-/

open Matrix

/-- The scalar `c` is an eigenvalue of the square matrix `A`: `A x = c x` for some `x ≠ 0`. -/
def Eigenvalue {K : Type*} [Field K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (c : K) : Prop :=
  ∃ x : Fin n → K, x ≠ 0 ∧ A *ᵥ x = c • x

/-- `c` is an eigenvalue of `A` exactly if `c - A` is not invertible. -/
theorem eigenvalue_iff {K : Type*} [Field K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (c : K) :
    Eigenvalue A c ↔ ¬ IsUnit (c • (1 : Matrix (Fin n) (Fin n) K) - A) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not, ← exists_mulVec_eq_zero_iff]
  refine exists_congr fun x => and_congr_right fun _ => ?_
  rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero, eq_comm]

/-- `c - ab = c (1 - (c⁻¹ a) b)`. -/
theorem take_out {K A : Type*} [Field K] [Ring A] [Algebra K A] (a b : A) {c : K} (hc : c ≠ 0) :
    c • (1 : A) - a * b = c • (1 - (c⁻¹ • a) * b) := by
  rw [smul_sub, smul_mul_assoc, smul_inv_smul₀ hc]

/-- The first half of the claim. -/
theorem units {K A : Type*} [Field K] [Ring A] [Algebra K A] (a b : A) {c : K} (hc : c ≠ 0) :
    IsUnit (c • (1 : A) - a * b) ↔ IsUnit (c • (1 : A) - b * a) := by
  have h : c • (1 : A) - b * a = c • (1 - b * (c⁻¹ • a)) := by
    rw [smul_sub, mul_smul_comm, smul_inv_smul₀ hc]
  rw [take_out a b hc, h, ← Units.val_mk0 hc, ← Units.smul_def, ← Units.smul_def, isUnit_smul_iff,
    isUnit_smul_iff]
  exact TauCeti.isUnit_one_sub_mul_comm

/-- The claim `m5`. -/
theorem certificate (K : Type*) [Field K] :
    (∀ (A : Type*) [Ring A] [Algebra K A] (a b : A) (c : K), c ≠ 0 →
      c • (1 : A) - a * b = c • (1 - (c⁻¹ • a) * b) ∧
      (IsUnit (c • (1 : A) - a * b) ↔ IsUnit (c • (1 : A) - b * a))) ∧
    -- for square matrices: eigenvalues, and the same for `ab` and `ba`
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) K) (c : K),
      Eigenvalue A c ↔ ¬ IsUnit (c • (1 : Matrix (Fin n) (Fin n) K) - A)) ∧
    (∀ (n : ℕ) (a b : Matrix (Fin n) (Fin n) K) (c : K), c ≠ 0 →
      (Eigenvalue (a * b) c ↔ Eigenvalue (b * a) c)) :=
  ⟨fun _ _ _ a b _ hc => ⟨take_out a b hc, units a b hc⟩, fun _ => eigenvalue_iff,
    fun _ a b c hc => by rw [eigenvalue_iff, eigenvalue_iff, units a b hc]⟩

end Arche.Developments.AHundredRows.Claim5
