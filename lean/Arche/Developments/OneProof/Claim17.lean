import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.Matrix
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.OneProof.Claim17

/-!
Certificate for the claim `m17` of `dev.ana.contract.banach.one-proof-many-spaces`, stated in the
section "Without an edge", in the brackets after the theorem on `1 - C`.

`C.toEuclideanLin p` is the point `Cp` of `𝕜ⁿ` with the usual length, where `𝕜` is `ℝ` or `ℂ`.
-/

open Matrix

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

/-- The numbers `q` with `|Cp| ≤ q |p|` for all `p`. -/
def Factors (C : Matrix (Fin n) (Fin n) 𝕜) : Set ℝ :=
  {q | ∀ p : EuclideanSpace 𝕜 (Fin n), ‖C.toEuclideanLin p‖ ≤ q * ‖p‖}

/-- The map `p ↦ Cp`, as a bounded linear map. -/
noncomputable def act (C : Matrix (Fin n) (Fin n) 𝕜) :
    EuclideanSpace 𝕜 (Fin n) →L[𝕜] EuclideanSpace 𝕜 (Fin n) :=
  LinearMap.toContinuousLinearMap C.toEuclideanLin

theorem act_add (A B : Matrix (Fin n) (Fin n) 𝕜) : act (A + B) = act A + act B := by
  rw [act, map_add, map_add]
  rfl

theorem act_smul (c : 𝕜) (C : Matrix (Fin n) (Fin n) 𝕜) : act (c • C) = c • act C := by
  rw [act, map_smul, map_smul]
  rfl

theorem act_mul (A B : Matrix (Fin n) (Fin n) 𝕜) : act (A * B) = (act A).comp (act B) := by
  ext1 p
  change (A * B).toEuclideanLin p = A.toEuclideanLin (B.toEuclideanLin p)
  rw [toLpLin_mul_same]
  rfl

theorem act_eq_zero (C : Matrix (Fin n) (Fin n) 𝕜) : act C = 0 ↔ C = 0 := by
  rw [act, LinearEquiv.map_eq_zero_iff, LinearEquiv.map_eq_zero_iff]

/-- Among these numbers there is a smallest one. In a space with a vector that is not `0` none of
them is negative. -/
theorem least [NeZero n] (C : Matrix (Fin n) (Fin n) 𝕜) : IsLeast (Factors C) ‖act C‖ := by
  refine ⟨fun p => (act C).le_opNorm p, fun q hq => ?_⟩
  obtain ⟨p, hp⟩ := exists_ne (0 : EuclideanSpace 𝕜 (Fin n))
  have q0 : 0 ≤ q :=
    nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hq p)) (norm_pos_iff.2 hp)
  exact (act C).opNorm_le_bound q0 hq

/-- The claim `m17`, for all square matrices with at least one row. -/
theorem certificate (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) (hn : 1 ≤ n) :
    ∃ size : Matrix (Fin n) (Fin n) 𝕜 → ℝ,
      -- `size C` is the smallest `q` with `|Cp| ≤ q |p|` for all `p`
      (∀ C, IsLeast {q : ℝ | ∀ p : EuclideanSpace 𝕜 (Fin n), ‖C.toEuclideanLin p‖ ≤ q * ‖p‖}
        (size C)) ∧
      -- it is a norm
      ((∀ C, 0 ≤ size C) ∧ (∀ C, size C = 0 ↔ C = 0) ∧
        (∀ (c : 𝕜) (C : Matrix (Fin n) (Fin n) 𝕜), size (c • C) = ‖c‖ * size C) ∧
        ∀ A B, size (A + B) ≤ size A + size B) ∧
      -- and the size of a product is at most the product of the sizes
      ∀ A B, size (A * B) ≤ size A * size B := by
  have : NeZero n := ⟨by omega⟩
  refine ⟨fun C => ‖act C‖, least, ⟨fun C => norm_nonneg _, fun C => ?_, fun c C => ?_,
    fun A B => ?_⟩, fun A B => ?_⟩
  · exact norm_eq_zero.trans (act_eq_zero C)
  · exact (congrArg _ (act_smul c C)).trans (norm_smul c (act C))
  · exact (congrArg _ (act_add A B)).trans_le (norm_add_le (act A) (act B))
  · exact (congrArg _ (act_mul A B)).trans_le ((act A).opNorm_comp_le (act B))

end Arche.Developments.OneProof.Claim17
