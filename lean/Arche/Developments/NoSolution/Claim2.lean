import Mathlib.LinearAlgebra.Matrix.Rank

set_option autoImplicit false

open Matrix Module

namespace Arche.Developments.NoSolution.Claim2

/-!
Certificate for the claim `m2` of `dev.lin.systems.obstruction.no-solution`, stated in the section
"Comparing two ranks".

`A *ᵥ v` is `Av`, and `A.rank` is the dimension of the image of `A`.
-/

variable {K : Type*} [Field K] {m n : ℕ}

/-- Every right side has a solution exactly if the rank is the number of rows. -/
theorem all_iff (A : Matrix (Fin m) (Fin n) K) : (∀ b, ∃ v, A *ᵥ v = b) ↔ A.rank = m := by
  have h := mulVec_surjective_iff_rank_eq_card (M := A)
  rwa [Fintype.card_fin] at h

/-- A solution is the only one exactly if the rank is the number of columns. -/
theorem only_iff (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K) (v : Fin n → K) (hv : A *ᵥ v = b) :
    (∀ w, A *ᵥ w = b → w = v) ↔ A.rank = n := by
  have dim : A.rank + finrank K (LinearMap.ker A.mulVecLin) = n := by
    simpa [← finrank_range_mulVecLin] using A.mulVecLin.finrank_range_add_finrank_ker
  have bot : A.rank = n ↔ LinearMap.ker A.mulVecLin = ⊥ := by
    rw [← Submodule.finrank_eq_zero]
    omega
  rw [bot, LinearMap.ker_eq_bot']
  constructor
  · intro h u hu
    have hu' : A *ᵥ u = 0 := hu
    simpa using h (v + u) (by rw [mulVec_add, hv, hu', add_zero])
  · intro h w hw
    refine sub_eq_zero.1 (h (w - v) ?_)
    change A *ᵥ (w - v) = 0
    rw [mulVec_sub, hw, hv, sub_self]

/-- The claim `m2`, for every matrix with `m` rows and `n` columns over a field; `r` is `A.rank`. -/
theorem certificate (A : Matrix (Fin m) (Fin n) K) :
    -- if `r = m`, every right side has a solution
    (A.rank = m → ∀ b, ∃ v, A *ᵥ v = b) ∧
    -- if `r < m`, some right sides have a solution and others have none
    (A.rank < m → (∃ b, ∃ v, A *ᵥ v = b) ∧ ∃ b, ¬ ∃ v, A *ᵥ v = b) ∧
    -- a solution is the only one exactly if `r = n`
    (∀ b v, A *ᵥ v = b → ((∀ w, A *ᵥ w = b → w = v) ↔ A.rank = n)) ∧
    -- every right side has a solution exactly if `r = m`, and then `m ≤ n`
    ((∀ b, ∃ v, A *ᵥ v = b) ↔ A.rank = m) ∧
    ((∀ b, ∃ v, A *ᵥ v = b) → m ≤ n) := by
  refine ⟨(all_iff A).2, fun h => ⟨⟨0, 0, mulVec_zero A⟩, ?_⟩, only_iff A, all_iff A, fun h => ?_⟩
  · by_contra! all
    exact h.ne ((all_iff A).1 all)
  · rw [← (all_iff A).1 h]
    exact A.rank_le_width

end Arche.Developments.NoSolution.Claim2
