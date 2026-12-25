import Mathlib.Algebra.Field.Rat
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Arche.Developments.AlwaysABasis.Claim2

open Submodule

/-!
Certificate for the claim `m2` of `dev.lin.bases.existence.always-a-basis`, stated in the section
"Keep what is new". The places in the list are counted from 0, so that the first, the third and the
fifth vector are those at the places 0, 2 and 4.
-/

/-- The five vectors of the example, in their order. -/
def list : Fin 5 → Fin 3 → ℚ :=
  ![![1, 0, 1], ![2, 0, 2], ![0, 1, 1], ![1, 1, 2], ![0, 0, 1]]

/-- A vector is new if it is not a combination of the vectors before it in the list. -/
def IsNew (i : Fin 5) : Prop := list i ∉ span ℚ (list '' {j | j < i})

/-- If a linear map to the numbers is 0 on all vectors before the place `i`, and not on the vector
at the place `i`, then this vector is new. -/
theorem isNew_of_map {i : Fin 5} (f : (Fin 3 → ℚ) →ₗ[ℚ] ℚ) (h : ∀ j < i, f (list j) = 0)
    (hi : f (list i) ≠ 0) : IsNew i := by
  intro hmem
  have hle : span ℚ (list '' {j | j < i}) ≤ LinearMap.ker f := by
    rw [span_le]
    rintro _ ⟨j, hj, rfl⟩
    exact h j hj
  exact hi (hle hmem)

/-- The claim `m2`: the first, the third and the fifth vector are new, and no others. -/
theorem certificate : ∀ i : Fin 5, IsNew i ↔ i = 0 ∨ i = 2 ∨ i = 4 := by
  have h0 : IsNew 0 := isNew_of_map (LinearMap.proj 0) (by simp) (by simp [list])
  have h1 : ¬ IsNew 1 := by
    refine not_not.2 ?_
    have : list 1 = (2 : ℚ) • list 0 := by ext k; fin_cases k <;> simp [list]
    rw [this]
    exact smul_mem _ _ (subset_span ⟨0, by simp, rfl⟩)
  have h2 : IsNew 2 := by
    refine isNew_of_map (LinearMap.proj 1) (fun j hj => ?_) (by simp [list])
    fin_cases j <;> simp_all [list]
  have h3 : ¬ IsNew 3 := by
    refine not_not.2 ?_
    have : list 3 = list 0 + list 2 := by ext k; fin_cases k <;> norm_num [list]
    rw [this]
    exact add_mem (subset_span ⟨0, by decide, rfl⟩) (subset_span ⟨2, by decide, rfl⟩)
  have h4 : IsNew 4 := by
    -- the map that sends `(x, y, z)` to `z - x - y`
    let e (k : Fin 3) : (Fin 3 → ℚ) →ₗ[ℚ] ℚ := LinearMap.proj k
    let f : (Fin 3 → ℚ) →ₗ[ℚ] ℚ := e 2 - e 0 - e 1
    have hf : ∀ x, f x = x 2 - x 0 - x 1 := fun _ => rfl
    refine isNew_of_map f (fun j hj => ?_) (by rw [hf]; norm_num [list])
    rw [hf]
    fin_cases j <;> first | exact absurd hj (by decide) | norm_num [list]
  intro i
  fin_cases i
  · exact iff_of_true h0 (by decide)
  · exact iff_of_false h1 (by decide)
  · exact iff_of_true h2 (by decide)
  · exact iff_of_false h3 (by decide)
  · exact iff_of_true h4 (by decide)

end Arche.Developments.AlwaysABasis.Claim2
