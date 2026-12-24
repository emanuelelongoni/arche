import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Data.Fintype.Perm

set_option autoImplicit false

namespace Arche.Developments.ProductFormulaAmbiguity.Check03

open Equiv.Perm

/-!
Certificate for the check `dev.grp.cosets.product-formula.ambiguity.check-03`.

In S3 with H = K = A3 and the element (1 2 3) = e · (1 2 3), each x in A3 gives
the expression (x, x⁻¹ · (1 2 3)); the matching is e ↦ (e, (1 2 3)),
(1 2 3) ↦ ((1 2 3), e), (1 3 2) ↦ ((1 3 2), (1 3 2)), and these three pairs are
distinct and are exactly all pairs in A3 × A3 with product (1 2 3).
-/

/-- The symmetric group on three letters. -/
abbrev S3 := Equiv.Perm (Fin 3)

/-- The 3-cycle (1 2 3). -/
def c : S3 := finRotate 3

/-- The alternating group A3 as a finset: {e, (1 2 3), (1 3 2)}. -/
def A₃ : Finset S3 := {1, c, c⁻¹}

/-- The map x ↦ (h x, x⁻¹ k) with h = e, k = (1 2 3). -/
def phi (x : S3) : S3 × S3 := ((1 : S3) * x, x⁻¹ * c)

/-- A3 as a finset is exactly the alternating group. -/
theorem a3_is_alternating : ∀ σ : S3, σ ∈ A₃ ↔ σ ∈ alternatingGroup (Fin 3) := by
  simp only [mem_alternatingGroup]
  unfold A₃ c; decide

/-- The matching asked for by the check. -/
theorem matching : phi 1 = (1, c) ∧ phi c = (c, 1) ∧ phi c⁻¹ = (c⁻¹, c⁻¹) := by
  unfold phi c; decide

/-- The three expressions are distinct. -/
theorem pairs_distinct :
    ({(1, c), (c, 1), (c⁻¹, c⁻¹)} : Finset (S3 × S3)).card = 3 := by
  unfold c; decide

/-- The pairs in A3 × A3 with product (1 2 3) are exactly these three. -/
theorem fibre_is_exactly_these :
    (A₃ ×ˢ A₃).filter (fun p => p.1 * p.2 = c) = {(1, c), (c, 1), (c⁻¹, c⁻¹)} := by
  unfold A₃ c; decide

/-- All parts of the check together. -/
theorem certificate :
    (∀ σ : S3, σ ∈ A₃ ↔ σ ∈ alternatingGroup (Fin 3)) ∧
    (phi 1 = (1, c) ∧ phi c = (c, 1) ∧ phi c⁻¹ = (c⁻¹, c⁻¹)) ∧
    ({(1, c), (c, 1), (c⁻¹, c⁻¹)} : Finset (S3 × S3)).card = 3 ∧
    (A₃ ×ˢ A₃).filter (fun p => p.1 * p.2 = c) = {(1, c), (c, 1), (c⁻¹, c⁻¹)} :=
  ⟨a3_is_alternating, matching, pairs_distinct, fibre_is_exactly_these⟩

end Arche.Developments.ProductFormulaAmbiguity.Check03
