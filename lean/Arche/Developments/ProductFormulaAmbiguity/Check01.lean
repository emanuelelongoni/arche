import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.SpecificGroups.Alternating

set_option autoImplicit false

namespace Arche.Developments.ProductFormulaAmbiguity.Check01

/-!
Certificate for the check `dev.grp.cosets.product-formula.ambiguity.check-01`.

In S3, for H = {e, (1 2)}, K = {e, (1 3)} and for H = K = A3, count the pairs
(h, k) in H × K and the distinct products hk. Row 1: 4 pairs and 4 products;
row 2: 9 pairs and 3 products.
-/

abbrev S3 := Equiv.Perm (Fin 3)

/-- The subgroup {e, (1 2)}. -/
def H₁ : Finset S3 := {1, Equiv.swap 0 1}

/-- The subgroup {e, (1 3)}. -/
def K₁ : Finset S3 := {1, Equiv.swap 0 2}

/-- The subgroup A3 = {e, (1 2 3), (1 3 2)}. -/
def A₃ : Finset S3 := {1, finRotate 3, (finRotate 3)⁻¹}

/-- The set of products hk with h in S and k in T. -/
def products (S T : Finset S3) : Finset S3 :=
  (S ×ˢ T).image (fun p => p.1 * p.2)

/-- The sets are the named subgroups: A₃ is the alternating group, and H₁, K₁ are closed
under multiplication and inverses. -/
theorem the_sets_are_the_named_subgroups :
    (∀ σ : S3, σ ∈ A₃ ↔ σ ∈ alternatingGroup (Fin 3)) ∧
    (∀ a ∈ H₁, ∀ b ∈ H₁, a * b ∈ H₁ ∧ a⁻¹ ∈ H₁) ∧
    (∀ a ∈ K₁, ∀ b ∈ K₁, a * b ∈ K₁ ∧ a⁻¹ ∈ K₁) := by
  refine ⟨?_, ?_, ?_⟩
  · intro σ
    simp only [Equiv.Perm.mem_alternatingGroup]
    revert σ
    decide
  · decide
  · decide

/-- Row 1: 4 pairs and 4 distinct products. -/
theorem row1 : (H₁ ×ˢ K₁).card = 4 ∧ (products H₁ K₁).card = 4 := by
  decide

/-- Row 2: 9 pairs and only 3 distinct products. -/
theorem row2 : (A₃ ×ˢ A₃).card = 9 ∧ (products A₃ A₃).card = 3 := by
  decide

/-- The whole check. -/
theorem certificate :
    ((∀ σ : S3, σ ∈ A₃ ↔ σ ∈ alternatingGroup (Fin 3)) ∧
      (∀ a ∈ H₁, ∀ b ∈ H₁, a * b ∈ H₁ ∧ a⁻¹ ∈ H₁) ∧
      (∀ a ∈ K₁, ∀ b ∈ K₁, a * b ∈ K₁ ∧ a⁻¹ ∈ K₁)) ∧
    ((H₁ ×ˢ K₁).card = 4 ∧ (products H₁ K₁).card = 4) ∧
    ((A₃ ×ˢ A₃).card = 9 ∧ (products A₃ A₃).card = 3) :=
  ⟨the_sets_are_the_named_subgroups, row1, row2⟩

end Arche.Developments.ProductFormulaAmbiguity.Check01
