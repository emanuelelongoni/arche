import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.SpecificGroups.Alternating

set_option autoImplicit false

namespace Arche.Developments.ProductFormulaSize.Check01

/-!
Certificate for the check `dev.grp.cosets.product-formula.size.check-01`.

In S3 let H = {e, (1 2)} and K = {e, (2 3)}. The set HK of products hk consists of
exactly e, (1 2), (2 3), (1 2 3): it contains these four and does not contain (1 3)
or (1 3 2). The six options are pairwise distinct and exhaust S3, and
(1 2)(2 3) = (1 2 3) while (2 3)(1 2) = (1 3 2).
-/

abbrev S3 := Equiv.Perm (Fin 3)

/-- The subgroup {e, (1 2)}. -/
def H : Finset S3 := {1, Equiv.swap 0 1}

/-- The subgroup {e, (2 3)}. -/
def K : Finset S3 := {1, Equiv.swap 1 2}

/-- The set of products hk with h in S and k in T. -/
def products (S T : Finset S3) : Finset S3 :=
  (S ×ˢ T).image (fun p => p.1 * p.2)

theorem closed_H : ∀ a ∈ H, ∀ b ∈ H, a * b ∈ H ∧ a⁻¹ ∈ H := by decide

theorem closed_K : ∀ a ∈ K, ∀ b ∈ K, a * b ∈ K ∧ a⁻¹ ∈ K := by decide

theorem mem_products :
    (1 : S3) ∈ products H K ∧ Equiv.swap 0 1 ∈ products H K ∧
      Equiv.swap 1 2 ∈ products H K ∧ finRotate 3 ∈ products H K := by decide

theorem not_mem_products :
    Equiv.swap 0 2 ∉ products H K ∧ (finRotate 3)⁻¹ ∉ products H K := by decide

theorem six_options :
    [(1 : S3), Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2, finRotate 3,
      (finRotate 3)⁻¹].Nodup ∧
    ∀ σ : S3, σ = 1 ∨ σ = Equiv.swap 0 1 ∨ σ = Equiv.swap 0 2 ∨ σ = Equiv.swap 1 2 ∨
      σ = finRotate 3 ∨ σ = (finRotate 3)⁻¹ := by
  refine ⟨by decide, ?_⟩
  decide

theorem products_eq :
    (Equiv.swap 0 1 : S3) * Equiv.swap 1 2 = finRotate 3 ∧
    (Equiv.swap 1 2 : S3) * Equiv.swap 0 1 = (finRotate 3)⁻¹ := by decide

/-- The whole check. -/
theorem certificate :
    ((∀ a ∈ H, ∀ b ∈ H, a * b ∈ H ∧ a⁻¹ ∈ H) ∧
      (∀ a ∈ K, ∀ b ∈ K, a * b ∈ K ∧ a⁻¹ ∈ K)) ∧
    ((1 : S3) ∈ products H K ∧ Equiv.swap 0 1 ∈ products H K ∧
      Equiv.swap 1 2 ∈ products H K ∧ finRotate 3 ∈ products H K) ∧
    (Equiv.swap 0 2 ∉ products H K ∧ (finRotate 3)⁻¹ ∉ products H K) ∧
    ([(1 : S3), Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2, finRotate 3,
        (finRotate 3)⁻¹].Nodup ∧
      ∀ σ : S3, σ = 1 ∨ σ = Equiv.swap 0 1 ∨ σ = Equiv.swap 0 2 ∨ σ = Equiv.swap 1 2 ∨
        σ = finRotate 3 ∨ σ = (finRotate 3)⁻¹) ∧
    ((Equiv.swap 0 1 : S3) * Equiv.swap 1 2 = finRotate 3 ∧
      (Equiv.swap 1 2 : S3) * Equiv.swap 0 1 = (finRotate 3)⁻¹) :=
  ⟨⟨closed_H, closed_K⟩, mem_products, not_mem_products, six_options, products_eq⟩

end Arche.Developments.ProductFormulaSize.Check01
