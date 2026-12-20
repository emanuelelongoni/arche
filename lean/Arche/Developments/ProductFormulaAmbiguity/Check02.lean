import Mathlib.Algebra.Group.Subgroup.Lattice

set_option autoImplicit false

namespace Arche.Developments.ProductFormulaAmbiguity.Check02

/-!
Certificate for the check `dev.grp.cosets.product-formula.ambiguity.check-02`.

Given `h, h' ∈ H`, `k, k' ∈ K` with `h * k = h' * k'`, each accepted answer
`h⁻¹ * h'`, `h'⁻¹ * h`, `k * k'⁻¹`, `k' * k⁻¹` is an element of both `H` and `K`,
and `k * k'⁻¹` and `h⁻¹ * h'` are the same element.
-/

section
variable {G : Type} [Group G] {H K : Subgroup G} {h h' k k' : G}

/-- The key identity: `h * k = h' * k'` gives `k * k'⁻¹ = h⁻¹ * h'`. -/
theorem k_eq (e : h * k = h' * k') : k * k'⁻¹ = h⁻¹ * h' := by
  rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, e]
  simp

/-- `h⁻¹ * h'` lies in `H ⊓ K`. -/
theorem a1 (hh : h ∈ H) (hh' : h' ∈ H) (kk : k ∈ K) (kk' : k' ∈ K)
    (e : h * k = h' * k') : h⁻¹ * h' ∈ H ⊓ K := by
  refine ⟨H.mul_mem (H.inv_mem hh) hh', ?_⟩
  rw [← k_eq e]; exact K.mul_mem kk (K.inv_mem kk')

/-- `h'⁻¹ * h` lies in `H ⊓ K`. -/
theorem a2 (hh : h ∈ H) (hh' : h' ∈ H) (kk : k ∈ K) (kk' : k' ∈ K)
    (e : h * k = h' * k') : h'⁻¹ * h ∈ H ⊓ K := by
  have := (H ⊓ K).inv_mem (a1 hh hh' kk kk' e)
  simpa using this

/-- `k * k'⁻¹` lies in `H ⊓ K`. -/
theorem a3 (hh : h ∈ H) (hh' : h' ∈ H) (kk : k ∈ K) (kk' : k' ∈ K)
    (e : h * k = h' * k') : k * k'⁻¹ ∈ H ⊓ K := by
  rw [k_eq e]; exact a1 hh hh' kk kk' e

/-- `k' * k⁻¹` lies in `H ⊓ K`. -/
theorem a4 (hh : h ∈ H) (hh' : h' ∈ H) (kk : k ∈ K) (kk' : k' ∈ K)
    (e : h * k = h' * k') : k' * k⁻¹ ∈ H ⊓ K := by
  have := (H ⊓ K).inv_mem (a3 hh hh' kk kk' e)
  simpa using this

end

/-- All four accepted answers lie in `H ⊓ K`, and the first and third are equal. -/
theorem certificate : ∀ (G : Type) [Group G] (H K : Subgroup G) (h h' k k' : G),
    h ∈ H → h' ∈ H → k ∈ K → k' ∈ K → h * k = h' * k' →
    h⁻¹ * h' ∈ H ⊓ K ∧ h'⁻¹ * h ∈ H ⊓ K ∧ k * k'⁻¹ ∈ H ⊓ K ∧ k' * k⁻¹ ∈ H ⊓ K ∧
      k * k'⁻¹ = h⁻¹ * h' := by
  intro G _ H K h h' k k' hh hh' kk kk' e
  exact ⟨a1 hh hh' kk kk' e, a2 hh hh' kk kk' e, a3 hh hh' kk kk' e,
    a4 hh hh' kk kk' e, k_eq e⟩

end Arche.Developments.ProductFormulaAmbiguity.Check02
