import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dual.Defs

/-!
# The dual basis

Certificate of `cat.bidual.finite.proof`. That a linear map is determined by its values on a basis
(`lin.maps.agreement`) and that it can be prescribed there (behind `lin.maps.dual`) are taken from Mathlib.
-/

open Set Submodule Module

namespace Arche.Lessons.First.L1Bases.DualBasis

variable {K V I : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype I] [DecidableEq I]

/-- Step 1: both sides have the value `f(b_j)` at `b_j`. -/
lemma expand_functional (b : Basis I K V) {φ : I → V →ₗ[K] K}
    (hφ : ∀ i j, φ i (b j) = if j = i then 1 else 0) (f : V →ₗ[K] K) :
    f = ∑ i, f (b i) • φ i :=
  b.ext fun j => by simp [LinearMap.sum_apply, hφ]

/-- Step 2: the value of a relation at `b_j` is `c_j`. -/
lemma independent (b : Basis I K V) {φ : I → V →ₗ[K] K}
    (hφ : ∀ i j, φ i (b j) = if j = i then 1 else 0) : LinearIndependent K φ := by
  rw [Fintype.linearIndependent_iff]
  intro c zero j
  have := LinearMap.congr_fun zero (b j)
  simpa [LinearMap.sum_apply, hφ] using this

/-- Step 3: if `v = ∑ a_j b_j`, then `b_i^*(v) = a_i`. -/
lemma expand_vector (b : Basis I K V) {φ : I → V →ₗ[K] K}
    (hφ : ∀ i j, φ i (b j) = if j = i then 1 else 0) (v : V) : v = ∑ i, φ i v • b i := by
  obtain ⟨a, ha⟩ : ∃ a : I → K, v = ∑ j, a j • b j := ⟨b.repr v, (b.sum_repr v).symm⟩
  have coeff : ∀ i, φ i v = a i := by
    intro i
    rw [ha, map_sum]
    simp [hφ]
  simp only [coeff]
  exact ha

/-- Certifies `cat.bidual.finite.proof`. The dual vectors `φ_i = b_i^*` are the linear functionals with
`φ_i(b_i) = 1` and `φ_i(b_j) = 0` for `j ≠ i`; there is exactly one such family. It is independent and spans
`V^*`, the two dimensions are the number of basis vectors, and the two expansions hold. -/
theorem finite (b : Basis I K V) :
    (∃! φ : I → V →ₗ[K] K, ∀ i j, φ i (b j) = if j = i then 1 else 0) ∧
    ∀ φ : I → V →ₗ[K] K, (∀ i j, φ i (b j) = if j = i then 1 else 0) →
      (LinearIndependent K φ ∧ span K (range φ) = ⊤) ∧
      (Module.finrank K (V →ₗ[K] K) = Fintype.card I ∧ Module.finrank K V = Fintype.card I) ∧
      (∀ f : V →ₗ[K] K, f = ∑ i, f (b i) • φ i) ∧
      ∀ v : V, v = ∑ i, φ i v • b i := by
  constructor
  · refine ⟨fun i => b.constr K fun j => if j = i then 1 else 0, fun i j => b.constr_basis K _ j, ?_⟩
    intro ψ hψ
    exact funext fun i => b.ext fun j => (hψ i j).trans
      (b.constr_basis K (fun j => if j = i then (1 : K) else 0) j).symm
  · intro φ hφ
    have ind := independent b hφ
    have spans : span K (range φ) = ⊤ := by
      rw [eq_top_iff]
      intro f _
      rw [expand_functional b hφ f]
      exact sum_mem fun i _ => smul_mem _ _ (subset_span ⟨i, rfl⟩)
    exact ⟨⟨ind, spans⟩,
      ⟨Module.finrank_eq_card_basis (Basis.mk ind spans.ge), Module.finrank_eq_card_basis b⟩,
      expand_functional b hφ, expand_vector b hφ⟩

end Arche.Lessons.First.L1Bases.DualBasis
