import Arche.Lessons.CliffordAlgebras.Hurwitz
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

namespace Arche.Lessons.CliffordAlgebras.Fields

open Defs SharedB Hurwitz

/-- Steps 1 and 2: a product that respects lengths gives the linear maps `J_i`. -/
lemma of_product {m n : ℕ} {f : E (m + 1) →ₗ[ℝ] E n →ₗ[ℝ] E n} (hf : Respects f) :
    ∃ J : Fin m → E n →ₗ[ℝ] E n, ∀ x : E n, ‖x‖ = 1 →
      Orthonormal ℝ (Fin.cons x fun i => J i x : Fin (m + 1) → E n) := by
  -- the normalised product
  obtain ⟨g, hg, one⟩ := normalise hf (EuclideanSpace.single (Fin.last m) 1) (by simp)
  refine ⟨fun i => g (EuclideanSpace.single i.castSucc 1), fun x hx => ?_⟩
  -- for a fixed unit vector `x` the map `t ↦ g t x` preserves lengths, hence inner products
  let L : E (m + 1) →ₗᵢ[ℝ] E n := ⟨g.flip x, fun t => by
    rw [LinearMap.flip_apply, hg, hx, mul_one]⟩
  have o := ((EuclideanSpace.basisFun (Fin (m + 1)) ℝ).orthonormal.comp_linearIsometry L).comp
    (Fin.cons (Fin.last m) Fin.castSucc) (Fin.cons_injective_iff.2
      ⟨by rintro ⟨i, hi⟩; exact (Fin.castSucc_lt_last i).ne hi, Fin.castSucc_injective m⟩)
  convert o using 1
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simpa [L] using (one x).symm
  · simp [L]

lemma rho_even {n : ℕ} (hn : 1 ≤ n) (h : Even n) : 2 ≤ rho n := by
  obtain ⟨a, b, c, hb, hc, rfl⟩ := decompose n hn
  rw [rho_eq a b c hb hc]
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · have : b ≠ 0 := by
      rintro rfl
      simp only [Nat.mul_zero, Nat.zero_add, pow_zero, one_mul] at h
      exact (Nat.not_even_iff_odd.2 hc) h
    have : 2 ^ 1 ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  · have : 1 ≤ 2 ^ b := Nat.one_le_two_pow
    omega

/-- ring.clifford.fields.proof. For `n ≥ 1` and `m = ρ(n) - 1` there are linear maps `J_1, …, J_m`
of `ℝⁿ` such that `x, J_1 x, …, J_m x` are orthonormal for every unit vector `x`. So the `J_i` are
continuous, tangent to the sphere and linearly independent at every point. For `n = 2, 4, 8` they
span the tangent space. For even `n` we have `m ≥ 1`, and for odd `n` we have `m = 0`. -/
theorem fields (n : ℕ) (hn : 1 ≤ n) :
    (∃ J : Fin (rho n - 1) → E n →ₗ[ℝ] E n,
      (∀ x : E n, ‖x‖ = 1 →
        Orthonormal ℝ (Fin.cons x fun i => J i x : Fin (rho n - 1 + 1) → E n)) ∧
      (∀ i, Continuous (J i)) ∧
      (∀ x : E n, ‖x‖ = 1 → (∀ i, inner ℝ x (J i x) = 0) ∧ LinearIndependent ℝ fun i => J i x) ∧
      (n = 2 ∨ n = 4 ∨ n = 8 → rho n - 1 = n - 1 ∧
        ∀ x : E n, ‖x‖ = 1 → Submodule.span ℝ (Set.range fun i => J i x) = (ℝ ∙ x)ᗮ)) ∧
    (Even n → 1 ≤ rho n - 1) ∧ (Odd n → rho n - 1 = 0) := by
  refine ⟨?_, fun h => by have := rho_even hn h; omega, fun h => by rw [rho_odd n h]⟩
  -- `r = ρ(n) = m + 1`
  have hr : rho n - 1 + 1 = rho n := Nat.sub_add_cancel (rho_pos n)
  obtain ⟨f, hf⟩ := (exists_iff (r := rho n - 1 + 1) hn (by omega)).2 hr.le
  obtain ⟨J, hJ⟩ := of_product hf
  have tangent (x : E n) (hx : ‖x‖ = 1) (i) : inner ℝ x (J i x) = 0 := by
    simpa using (hJ x hx).2 (Fin.succ_ne_zero i).symm
  have indep (x : E n) (hx : ‖x‖ = 1) : LinearIndependent ℝ fun i => J i x := by
    simpa [Function.comp_def] using (hJ x hx).linearIndependent.comp _ (Fin.succ_injective _)
  refine ⟨J, hJ, fun i => (J i).continuous_of_finiteDimensional, fun x hx =>
    ⟨tangent x hx, indep x hx⟩, fun h => ?_⟩
  have rn : rho n = n := by
    rcases h with rfl | rfl | rfl
    · exact rho_eq 0 1 1 (by norm_num) odd_one
    · exact rho_eq 0 2 1 (by norm_num) odd_one
    · exact rho_eq 0 3 1 (by norm_num) odd_one
  refine ⟨by rw [rn], fun x hx => ?_⟩
  -- the span has the dimension `n - 1` of the tangent space
  refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 ?_) ?_
  · rintro _ ⟨i, rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.2 (tangent x hx i)
  · have dim := (ℝ ∙ x).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton (by rintro rfl; simp at hx), finrank_euclideanSpace_fin] at dim
    rw [finrank_span_eq_card (indep x hx), Fintype.card_fin, rn]
    omega

end Arche.Lessons.CliffordAlgebras.Fields
