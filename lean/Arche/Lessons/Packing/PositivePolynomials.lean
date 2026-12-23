import Mathlib

namespace Arche.Lessons.Packing.PositivePolynomials
open Finset
open scoped InnerProductSpace
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {ι : Type*} [Fintype ι] {X : Type*}

def sectionAt (e : OrthonormalBasis ι ℝ H) (v : X → H →ₗ[ℝ] ℝ) (x : X) :=
  ∑ i, v x (e i) • e i

/-- geo.packing.positive-polynomials.proof, step 1, evaluation. -/
theorem reproduce (e : OrthonormalBasis ι ℝ H) (v : X → H →ₗ[ℝ] ℝ) (x : X) (f : H) :
    ⟪sectionAt e v x, f⟫_ℝ = v x f := by
  have h := congrArg (v x) (e.sum_repr f)
  simp only [map_sum,map_smul,smul_eq_mul,OrthonormalBasis.repr_apply_apply] at h
  simpa only [sectionAt,sum_inner,real_inner_smul_left,mul_comm] using h

lemma uniqueSection (e : OrthonormalBasis ι ℝ H) (v : X → H →ₗ[ℝ] ℝ) (x : X)
    (u : H) (hu : ∀ f, ⟪u,f⟫_ℝ = v x f) : u = sectionAt e v x := by
  apply ext_inner_right ℝ
  intro f
  rw [hu,reproduce]

lemma invariant (e : OrthonormalBasis ι ℝ H) (v : X → H →ₗ[ℝ] ℝ)
    (g : X → X) (T : H ≃ₗᵢ[ℝ] H) (h : ∀ x f, v (g x) (T f) = v x f) (x y : X) :
    v (g y) (sectionAt e v (g x)) = v y (sectionAt e v x) := by
  have eq : T (sectionAt e v x) = sectionAt e v (g x) := by
    apply uniqueSection
    intro f
    obtain ⟨u,rfl⟩ := T.surjective f
    rw [T.inner_map_map,reproduce,h]
  rw [← eq,h]

-- On the two meridians, monomials in t and the perpendicular
-- coordinate u have total degree i+j. Average before substituting u².
open Polynomial
def averaged (i j : ℕ) : Polynomial ℝ :=
  if j % 2 = 0 then Polynomial.X^i * (1-Polynomial.X^2)^(j/2) else 0

lemma degreeBound (i j : ℕ) : (averaged i j).natDegree ≤ i+j := by
  unfold averaged
  split
  · apply natDegree_mul_le.trans
    rw [natDegree_X_pow]
    have h : (1-Polynomial.X^2 : Polynomial ℝ).natDegree ≤ 2 :=
      (natDegree_sub_le _ _).trans (by simp)
    have l := natDegree_pow_le_of_le (j/2) h
    omega
  · simp

/-- geo.packing.positive-polynomials.proof, step 2 on each monomial. -/
theorem meridian (i j : ℕ) (t u : ℝ) (hu : u^2 = 1-t^2) :
    (averaged i j).eval t = (t^i*u^j + t^i*(-u)^j)/2 := by
  unfold averaged
  split
  · rename_i h
    simp only [eval_mul,eval_pow,eval_X,eval_sub,eval_one,← hu,← pow_mul,
      show 2*(j/2) = j by omega]
    rw [(show Even j from Nat.even_iff.mpr h).neg_pow]
    ring
  · rename_i h
    rw [eval_zero,(show Odd j from Nat.odd_iff.mpr (by omega)).neg_pow]
    ring

/-- geo.packing.positive-polynomials.proof, step 3 for the basis kernel. -/
theorem squares (e : OrthonormalBasis ι ℝ H) (v : X → H →ₗ[ℝ] ℝ)
    {N : ℕ} (x : Fin N → X) :
    0 ≤ ∑ i, ∑ j, v (x j) (sectionAt e v (x i)) := by
  simp only [sectionAt,map_sum,map_smul,smul_eq_mul]
  simp_rw [show ∀ i, (∑ j, ∑ m, v (x i) (e m) * v (x j) (e m)) =
    ∑ m, ∑ j, v (x i) (e m) * v (x j) (e m) from fun _ => sum_comm]
  rw [sum_comm]
  apply sum_nonneg
  intro m _
  simp_rw [← mul_sum,← sum_mul]
  exact mul_self_nonneg _

end
end Arche.Lessons.Packing.PositivePolynomials
