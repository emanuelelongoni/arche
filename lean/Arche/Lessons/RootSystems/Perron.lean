import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Tactic

/-! Step 2 of grp.root-systems.coxeter-number.proof: a symmetric matrix with entries at least `0`
and a connected graph has an eigenvector with positive coordinates. -/

noncomputable section
open scoped RealInnerProductSpace
namespace Arche.Lessons.RootSystems.Perron

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The matrix as an operator. -/
def op (M : Matrix ι ι ℝ) : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  (Matrix.toEuclideanLin M).toContinuousLinearMap

lemma op_apply (M : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) (i : ι) :
    op M x i = ∑ j, M i j * x j := by
  simp [op, Matrix.mulVec, dotProduct]

lemma form_apply (M : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    (op M).reApplyInnerSelf x = ∑ i, ∑ j, M i j * x j * x i := by
  rw [ContinuousLinearMap.reApplyInnerSelf_apply]
  simp only [PiLp.inner_apply, op_apply, RCLike.re_to_real, RCLike.inner_apply, conj_trivial]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring

theorem perron [Nontrivial ι] (M : Matrix ι ι ℝ) (hsymm : ∀ i j, M i j = M j i)
    (hpos : ∀ i j, 0 ≤ M i j)
    (hconn : ∀ i j, Relation.ReflTransGen (fun k l => M k l ≠ 0) i j) :
    ∃ μ : ℝ, 0 < μ ∧ ∃ x : ι → ℝ, (∀ i, 0 < x i) ∧ ∀ i, ∑ j, M i j * x j = μ * x i := by
  have hT : IsSelfAdjoint (op M) := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    apply Matrix.isSymmetric_toEuclideanLin_iff.2
    ext i j; simp [hsymm j i]
  -- the largest value on the unit sphere is attained
  have hne : (Metric.sphere (0 : EuclideanSpace ℝ ι) 1).Nonempty :=
    NormedSpace.sphere_nonempty.2 zero_le_one
  obtain ⟨x₁, hx₁, hmax₁⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ ι) 1).exists_isMaxOn hne
    (op M).reApplyInnerSelf_continuous.continuousOn
  -- it is attained at the vector of the absolute values too
  let x : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i => |x₁ i|
  have hx0 : ∀ i, 0 ≤ x i := fun i => abs_nonneg _
  have hx : ‖x‖ = 1 := by
    have h1 : ‖x₁‖ = 1 := by simpa using hx₁
    rw [← h1, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    simp [x]
  have hle : (op M).reApplyInnerSelf x₁ ≤ (op M).reApplyInnerSelf x := by
    rw [form_apply, form_apply]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have h1 : x₁ j * x₁ i ≤ |x₁ j| * |x₁ i| := by rw [← abs_mul]; exact le_abs_self _
    have := mul_le_mul_of_nonneg_left h1 (hpos i j)
    simp only [x]; linarith
  have hmax : IsMaxOn (op M).reApplyInnerSelf (Metric.sphere 0 ‖x‖) x := by
    rw [hx]; exact fun z hz => (hmax₁ hz).trans hle
  have heig := hT.eq_smul_self_of_isLocalExtrOn_real (Or.inr hmax.isLocalMaxOn)
  set μ := (op M).rayleighQuotient x with hμdef
  have hμ : μ = (op M).reApplyInnerSelf x := by
    rw [hμdef, ContinuousLinearMap.rayleighQuotient, hx]; simp
  have hMx : ∀ i, ∑ j, M i j * x j = μ * x i := by
    intro i
    rw [← op_apply, heig]; simp
  -- the largest value is positive
  have hedge : ∀ i, ∃ j, M i j ≠ 0 := by
    intro i
    obtain ⟨j, hj⟩ := exists_ne i
    rcases (hconn i j).cases_head with h1 | ⟨k, h1, _⟩
    · exact absurd h1.symm hj
    · exact ⟨k, h1⟩
  have hμ0 : 0 < μ := by
    let z : EuclideanSpace ℝ ι := WithLp.toLp 2 fun _ => 1
    have h1 : 0 < (op M).reApplyInnerSelf z := by
      rw [form_apply]
      simp only [z, mul_one]
      obtain ⟨i⟩ : Nonempty ι := inferInstance
      refine Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun j _ => hpos i j) ⟨i, by simp, ?_⟩
      obtain ⟨j, hj⟩ := hedge i
      exact Finset.sum_pos' (fun j _ => hpos i j) ⟨j, by simp, (hpos i j).lt_of_ne' hj⟩
    have h2 : z ≠ 0 := by
      rintro h3; rw [h3] at h1; simp [ContinuousLinearMap.reApplyInnerSelf_apply] at h1
    have h3 : 0 < ‖z‖ := norm_pos_iff.2 h2
    have h4 := hmax (show ‖z‖⁻¹ • z ∈ Metric.sphere (0 : EuclideanSpace ℝ ι) ‖x‖ by
      rw [hx]; simp [norm_smul, h3.ne'])
    rw [Set.mem_ofPred_eq, ContinuousLinearMap.reApplyInnerSelf_smul, ← hμ] at h4
    refine lt_of_lt_of_le ?_ h4
    have : 0 < ‖‖z‖⁻¹‖ := by rw [norm_pos_iff]; positivity
    positivity
  refine ⟨μ, hμ0, x, ?_, hMx⟩
  -- a zero coordinate spreads along the graph
  by_contra! hc
  obtain ⟨i, hi⟩ := hc
  have hi0 : x i = 0 := le_antisymm hi (hx0 i)
  have hall : ∀ j, x j = 0 := by
    intro j
    induction hconn i j with
    | refl => exact hi0
    | tail _ h1 ih =>
      rename_i k l _
      have h2 := hMx k
      rw [ih, mul_zero, Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => mul_nonneg (hpos k j) (hx0 j))] at h2
      exact (mul_eq_zero.1 (h2 l (Finset.mem_univ l))).resolve_left h1
  have : x = 0 := by ext j; exact hall j
  rw [this] at hx; simp at hx

end Arche.Lessons.RootSystems.Perron
