import Arche.Lessons.Astra.ProbLine4.Shared
import Arche.Lessons.Astra.ClaimsDevProbLineGaussMarkovTwoStones2.Places

namespace Arche.Lessons.Astra.ProbLine4.Noise
open ProbabilityTheory MeasureTheory Shared Arche.Lessons.Astra.ClaimsDevProbLineGaussMarkovTwoStones2.Places
variable {n : ℕ}

def NoiseResult (x : Fin n → ℝ) (t : ℝ) : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {σ : ℝ} {ε : Fin n → Ω → ℝ}, Errors μ σ ε → ∀ c d : ℝ,
    Var[weighted (slope x) (obs x c d ε); μ] = σ^2 / spread x ∧
    Var[weighted (wt x t) (obs x c d ε); μ] = σ^2 * lev x t ∧
    ∀ ξ : Ω → ℝ, (∀ i, ∫ ω, ε i ω ∂μ = 0) → MemLp ξ 2 μ →
      (∫ ω, ξ ω ∂μ) = 0 → Var[ξ; μ] = σ^2 → (∀ i, cov[ξ, ε i; μ] = 0) →
      let diff := fun ω => c + d*t + ξ ω - weighted (wt x t) (obs x c d ε) ω
      (∫ ω, diff ω ∂μ) = 0 ∧ Var[diff; μ] = σ^2 * (1 + lev x t)

theorem estimate (x : Fin n → ℝ) (t : ℝ) (hw : ∑ i, wt x t i = 1)
    (hx : ∑ i, wt x t i * x i = t) (hw2 : ∑ i, wt x t i ^ 2 = lev x t)
    (hs : ∑ i, slope x i ^ 2 = 1 / spread x) : NoiseResult x t := by
  intro Ω _ μ _ σ ε h c d
  refine ⟨by rw [var_weighted h,hs]; ring,by rw [var_weighted h,hw2]; ring,?_⟩
  intro ξ hm hξ mξ vξ cross diff
  let L : Ω → ℝ := weighted (wt x t) ε
  have hl : MemLp L 2 μ := memLp_finsetSum _ fun i _ => (h.lp i).const_mul (wt x t i)
  have zero : ∫ ω, L ω ∂μ = 0 := by
    unfold L weighted
    rw [integral_finsetSum (f := fun i ω => wt x t i * ε i ω) _ fun i _ =>
      ((h.lp i).integrable (by norm_num)).const_mul _]
    simp [integral_const_mul,hm]
  have vl : Var[L; μ] = lev x t * σ^2 := by
    have hz : obs x 0 0 ε = ε := by ext; simp [obs]
    simpa only [hz,hw2] using var_weighted h x 0 0 (wt x t)
  have cl : cov[ξ,L;μ] = 0 := by
    have eq : L = ∑ i, (fun ω => wt x t i * ε i ω) := by ext ω; simp [L,weighted]
    rw [eq,covariance_sum_right (X := fun i ω => wt x t i * ε i ω)
      (fun i => (h.lp i).const_mul _) hξ]
    simp [covariance_const_mul_right,cross]
  have hc : ∑ i, wt x t i * c = c := by rw [← Finset.sum_mul,hw,one_mul]
  have hd : ∑ i, wt x t i * (d*x i) = d*t := by
    simp_rw [mul_left_comm (wt x t _) d,← Finset.mul_sum,hx]
  have de : diff = ξ - L := by
    funext ω
    simp only [diff,L,weighted,obs,mul_add,Finset.sum_add_distrib,Pi.sub_apply,hc,hd]
    ring
  rw [de, variance_sub hξ hl,vl,vξ,cl]
  constructor
  · change (∫ ω, ξ ω - L ω ∂μ) = _
    rw [integral_sub (hξ.integrable (by norm_num)) (hl.integrable (by norm_num)),mξ,zero,sub_zero]
  · ring

end Arche.Lessons.Astra.ProbLine4.Noise
