import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevProbFamiliesDerivativesSlopeIsTheMean2.Moments

open Real Filter Topology MeasureTheory ProbabilityTheory

noncomputable section

def A (t : ℝ) := 3 * log (1 + exp t)
def B (t : ℝ) := -log (1 - exp t)

lemma first (t : ℝ) : HasDerivAt A (3 * exp t / (1 + exp t)) t := by
  convert ((((hasDerivAt_exp t).const_add 1).log (by positivity)).const_mul 3) using 1
  · rfl
  ring

lemma second {t : ℝ} (h : t < 0) : HasDerivAt B (exp t / (1 - exp t)) t := by
  have pos : 0 < 1 - exp t := sub_pos.mpr (exp_lt_one_iff.mpr h)
  convert (((hasDerivAt_exp t).const_sub 1).log pos.ne').neg using 1
  · rfl
  ring

theorem derivatives :
    (∀ t : ℝ, deriv A t = 3 * exp t / (1 + exp t) ∧
      deriv (deriv A) t = 3 * exp t / (1 + exp t)^2) ∧
    (∀ t : ℝ, t < 0 → deriv B t = exp t / (1 - exp t) ∧
      deriv (deriv B) t = exp t / (1 - exp t)^2) := by
  constructor
  · intro t
    refine ⟨(first t).deriv,?_⟩
    rw [show deriv A = (fun s => 3 * exp s / (1 + exp s)) from funext fun s => (first s).deriv]
    refine Eq.trans (((hasDerivAt_exp t).const_mul 3).div ((hasDerivAt_exp t).const_add 1) (by positivity)).deriv ?_
    ring
  · intro t ht
    have pos : 0 < 1 - exp t := sub_pos.mpr (exp_lt_one_iff.mpr ht)
    refine ⟨(second ht).deriv,?_⟩
    have eq : deriv B =ᶠ[𝓝 t] fun s => exp s / (1 - exp s) := by
      filter_upwards [gt_mem_nhds ht] with s hs using (second hs).deriv
    rw [eq.deriv_eq]
    refine Eq.trans ((hasDerivAt_exp t).div ((hasDerivAt_exp t).const_sub 1) pos.ne').deriv ?_
    ring

theorem numbers :
    deriv A 0 = 3/2 ∧ deriv (deriv A) 0 = 3/4 ∧ exp (-log 2) = 1/2 ∧
    deriv B (-log 2) = 1 ∧ deriv (deriv B) (-log 2) = 2 := by
  have ht : -log 2 < 0 := neg_neg_of_pos (log_pos (by norm_num))
  obtain ⟨h₁,h₂⟩ := derivatives.1 0
  obtain ⟨h₃,h₄⟩ := derivatives.2 _ ht
  rw [h₁,h₂,h₃,h₄,exp_neg,exp_log (by norm_num)]
  norm_num

/-- The parameter-independent weight is absorbed into the base measure μ. -/
def law (μ : Measure ℝ) (F : ℝ → ℝ) (t : ℝ) :=
  μ.withDensity fun x => ENNReal.ofReal (exp (t*x - F t))

def normalized (μ : Measure ℝ) (F : ℝ → ℝ) (t : ℝ) :=
  ∀ᶠ s in 𝓝 t, (∫ x : ℝ, exp (s*x - F s) ∂μ) = 1

lemma moments {μ : Measure ℝ} {F : ℝ → ℝ} {t : ℝ} (h : normalized μ F t) :
    (∫ x : ℝ, x ∂law μ F t) = deriv F t ∧
    Var[id; law μ F t] = deriv (deriv F) t := by
  have mg : ∀ᶠ s in 𝓝 t, mgf id μ s = exp (F s) := by
    filter_upwards [h] with s hs
    simp_rw [exp_sub] at hs
    rw [integral_div,div_eq_iff (exp_pos _).ne',one_mul] at hs
    exact hs
  have ht : t ∈ interior (integrableExpSet id μ) := by
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [mg] with s hs
    by_contra hn
    have : mgf id μ s = 0 := integral_undef hn
    exact (exp_pos (F s)).ne' (hs.symm.trans this)
  have eq : cgf id μ =ᶠ[𝓝 t] F := by
    filter_upwards [mg] with s hs
    rw [cgf,hs,log_exp]
  have el : law μ F t = μ.tilted (t * id ·) := by
    ext s hs
    rw [law,withDensity_apply _ hs,tilted_mul_apply_cgf' hs (interior_subset ht),eq.eq_of_nhds]
    rfl
  rw [el]
  exact ⟨(integral_tilted_mul_self ht).trans eq.deriv_eq,
    (variance_tilted_mul ht).trans (by rw [iteratedDeriv_succ,iteratedDeriv_one]; exact eq.deriv.deriv_eq)⟩

theorem certificate :
    (∀ μ : Measure ℝ, normalized μ A 0 →
      (∫ x : ℝ, x ∂law μ A 0) = 3/2 ∧ Var[id; law μ A 0] = 3/4) ∧
    (∀ ν : Measure ℝ, normalized ν B (-log 2) →
      (∫ x : ℝ, x ∂law ν B (-log 2)) = 1 ∧ Var[id; law ν B (-log 2)] = 2) := by
  obtain ⟨a,b,_,c,d⟩ := numbers
  exact ⟨fun _ h => ⟨(moments h).1.trans a,(moments h).2.trans b⟩,
    fun _ h => ⟨(moments h).1.trans c,(moments h).2.trans d⟩⟩

end
end Arche.Lessons.Astra.ClaimsDevProbFamiliesDerivativesSlopeIsTheMean2.Moments
