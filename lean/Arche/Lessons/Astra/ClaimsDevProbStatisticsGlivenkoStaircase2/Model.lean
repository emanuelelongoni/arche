import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevProbStatisticsGlivenkoStaircase2.Model

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section

def Θ := Ioo (-1 : ℝ) 1

def s (x : Bool) : ℝ := if x then 1 else -1
def p (x : Bool) (t : ℝ) : ℝ := (1 + s x * t^2) / 2
def ell (x : Bool) (t : ℝ) := Real.log (p x t)

lemma pos (x : Bool) {t : ℝ} (ht : t ∈ Θ) : 0 < p x t := by
  obtain ⟨hl,hu⟩ := ht
  cases x
  · norm_num [p,s,abs_lt,hl,hu]
  · simp only [p,s,ite_true]; positivity

def heads (t : Θ) : unitInterval :=
  ⟨p true t, (pos _ t.property).le, by
    have := pos false t.property
    simp only [p,s, Bool.false_eq_true, ite_false, ite_true] at *
    linarith⟩

def law (t : Θ) : Measure Bool := bernoulliMeasure true false (heads t)

instance (t : Θ) : IsProbabilityMeasure (law t) := by unfold law; infer_instance

lemma mass (t : Θ) (x : Bool) : (law t).real {x} = p x t := by
  cases x <;> simp [law, heads,p,s]
  ring

lemma density (t : Θ) :
    law t = Measure.count.withDensity (fun x => ENNReal.ofReal (p x t)) := by
  apply Measure.ext_of_singleton
  intro x
  rw [withDensity_apply _ (measurableSet_singleton x)]
  simp [← mass, measureReal_def]

lemma smooth (x : Bool) : ContDiffOn ℝ 3 (ell x) Θ := by
  exact ContDiffOn.log (by unfold p; fun_prop) (fun t ht => (pos x ht).ne')

lemma dp (x : Bool) (t : ℝ) : HasDerivAt (p x) (s x * t) t := by
  convert ((((hasDerivAt_id' t).pow 2).const_mul (s x)).const_add 1).div_const 2 using 1
  · rfl
  · norm_num; ring

lemma score (x : Bool) {t : ℝ} (ht : t ∈ Θ) :
    deriv (ell x) t = (s x * t) / p x t :=
  ((dp x t).log (pos x ht).ne').deriv

lemma curvature (x : Bool) {t : ℝ} (ht : t ∈ Θ) :
    deriv (deriv (ell x)) t = (s x * p x t - (s x * t) * (s x * t)) / (p x t)^2 := by
  have e : deriv (ell x) =ᶠ[𝓝 t] (fun y => s x * y) / p x := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with y hy using score x hy
  rw [e.deriv_eq]
  have h : HasDerivAt (fun y => s x * y) (s x) t := by
    simpa using (hasDerivAt_id' t).const_mul (s x)
  exact (h.div (dp x t) (pos x ht).ne').deriv

def truth : Θ := ⟨1/2, by norm_num [Θ]⟩

lemma envelope :
    ∃ K : Bool → ℝ, Measurable K ∧ (∀ x, 0 ≤ K x) ∧ Integrable K (law truth) ∧
      ∀ x t, |t - 1/2| ≤ 1/4 → |iteratedDeriv 3 (ell x) t| ≤ K x := by
  have bound (x : Bool) : ∃ C, ∀ t ∈ Icc (1/4 : ℝ) (3/4), ‖iteratedDeriv 3 (ell x) t‖ ≤ C := by
    have c := (smooth x).continuousOn_iteratedDerivWithin (m := 3) (by norm_num)
      isOpen_Ioo.uniqueDiffOn
    apply isCompact_Icc.exists_bound_of_continuousOn
    refine (c.congr (iteratedDerivWithin_of_isOpen isOpen_Ioo).symm).mono ?_
    intro t ht
    constructor <;> linarith [ht.1,ht.2]
  choose K h using bound
  refine ⟨K, measurable_of_finite _, fun x => (norm_nonneg _).trans
    (h x (1/2) (by norm_num)), integrable_bernoulliMeasure _ _ _ _, ?_⟩
  intro x t ht
  rw [← Real.norm_eq_abs]
  exact h x t (by rw [abs_le] at ht; constructor <;> linarith)

def data : Fin 8 → Bool := ![true,true,true,true,true,false,false,false]
def U (t : ℝ) := ∑ i, deriv (ell (data i)) t

lemma roots : U 0 = 0 ∧ U (1/2) = 0 ∧ U (-1/2) = 0 := by
  have u (t : ℝ) (ht : t ∈ Θ) :
      U t = 5 * (s true * t / p true t) + 3 * (s false * t / p false t) := by
    simp only [U, score _ ht, data, Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Fin.sum_univ_zero]
    ring
  norm_num [u 0 (by norm_num [Θ]), u (1/2) (by norm_num [Θ]), u (-(1/2)) (by norm_num [Θ]), p,s]

theorem counterexample :
    (∀ t : Θ, law t = Measure.count.withDensity (fun x => ENNReal.ofReal (p x t))) ∧
    (∀ t ∈ Θ, ∀ x, 0 < p x t) ∧ (∀ x, ContDiffOn ℝ 3 (ell x) Θ) ∧
    (∫ x, deriv (ell x) (1/2) ∂law truth) = 0 ∧
    (∫ x, (deriv (ell x) (1/2))^2 ∂law truth) = 16/15 ∧ (0 : ℝ) < 16/15 ∧
    (∫ x, deriv (deriv (ell x)) (1/2) ∂law truth) = -(16/15) ∧
    (∃ K : Bool → ℝ, Measurable K ∧ (∀ x, 0 ≤ K x) ∧ Integrable K (law truth) ∧
      ∀ x t, |t - 1/2| ≤ 1/4 → |iteratedDeriv 3 (ell x) t| ≤ K x) ∧
    (law truth).real {true} = 5/8 ∧ (law truth).real {false} = 3/8 ∧
    (Measure.pi (fun _ : Fin 8 => law truth)) {data} > 0 ∧
    U 0 = 0 ∧ U (1/2) = 0 ∧ U (-1/2) = 0 := by
  refine ⟨density, fun _ ht x => pos x ht, smooth, ?_, ?_, by norm_num, ?_, envelope, ?_, ?_, ?_, roots⟩
  · rw [law,integral_bernoulliMeasure]
    norm_num [score _ (show (1/2 : ℝ) ∈ Θ by norm_num [Θ]), heads,truth,p,s]
  · rw [law,integral_bernoulliMeasure]
    norm_num [score _ (show (1/2 : ℝ) ∈ Θ by norm_num [Θ]), heads,truth,p,s]
  · rw [law,integral_bernoulliMeasure]
    norm_num [curvature _ (show (1/2 : ℝ) ∈ Θ by norm_num [Θ]), heads,truth,p,s]
  · rw [mass]; norm_num [truth,p,s]
  · rw [mass]; norm_num [truth,p,s]
  · rw [Measure.pi_singleton]
    rw [gt_iff_lt, pos_iff_ne_zero]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    have hp : 0 < (law truth).real {data i} := by rw [mass]; exact pos _ truth.property
    exact (ENNReal.toReal_pos_iff.mp hp).1.ne'

end
end Arche.Lessons.Astra.ClaimsDevProbStatisticsGlivenkoStaircase2.Model
