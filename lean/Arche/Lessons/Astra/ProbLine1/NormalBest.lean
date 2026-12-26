import Arche.Lessons.Astra.ProbLine1.Markov
import Arche.Lessons.OperatorSemigroups.Heat
import Arche.Lessons.Statistics.CramerRao

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
open Arche.Lessons.Statistics Defs CramerRao
open Arche.Lessons.OperatorSemigroups

noncomputable section
namespace Arche.Lessons.Astra.ProbLine1.NormalBest

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

/-- At the parameter of interest, standardize by subtracting the fixed mean
and dividing by σ. Along the line the resulting variable is Z + t d. -/
def law (d : E) (t : ℝ) := (stdGaussian E).map fun z => z + t • d

instance (d : E) (t : ℝ) : IsProbabilityMeasure (law d t) :=
  by unfold law; exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

def p (d : E) (t : ℝ) (x : E) := Heat.rho (x - t • d)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma pos (d : E) (t : ℝ) (x : E) : 0 < p d t x := by unfold p Heat.rho; positivity

lemma density (d : E) (t : ℝ) : HasDensity volume (law d t) (p d t) := by
  refine ⟨fun x => (pos d t x).le, by unfold p Heat.rho; fun_prop, ?_⟩
  intro A hA
  have hp := measurePreserving_add_right (volume : Measure E) (t • d)
  rw [law,Measure.map_apply hp.measurable hA, Heat.gauss_density,
    withDensity_apply _ (hp.measurable hA),
    ← (hp.restrict_preimage hA).lintegral_comp (by unfold p Heat.rho; fun_prop)]
  simp [p]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma deriv_p (d : E) (t : ℝ) (x : E) :
    HasDerivAt (fun s => p d s x) (⟪d,x - t • d⟫ * p d t x) t := by
  have h : HasDerivAt (fun s : ℝ => x - s • d) (-d) t := by
    simpa using (((hasDerivAt_id' t).smul_const d).const_sub x)
  unfold p Heat.rho
  convert ((h.norm_sq.const_mul (-(1/2:ℝ))).exp.const_mul
    ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2))) using 1
  simp only [inner_neg_right,real_inner_comm d]
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma shift (d : E) (s t : ℝ) (x : E) :
    p d (t+s) x = p d t x * Real.exp (s * ⟪d,x-t • d⟫ - s^2*‖d‖^2/2) := by
  unfold p Heat.rho
  rw [mul_assoc, ← Real.exp_add, add_smul, ← sub_sub, norm_sub_sq_real,
    real_inner_smul_right, real_inner_comm d, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  congr 2
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma dominate (d : E) (t s : ℝ) (hs : |s| ≤ 1) (x : E) :
    |dp (p d) (t+s) x| ≤ (1+‖d‖^2) * Real.exp (2*‖d‖^2) *
      (p d (t+2) x + p d (t-2) x) := by
  let z := ⟪d,x - t • d⟫
  have hp := pos d t x
  have h1 : p d (t+s) x ≤ p d t x * Real.exp |z| := by
    rw [shift]
    apply mul_le_mul_of_nonneg_left _ hp.le
    apply Real.exp_le_exp.mpr
    exact (sub_le_self _ (by positivity)).trans ((le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) hs))
  have h2 : |⟪d,x-(t+s) • d⟫| ≤ (1+‖d‖^2) * Real.exp |z| := by
    rw [add_smul, ← sub_sub, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (sq_nonneg ‖d‖)]
    have hb := mul_le_of_le_one_left (sq_nonneg ‖d‖) hs
    have hc := Real.add_one_le_exp |z|
    change |z| + _ ≤ _
    nlinarith [mul_nonneg (sq_nonneg ‖d‖) (abs_nonneg z)]
  have h3 : p d t x * Real.exp (2*|z|) ≤ Real.exp (2*‖d‖^2) *
      (p d (t+2) x + p d (t-2) x) := by
    rw [sub_eq_add_neg, shift d 2 t, shift d (-2) t, mul_add]
    rcases le_total 0 z with h|h
    · refine le_trans (le_of_eq ?_) (le_add_of_nonneg_right (by positivity))
      rw [abs_of_nonneg h, mul_left_comm (Real.exp _) (p d t x), ← Real.exp_add]
      unfold z
      ring_nf
    · refine le_trans (le_of_eq ?_) (le_add_of_nonneg_left (by positivity))
      rw [abs_of_nonpos h, mul_left_comm (Real.exp _) (p d t x), ← Real.exp_add]
      unfold z
      ring_nf
  rw [dp, (deriv_p d (t+s) x).deriv, abs_mul, abs_of_pos (pos d _ _)]
  refine (mul_le_mul h2 h1 (pos d _ _).le (by positivity)).trans ?_
  calc
    _ = (1+‖d‖^2) * (p d t x * Real.exp (2*|z|)) := by
      rw [two_mul, Real.exp_add]; ring
    _ ≤ _ := by rw [mul_assoc (1+‖d‖^2) (Real.exp _)]; gcongr

lemma smooth (d : E) (S : E → ℝ) (hm : Measurable S)
    (hi : ∀ t, Integrable (fun x => S x ^ 2) (law d t)) :
    Smooth volume univ (law d) (p d) S := by
  refine ⟨isOpen_univ, ordConnected_univ, fun _ _ => inferInstance,
    fun t _ => density d t, ?_, fun x t _ => (deriv_p d t x).differentiableAt, ?_⟩
  · intro t _ r _
    ext x
    simp [pos]
  intro t _
  let C := (1+‖d‖^2) * Real.exp (2*‖d‖^2)
  refine ⟨Ioo (t-1) (t+1), subset_univ _, isOpen_Ioo, ordConnected_Ioo,
    ⟨by linarith, by linarith⟩, fun x => C * (p d (t+2) x + p d (t-2) x),
    measurable_const.mul ((density d _).measurable.add (density d _).measurable), ?_, ?_, ?_⟩
  · intro x
    exact mul_nonneg (by unfold C; positivity) (add_nonneg (pos d _ _).le (pos d _ _).le)
  · intro r hr x
    have h := dominate d t (r-t) (abs_le.mpr ⟨by linarith [hr.1], by linarith [hr.2]⟩) x
    rwa [add_sub_cancel] at h
  · have key (r) : Integrable (fun x => (1 + |S x|) * p d r x) volume := by
      apply (density d r).integrable_iff.mp
      exact (integrable_const 1).add
        (((memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr (hi r)).integrable
          (by norm_num)).abs
    refine (((key (t+2)).add (key (t-2))).const_mul C).congr (.of_forall fun x => ?_)
    dsimp
    ring


lemma information (d : E) (t : ℝ) :
    info (law d) (p d) t = ENNReal.ofReal (‖d‖^2) := by
  have eq (x) : score (p d) t x = ⟪d,x - t • d⟫ := by
    rw [score, if_pos (pos _ _ _), dp, (deriv_p _ _ _).deriv,
      mul_div_cancel_right₀ _ (pos _ _ _).ne']
  have hi : MemLp id 2 (stdGaussian E) := IsGaussian.memLp_two_id
  have hcov := covarianceBilin_apply hi d d
  rw [covarianceBilin_stdGaussian,innerSL_apply_apply,real_inner_self_eq_norm_sq] at hcov
  simp only [integral_id_stdGaussian,sub_zero,← sq] at hcov
  unfold info law
  simp_rw [eq]
  rw [lintegral_map (by fun_prop) (by fun_prop)]
  simp only [add_sub_cancel_right]
  rw [← ofReal_integral_eq_lintegral_ofReal _ (.of_forall fun x => sq_nonneg _), ← hcov]
  exact (hi.const_inner (𝕜 := ℝ) d).integrable_sq

lemma lower {d : E} (hd : d ≠ 0) {S : E → ℝ} (hm : Measurable S)
    (hi : ∀ t, Integrable (fun x => S x ^ 2) (law d t))
    (c : ℝ) (he : ∀ t, (∫ x, S x ∂law d t) = c + t) :
    1 / ‖d‖^2 ≤ Var[S; stdGaussian E] := by
  have hp : 0 < info (law d) (p d) 0 := by
    rw [information,ENNReal.ofReal_pos]
    positivity
  have hf : info (law d) (p d) 0 < ∞ := by rw [information]; finiteness
  have h := CramerRao.inequality hm (fun t _ => hi t) (smooth d S hm hi) (mem_univ 0) hp hf
  have de : deriv (fun t => ∫ x, S x ∂law d t) 0 = 1 := by
    simp_rw [he]
    simpa using ((hasDerivAt_id' (0:ℝ)).const_add c).deriv
  rw [de,one_pow,information,ENNReal.toReal_ofReal (sq_nonneg _)] at h
  have e : law d 0 = stdGaussian E := by simp [law]
  rwa [e] at h
