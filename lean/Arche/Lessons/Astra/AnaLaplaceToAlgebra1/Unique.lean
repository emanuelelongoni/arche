import Arche.Lessons.Astra.AnaLaplaceToAlgebra1.Shared
import Arche.Lessons.RiemannIntegral.Moments

namespace Arche.Lessons.Astra.AnaLaplaceToAlgebra1.Unique
open MeasureTheory Set Filter Topology Shared
noncomputable section

variable {a q h : ℝ} {f : Signal}

private lemma bounded {v : Signal} (ha : 0 ≤ a) (hv : Continuous v)
    (C : ℝ) (hc : 0 ≤ C) (bd : ∀ t ≥ (1:ℝ), ‖v t‖ ≤ C) : Moderate a v := by
  refine ⟨ha,hv.continuousOn,hv.integrableOn_Icc.mono_set Ioc_subset_Icc_self,C,hc,?_⟩
  intro t ht
  exact (bd t ht).trans (le_mul_of_one_le_right hc (Real.one_le_exp_iff.mpr
    (mul_nonneg ha (zero_le_one.trans ht))))

/-- The m+1 powers of the discount factor are independent, by a Vandermonde test. -/
theorem finite_failure (ha : 0 ≤ a) (m : ℕ) (p : Fin m → ℂ) (hp : ∀ i, a < (p i).re) :
    ∃ v : Signal, Moderate a v ∧ (∃ t > 0, v t ≠ 0) ∧ ∀ i, lap v (p i) = 0 := by
  let b := fun (j : Fin (m+1)) (t : ℝ) => (Real.exp (-t) : ℂ) ^ (j : ℕ)
  have bl (j : Fin (m+1)) (t : ℝ) (ht : 1 ≤ t) : ‖b j t‖ ≤ 1 := by
    simp only [b,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by linarith))
  have bm (j : Fin (m+1)) : Moderate a (b j) :=
    bounded ha (by unfold b; fun_prop) 1 zero_le_one (bl j)
  let A : Matrix (Fin m) (Fin (m+1)) ℂ := Matrix.of fun i j => lap (b j) (p i)
  have kn : LinearMap.ker A.mulVecLin ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simp)
  obtain ⟨c, hc, ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot kn
  let v := fun t : ℝ => ∑ j, c j * b j t
  refine ⟨v, bounded ha (by unfold v b; fun_prop) (∑ j, ‖c j‖) (by positivity) ?_, ?_, ?_⟩
  · intro t ht
    apply (norm_sum_le _ _).trans
    exact Finset.sum_le_sum fun j _ => by
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (bl j t ht)
  · by_contra! hn
    let T := fun j : Fin (m+1) => (j.val : ℝ) + 1
    have inj : Function.Injective (fun j => (Real.exp (-(T j)) : ℂ)) := by
      intro i j e
      apply Fin.ext
      have h := neg_injective (Real.exp_injective (Complex.ofReal_injective e))
      exact_mod_cast add_right_cancel h
    exact ne (Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero inj
      (fun j => hn (T j) (by unfold T; positivity)))
  · intro i
    change A.mulVec c = 0 at hc
    have e := congrFun hc i
    change (∑ j, lap (b j) (p i) * c j) = 0 at e
    rw [← e]
    unfold lap v
    simp_rw [Finset.mul_sum, ← mul_assoc, mul_right_comm (weight _ _) (c _)]
    rw [integral_finsetSum]
    · simp_rw [integral_mul_const]
    · exact fun j _ => (weighted (bm j) (hp i)).mul_const _

private lemma realWeight (q t : ℝ) : weight q t = (Real.exp (-q*t) : ℂ) := by
  simp [weight]

private lemma primitive {d : Signal} (hd : IntegrableOn d (Ioi 0))
    (cd : ContinuousOn d (Ioi 0)) :
    ∃ g : Signal, Continuous g ∧ g 0 = 0 ∧ Tendsto g atTop (𝓝 (∫ t in Ioi 0, d t)) ∧
    (∀ x > 0, HasDerivAt g (d x) x) ∧ Moderate 0 g := by
  let D := (Ioi (0 : ℝ)).indicator d
  have hD : Integrable D := hd.integrable_indicator measurableSet_Ioi
  let g := fun t : ℝ => ∫ x in (0:ℝ)..t, D x
  have cg : Continuous g := hD.continuous_primitive 0
  refine ⟨g,cg,by simp [g],?_,?_,bounded le_rfl cg (∫ x, ‖D x‖) (by positivity) ?_⟩
  · have ht := intervalIntegral_tendsto_integral_Ioi (0:ℝ) hD.integrableOn tendsto_id
    simpa [g,D,integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi] using ht
  · intro x hx
    have hn := Ioi_mem_nhds hx
    have eq : D =ᶠ[𝓝 x] d := by
      filter_upwards [hn] with t ht using indicator_of_mem ht d
    rw [← eq.self_of_nhds]
    exact intervalIntegral.integral_hasDerivAt_right hD.intervalIntegrable
      hD.aestronglyMeasurable.stronglyMeasurableAtFilter ((cd.continuousAt hn).congr eq.symm)
  · intro t ht
    rw [show g t = ∫ x in Ioc 0 t, D x from intervalIntegral.integral_of_le (zero_le_one.trans ht)]
    exact (norm_integral_le_integral_norm _).trans
      (setIntegral_le_integral hD.norm (Filter.Eventually.of_forall fun x => norm_nonneg _))

private lemma parts {r : ℝ} (hr : 0 < r) {g d : Signal} (cg : Continuous g)
    (gz : g 0 = 0) {L : ℂ} (gl : Tendsto g atTop (𝓝 L))
    (dg : ∀ t > 0, HasDerivAt g (d t) t) (mg : Moderate 0 g)
    (hi : IntegrableOn (fun t => weight r t * d t) (Ioi 0))
    (hz : (∫ t in Ioi (0:ℝ), weight r t * d t) = 0) :
    lap g r = 0 := by
  let u := weight (r:ℂ)
  let u' := fun t => -(r:ℂ) * u t
  have du (x : ℝ) (_ : x ∈ Ioi (0:ℝ)) : HasDerivAt u (u' x) x := by
    have h := (((hasDerivAt_id' x).const_mul (-r)).exp).ofReal_comp
    simpa [u,u',show weight (r:ℂ) = fun t => (Real.exp (-r*t):ℂ) from funext (realWeight r),
      mul_comm] using h
  have hv : IntegrableOn (u' * g) (Ioi 0) := by
    simp only [u',Pi.mul_def,mul_assoc]
    exact (weighted mg (p := r) (by simpa)).const_mul _
  have h0 : Tendsto (u * g) (𝓝[>] 0) (𝓝 0) := by
    have c : Continuous (u * g) := (show Continuous u by unfold u weight; fun_prop).mul cg
    simpa [gz] using c.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
  have hinf : Tendsto (u * g) atTop (𝓝 0) := by
    have e : Tendsto u atTop (𝓝 0) := by
      rw [show u = fun t => (Real.exp (-r*t):ℂ) from funext (realWeight r)]
      simpa using (Real.tendsto_exp_atBot.comp
        (tendsto_const_nhds.neg_mul_atTop (neg_lt_zero.mpr hr) tendsto_id)).ofReal
    simpa [Pi.mul_def] using e.mul gl
  have h := integral_Ioi_mul_deriv_eq_deriv_mul du dg hi hv h0 hinf
  change (∫ t in Ioi (0:ℝ), u t * d t) = 0 at hz
  simp only [hz,u',mul_assoc, integral_const_mul,sub_zero,zero_sub,zero_eq_neg] at h
  exact (mul_eq_zero.mp h).resolve_left (by exact neg_ne_zero.mpr (by exact_mod_cast hr.ne'))

#check continuousWithinAt_update_same
#check Real.tendsto_log_nhdsGT_zero
#check Real.exp_nat_mul
#check MeasureTheory.integral_image_eq_integral_deriv_smul_of_antitoneOn
#check intervalIntegral.integral_of_le
#check integral_Icc_eq_integral_Ioc
#check RCLike.im_eq_complex_im
#check Real.log_nonpos
#check ContinuousOn.integrableOn_Icc

