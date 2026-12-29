import Arche.Lessons.Astra.AnaLaplaceToAlgebra3.Shared
import Arche.Lessons.RiemannIntegral.Moments

namespace Arche.Lessons.Astra.AnaLaplaceToAlgebra3.Unique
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


private lemma moments {G : Signal} (hG : ContinuousOn G (Icc 0 1))
    (hm : ∀ n : ℕ, (∫ x in Ioc (0:ℝ) 1, (x : ℂ)^n * G x) = 0) :
    ∀ x ∈ Icc (0:ℝ) 1, G x = 0 := by
  have hi (n : ℕ) : IntegrableOn (fun x : ℝ => (x : ℂ)^n * G x) (Ioc 0 1) :=
    ((show ContinuousOn (fun x : ℝ => (x : ℂ)^n) (Icc 0 1) from (Complex.continuous_ofReal.pow n).continuousOn).mul hG
      |>.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  intro x hx
  apply Complex.ext
  · apply Arche.Lessons.RiemannIntegral.Moments.vanishes (Complex.continuous_re.comp_continuousOn hG) _ x hx
    intro n
    rw [intervalIntegral.integral_of_le zero_le_one]
    have e := integral_re (hi n)
    rw [hm] at e
    simpa [← Complex.ofReal_pow,Function.comp_def] using e
  · apply Arche.Lessons.RiemannIntegral.Moments.vanishes (Complex.continuous_im.comp_continuousOn hG) _ x hx
    intro n
    rw [intervalIntegral.integral_of_le zero_le_one]
    have e := integral_im (hi n)
    rw [hm] at e
    simpa [← Complex.ofReal_pow,Function.comp_def] using e

private lemma recover {g : Signal} (cg : Continuous g) {L : ℂ} (gl : Tendsto g atTop (𝓝 L))
    (hh : 0 < h) (hz : ∀ n : ℕ, lap g (((n:ℝ)+1)*h : ℝ) = 0) :
    ∀ t > 0, g t = 0 := by
  let X := fun t : ℝ => Real.exp (-h*t)
  let T := fun x : ℝ => -Real.log x / h
  let G := Function.update (g ∘ T) 0 L
  have inv (t : ℝ) : G (X t) = g t := by
    unfold G
    rw [Function.update_of_ne (Real.exp_pos _).ne']
    simp [T,hh.ne']
  have C : ContinuousOn G (Icc 0 1) := by
    intro x hx
    by_cases e : x = 0
    · subst x
      apply continuousWithinAt_update_same.mpr
      have ht : Tendsto T (𝓝[>] 0) atTop :=
        (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).atTop_div_const hh
      exact (gl.comp ht).mono_left (nhdsWithin_mono _ fun y hy =>
        lt_of_le_of_ne hy.1.1 (Ne.symm hy.2))
    · have ct : ContinuousAt T x := by unfold T; fun_prop
      have eq : G =ᶠ[𝓝 x] g ∘ T := by
        filter_upwards [eventually_ne_nhds e] with y hy using Function.update_of_ne hy _ _
      exact ((cg.continuousAt.comp ct).congr eq.symm).continuousWithinAt
  have img : X '' Ioi 0 = Ioo 0 1 := by
    ext x
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hh) ht)⟩
    · intro hx
      refine ⟨T x,div_pos (neg_pos.mpr (Real.log_neg hx.1 hx.2)) hh,?_⟩
      unfold X T
      rw [show -h * (-Real.log x / h) = Real.log x by field_simp,Real.exp_log hx.1]
  have dx (t : ℝ) (_ : t ∈ Ioi (0:ℝ)) : HasDerivWithinAt X (X t * (-h)) (Ioi 0) t := by
    simpa [X] using (((hasDerivAt_id' t).const_mul (-h)).exp.hasDerivWithinAt (s := Ioi 0))
  have dec : AntitoneOn X (Ioi 0) :=
    fun _ _ _ _ e => Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left e (neg_nonpos.mpr hh.le))
  have zero (n : ℕ) : (∫ x in Ioc (0:ℝ) 1, (x : ℂ)^n * G x) = 0 := by
    rw [integral_Ioc_eq_integral_Ioo, ← img,
      integral_image_eq_integral_deriv_smul_of_antitoneOn measurableSet_Ioi dx dec]
    have eq (t : ℝ) : -(X t * -h) • ((X t : ℂ)^n * G (X t)) =
        (h:ℂ) * (weight (((n:ℝ)+1)*h : ℝ) t * g t) := by
      rw [inv,realWeight,show -(((n:ℝ)+1)*h)*t = (n:ℝ)*(-h*t)+(-h*t) by ring,
        Real.exp_add,Real.exp_natCast_mul,Complex.real_smul]
      unfold X
      push_cast
      ring
    simp_rw [eq, integral_const_mul]
    exact mul_eq_zero_of_right _ (hz n)
  intro t ht
  rw [← inv]
  exact moments C zero _ (Ioo_subset_Icc_self (img ▸ mem_image_of_mem X ht))

theorem vanishing (hf : Moderate a f) (hq : a < q) (hh : 0 < h)
    (hz : ∀ n : ℕ, lap f (q+((n:ℝ)+1)*h : ℝ) = 0) : ∀ t > 0, f t = 0 := by
  let d : Signal := fun t => weight q t * f t
  have id' : IntegrableOn d (Ioi 0) := weighted hf (p := q) (by simpa)
  have cd : ContinuousOn d (Ioi 0) :=
    (show Continuous (weight q) by unfold weight; fun_prop).continuousOn.mul hf.2.1
  obtain ⟨g,cg,gz,gl,dg,mg⟩ := primitive id' cd
  have hg : ∀ t > 0, g t = 0 := by
    refine recover cg gl hh fun n => ?_
    let r : ℝ := ((n:ℝ)+1)*h
    have hr : 0 < r := by unfold r; positivity
    have eq : (fun t => weight r t * d t) = fun t => weight (q+r : ℝ) t * f t := by
      ext t : 1
      unfold d weight
      rw [← mul_assoc, ← Complex.exp_add]
      push_cast
      ring_nf
    refine parts hr cg gz gl dg mg ?_ ?_
    · rw [eq]
      exact weighted hf (by simp; linarith)
    · rw [eq]
      exact hz n
  intro t ht
  have e : g =ᶠ[𝓝 t] (fun _ => (0:ℂ)) := by
    filter_upwards [Ioi_mem_nhds ht] with x hx using hg x hx
  have z := ((dg t ht).congr_of_eventuallyEq e.symm).unique (hasDerivAt_const t (0:ℂ))
  exact (mul_eq_zero.mp z).resolve_left (Complex.exp_ne_zero _)

theorem certificate :
    (∀ (a q h : ℝ) (f : Signal), Moderate a f → a < q → 0 < h →
      (∀ n : ℕ, lap f (q+((n:ℝ)+1)*h : ℝ) = 0) → ∀ t > 0, f t = 0) ∧
    (∀ (a q h : ℝ) (f g : Signal), Moderate a f → Moderate a g → a < q → 0 < h →
      (∀ n : ℕ, lap f (q+((n:ℝ)+1)*h : ℝ) = lap g (q+((n:ℝ)+1)*h : ℝ)) →
      EqOn f g (Ioi 0)) ∧
    (∀ a : ℝ, 0 ≤ a → ∀ (m : ℕ) (p : Fin m → ℂ), (∀ i, a < (p i).re) →
      ∃ v : Signal, Moderate a v ∧ (∃ t > 0, v t ≠ 0) ∧ ∀ i, lap v (p i) = 0) := by
  refine ⟨fun _ _ _ _ => vanishing,?_,fun _ => finite_failure⟩
  intro a q h f g hf hg hq hh eq t ht
  have md : Moderate a (f-g) := by
    obtain ⟨C,hC,bC⟩ := hf.2.2.2
    obtain ⟨D,hD,bD⟩ := hg.2.2.2
    refine ⟨hf.1,hf.2.1.sub hg.2.1,hf.2.2.1.sub hg.2.2.1,C+D,add_nonneg hC hD,?_⟩
    intro x hx
    rw [Pi.sub_apply, add_mul]
    exact (norm_sub_le _ _).trans (add_le_add (bC x hx) (bD x hx))
  apply sub_eq_zero.mp
  change (f-g) t = 0
  refine vanishing md hq hh ?_ t ht
  intro n
  let p : ℂ := (q+((n:ℝ)+1)*h : ℝ)
  have hp : a < p.re := by
    unfold p; rw [Complex.ofReal_re]
    exact hq.trans (lt_add_of_pos_right _ (by positivity))
  change lap (f-g) p = 0
  unfold lap
  simp_rw [Pi.sub_apply, mul_sub]
  rw [integral_sub (weighted hf hp) (weighted hg hp)]
  exact sub_eq_zero.mpr (eq n)

end
end Arche.Lessons.Astra.AnaLaplaceToAlgebra3.Unique

