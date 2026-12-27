import Arche.Lessons.Astra.ClaimsDevAnaContractPicardOneFuture1.Delay
import Arche.Lessons.Astra.ClaimsDevAnaContractPicardOneFuture1.Squeeze

namespace Arche.Lessons.Astra.ClaimsDevAnaContractPicardOneFuture1.Comparison
open Set Filter MeasureTheory intervalIntegral
open scoped Topology
noncomputable section

def scale (a : ℝ) (n : ℕ) := a ^ ((1/2 : ℝ)^n)

lemma scales {a : ℝ} (ha : 0 < a) :
    Tendsto (scale a) atTop (𝓝 1) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1:ℝ)/2 < 1)
  unfold scale
  simpa only [Real.rpow_zero, Function.comp_def] using
    (Real.continuousAt_const_rpow (b := 0) ha.ne').tendsto.comp h

lemma next_scale {a : ℝ} (ha : 0 < a) (n : ℕ) :
    scale a (n+1) = Real.sqrt (scale a n) := by
  rw [scale, scale, pow_succ, Real.rpow_mul ha.le, Real.sqrt_eq_rpow]

def step (x : ℝ → ℝ) (t : ℝ) := ∫ s in (0:ℝ)..t, 2 * Real.sqrt (x s)

def ramp (a r : ℝ) (t : ℝ) := a * (max (t-r) 0)^2

lemma cr (a r : ℝ) : Continuous (ramp a r) := by unfold ramp; fun_prop

lemma formula (a r t : ℝ) (ha : 0 ≤ a) (ht : 0 ≤ t) :
    step (ramp a r) t = ramp (Real.sqrt a) r t - ramp (Real.sqrt a) r 0 := by
  let f := fun s => 2 * Real.sqrt (ramp a r s)
  have cf : Continuous f := continuous_const.mul (cr a r).sqrt
  have low (u : ℝ) (h0 : 0 ≤ u) (hu : u ≤ r) : (∫ s in (0:ℝ)..u, f s) = 0 := by
    calc
      _ = ∫ _ in (0:ℝ)..u, (0:ℝ) := integral_congr (by
        rw [uIcc_of_le h0]
        intro s hs
        simp [f,ramp,max_eq_right (sub_nonpos.mpr (hs.2.trans hu))])
      _ = 0 := by simp
  have high (u : ℝ) (hr : r ≤ u) (hu : u ≤ t) :
      (∫ s in u..t, f s) = ramp (Real.sqrt a) r t - ramp (Real.sqrt a) r u := by
    unfold ramp
    rw [max_eq_left (sub_nonneg.mpr (hr.trans hu)), max_eq_left (sub_nonneg.mpr hr)]
    refine integral_eq_sub_of_hasDerivAt (f := fun s => Real.sqrt a * (s-r)^2)
      (fun s hs => ?_) (cf.intervalIntegrable u t)
    rw [uIcc_of_le hu] at hs
    have h := sub_nonneg.mpr (hr.trans hs.1)
    have hd := (((hasDerivAt_id' s).sub_const r).pow 2).const_mul (Real.sqrt a)
    convert hd using 1
    simp [f,ramp,max_eq_left h,Real.sqrt_mul ha]
    ring
  change (∫ s in (0:ℝ)..t, f s) = _
  rcases le_total r 0 with hr | hr
  · exact high 0 hr ht
  rcases le_total t r with hr' | hr'
  · simp [low t ht hr', ramp, max_eq_right (sub_nonpos.mpr hr'),
      max_eq_right (neg_nonpos.mpr hr)]
  rw [← integral_add_adjacent_intervals (cf.intervalIntegrable 0 r)
    (cf.intervalIntegrable r t), low r hr le_rfl, high r le_rfl hr']
  simp [ramp,max_eq_right (neg_nonpos.mpr hr)]


lemma monotone_step {x y : ℝ → ℝ} {T t : ℝ}
    (cx : ContinuousOn x (Icc 0 T)) (cy : ContinuousOn y (Icc 0 T))
    (le : ∀ s ∈ Icc 0 T, x s ≤ y s) (ht : t ∈ Icc 0 T) :
    step x t ≤ step y t := by
  have sub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  refine intervalIntegral.integral_mono_on ht.1 ?_ ?_ (fun s hs =>
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le s (sub hs))) (by norm_num))
  · exact ContinuousOn.intervalIntegrable (by rw [uIcc_of_le ht.1]; exact continuousOn_const.mul (cx.mono sub).sqrt)
  · exact ContinuousOn.intervalIntegrable (by rw [uIcc_of_le ht.1]; exact continuousOn_const.mul (cy.mono sub).sqrt)

lemma initial {x : ℝ → ℝ} {T c d : ℝ} (hc : c ∈ Icc 0 T) (hd : 0 < d)
    (cx : ContinuousOn x (Icc 0 T)) (hx : ∀ t ∈ Icc 0 c, x t = 0)
    (hp : ∀ t ∈ Ioc c T, 0 < x t) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ t ∈ Icc 0 T,
      ramp a (c+d) t ≤ x t ∧ x t ≤ ramp b (c-d) t := by
  have lower : ∃ a : ℝ, 0 < a ∧ ∀ t ∈ Icc (c+d) T, a ≤ x t := by
    by_cases h : c+d ≤ T
    · obtain ⟨u,hu,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr h)
        (cx.mono (Icc_subset_Icc_left (by linarith [hc.1] : 0 ≤ c+d)))
      exact ⟨x u,hp u ⟨by linarith [hu.1],hu.2⟩,fun t ht => hm ht⟩
    · exact ⟨1,one_pos,fun t ht => (h (ht.1.trans ht.2)).elim⟩
  obtain ⟨m, hm, hl⟩ := lower
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn cx
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM c hc)
  refine ⟨m/(1+T^2),(M+1)/d^2, by positivity,by positivity,fun t ht => ?_⟩
  unfold ramp
  constructor
  · rcases le_total t (c+d) with h|h
    · rw [max_eq_right (sub_nonpos.mpr h), zero_pow (by decide), mul_zero]
      rcases le_or_gt t c with h|h
      · exact (hx t ⟨ht.1,h⟩).ge
      · exact (hp t ⟨h,ht.2⟩).le
    rw [max_eq_left (sub_nonneg.mpr h)]
    apply le_trans _ (hl t ⟨h,ht.2⟩)
    apply le_trans (mul_le_mul_of_nonneg_left
      (show (t-(c+d))^2 ≤ 1+T^2 by nlinarith [hc.1, ht.2]) (by positivity : 0 ≤ m/(1+T^2)))
    exact le_of_eq (div_mul_cancel₀ m (by positivity))
  · rcases le_or_gt t c with h|h
    · rw [hx t ⟨ht.1,h⟩]
      positivity
    rw [max_eq_left (by linarith : 0 ≤ t-(c-d))]
    have up : x t ≤ M := (le_abs_self _).trans (by simpa using hM t ht)
    calc
      _ ≤ M+1 := by linarith
      _ = (M+1)/d^2*d^2 := (div_mul_cancel₀ _ (by positivity)).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)


theorem certificate (x : ℕ → ℝ → ℝ) (T : ℝ) (hT : 0 ≤ T)
    (cx : ContinuousOn (x 0) (Icc 0 T)) (hn : ∀ t ∈ Icc 0 T, 0 ≤ x 0 t)
    (recurrence : ∀ k t, t ∈ Icc 0 T →
      x (k+1) t = ∫ s in (0:ℝ)..t, 2 * Real.sqrt (x k s)) :
    ((∀ t ∈ Icc 0 T, x 0 t = 0) → ∀ k t, t ∈ Icc 0 T → x k t = 0) ∧
    ((∃ t ∈ Icc 0 T, x 0 t ≠ 0) →
      ∃ c ∈ Icc 0 T, (0 < x 0 0 → c = 0) ∧
      (x 0 0 = 0 → IsGreatest {d ∈ Icc 0 T | ∀ t ∈ Icc 0 d, x 0 t = 0} c) ∧
      TendstoUniformlyOn x (fun t => (max (t-c) 0)^2) atTop (Icc 0 T)) := by
  constructor
  · intro zero k
    induction k with
    | zero => exact zero
    | succ k ih =>
      intro t ht
      have eq : EqOn (fun s => 2 * Real.sqrt (x k s)) (fun _ => 0) (uIcc 0 t) := by
        rw [uIcc_of_le ht.1]
        intro s hs
        simp [ih s ⟨hs.1,hs.2.trans ht.2⟩]
      rw [recurrence k t ht, intervalIntegral.integral_congr eq]
      simp
  intro nz
  obtain ⟨c,hc,h0,hg,hz,hp⟩ := Delay.delay (x 0) T hT cx hn nz
  refine ⟨c,hc,h0,hg,Squeeze.squeeze x T c ?_⟩
  have cont (k : ℕ) : ContinuousOn (x k) (Icc 0 T) := by
    induction k with
    | zero => exact cx
    | succ k ih =>
      have cf : ContinuousOn (fun s => 2 * Real.sqrt (x k s)) (Icc 0 T) :=
        continuousOn_const.mul ih.sqrt
      have cs : ContinuousOn (step (x k)) (Icc 0 T) := by
        rw [← uIcc_of_le hT]
        exact intervalIntegral.continuousOn_primitive_interval (by
          rw [uIcc_of_le hT]; exact cf.integrableOn_Icc)
      exact cs.congr (recurrence k)
  intro d hd
  obtain ⟨a,b,ha,hb,hi⟩ := initial hc hd (cont 1)
    (fun t ht => (recurrence 0 t ⟨ht.1,ht.2.trans hc.2⟩).trans (hz t ht))
    (fun t ht => by rw [recurrence 0 t ⟨hc.1.trans ht.1.le,ht.2⟩]; exact hp t ht)
  have bounds (n : ℕ) : ∀ t ∈ Icc 0 T,
      ramp (scale a n) (c+d) t ≤ x (n+1) t ∧ x (n+1) t ≤ ramp (scale b n) (c-d) t := by
    induction n with
    | zero => simpa [scale] using hi
    | succ n ih =>
      intro t ht
      rw [show x (n+1+1) t = step (x (n+1)) t from recurrence (n+1) t ht,
        next_scale ha, next_scale hb]
      constructor
      · have h := monotone_step (cr _ _).continuousOn (cont (n+1))
          (fun s hs => (ih s hs).1) ht
        rw [formula _ _ _ (by unfold scale; positivity) ht.1] at h
        have z : ramp (Real.sqrt (scale a n)) (c+d) 0 = 0 := by
          unfold ramp
          rw [max_eq_right (by linarith [hc.1] : 0-(c+d) ≤ 0)]
          ring
        rwa [z,sub_zero] at h
      · have h := monotone_step (cont (n+1)) (cr _ _).continuousOn
          (fun s hs => (ih s hs).2) ht
        rw [formula _ _ _ (by unfold scale; positivity) ht.1] at h
        exact h.trans (sub_le_self _ (by unfold ramp; positivity))
  refine ⟨scale a, scale b, scales ha, scales hb, fun n t ht => ?_⟩
  simpa only [ramp, show t-(c+d) = t-c-d by ring,
    show t-(c-d) = t-c+d by ring] using bounds n t ht

end

end Arche.Lessons.Astra.ClaimsDevAnaContractPicardOneFuture1.Comparison
