import Arche.Lessons.Astra.NtOscillation3.Zeta
import Arche.Lessons.Astra.NtOscillation3.Transform
import Arche.Lessons.Astra.NtOscillation3.Taylor

namespace Arche.Lessons.Astra.NtOscillation3.Zeros

noncomputable section
open Complex Set Filter Topology MeasureTheory Shared

variable {K : ℝ}

lemma measurableG (K : ℝ) : Measurable (g K) := by
  have m : Measurable M :=
    (measurable_of_countable (fun k : ℕ =>
      ∑ n ∈ Finset.range (k+1), (ArithmeticFunction.moebius n : ℝ))).comp
      (measurable_id.nat_floor)
  exact (measurable_const.mul Real.continuous_sqrt.measurable).sub m

lemma toRight {x : ℝ} (h : Conv (g K) x) {s : ℂ} (hs : x ≤ s.re) :
    Conv (g K) s := by
  refine Integrable.mono' (Integrable.norm h) ?_ ?_
  · have := measurableG K
    unfold kernel; fun_prop
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have yp : 0 < y := one_pos.trans hy
  simp only [kernel,norm_mul,norm_cpow_eq_rpow_re_of_pos yp,sub_re,neg_re,ofReal_re,one_re]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
    (le_of_lt hy) (by linarith)) (norm_nonneg _)

/-- The numerator is holomorphic even at the pole of zeta. -/
def left (K : ℝ) (s : ℂ) :=
  (K - (s - 1/2) * G (g K) s) * Zeta.D s
def right (s : ℂ) := (s - 1/2)*(s-1)

lemma identity {a : ℝ} (ha : 1/2 ≤ a)
    (hc : ∀ s : ℂ, a < s.re → Conv (g K) s) (s : ℂ) (hs : a < s.re) :
    left K s = right s := by
  let U := {w : ℂ | a < w.re}
  have al : AnalyticOnNhd ℂ (left K) U := by
    intro w hw
    exact (analyticAt_const.sub ((analyticAt_id.sub analyticAt_const).mul
      (Taylor.analytic hc w hw))).mul (Zeta.analytic (by change a < w.re at hw; linarith))
  have ar : AnalyticOnNhd ℂ right U := fun _ _ =>
    (analyticAt_id.sub analyticAt_const).mul (analyticAt_id.sub analyticAt_const)
  let b : ℂ := (↑(max a 1 + 1 : ℝ))
  have hb : a < b.re := by simp [b]; linarith [le_max_left a 1]
  have h1 : 1 < b.re := by simp [b]
  refine al.eqOn_of_preconnected_of_eventuallyEq ar (convex_halfSpace_re_gt a).isPreconnected
    (show b ∈ U from hb) ?_ hs
  filter_upwards [continuous_re.continuousAt.eventually (lt_mem_nhds h1)] with w hw
  have h : 1 < w.re := hw
  have w1 : w ≠ 1 := by rintro rfl; simp at h
  have wn : w ≠ 0 := by rintro rfl; norm_num at h
  have wh : w - 1/2 ≠ 0 := by
    rw [sub_ne_zero]; rintro rfl; norm_num at h
  have nz := riemannZeta_ne_zero_of_one_lt_re h
  rw [left,right,(Transform.initial K h).2,Zeta.D_eq (by linarith) w1,
    mul_sub,mul_div_cancel₀ _ wh,sub_sub_cancel]
  field_simp

def localValue (K : ℝ) (s : ℂ) :=
  (K - right s / Zeta.D s) / (s-1/2)

lemma reaches (K : ℝ) (hg : ∀ x ∈ Ioi (1:ℝ), 0 ≤ g K x) :
    ∀ s : ℂ, 1/2 < s.re → Conv (g K) s := by
  let S : Set ℝ := {x | 1/2 ≤ x ∧ ∀ s : ℂ, x < s.re → Conv (g K) s}
  have ne : S.Nonempty := ⟨1,by norm_num,fun _ hs => (Transform.initial K hs).1⟩
  let a := sInf S
  have ha : 1/2 ≤ a := le_csInf ne fun _ h => h.1
  have hc : ∀ s : ℂ, a < s.re → Conv (g K) s := by
    intro s hs
    obtain ⟨x,hx,lt⟩ := exists_lt_of_csInf_lt ne hs
    exact hx.2 s lt
  suffices a ≤ 1/2 from fun s hs => hc s (this.trans_lt hs)
  by_contra! e
  have nz := Zeta.nonzero (show 0 < a by linarith)
  have den : (a:ℂ)-1/2 ≠ 0 := sub_ne_zero.mpr (by
    intro h; have h' := congrArg re h; norm_num at h'; linarith)
  have hF : AnalyticAt ℂ (localValue K) (a:ℂ) := by
    have ar : AnalyticAt ℂ right (a:ℂ) :=
      (analyticAt_id.sub analyticAt_const).mul (analyticAt_id.sub analyticAt_const)
    exact (analyticAt_const.sub (ar.div (Zeta.analytic (by simpa using (show 0 < a by linarith))) nz)).div
      (analyticAt_id.sub analyticAt_const) den
  have nD := (Zeta.analytic (s := (a:ℂ)) (by simp; linarith)).continuousAt.eventually_ne nz
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (isOpen_analyticAt ℂ (localValue K) |>.mem_nhds hF) nD)
  let d := min (r/4) ((a-1/2)/2)
  have dp : 0 < d := lt_min (by linarith) (by linarith)
  have dr : d ≤ r/4 := min_le_left _ _
  have da : d ≤ (a-1/2)/2 := min_le_right _ _
  let b := a+d
  have ab : a < b := by unfold b; linarith
  have sub : Metric.ball (b:ℂ) (3*d) ⊆ Metric.ball (a:ℂ) r := by
    intro z hz
    have dist : dist (b:ℂ) a = d := by
      rw [dist_eq_norm,← ofReal_sub,norm_real,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr ab)]
      unfold b; ring
    exact Metric.mem_ball.mpr ((dist_triangle z (b:ℂ) (a:ℂ)).trans_lt (by
      rw [dist]; linarith [Metric.mem_ball.mp hz]))

  have eq : localValue K =ᶠ[𝓝 (b:ℂ)] G (g K) := by
    filter_upwards [Metric.ball_mem_nhds (b:ℂ) (show 0 < 3*d by positivity),
      (isOpen_lt continuous_const continuous_re).mem_nhds
        (show (b:ℂ) ∈ {z : ℂ | a < z.re} from ab)] with w hw h
    have hn : Zeta.D w ≠ 0 := (hb (sub hw)).2
    have wz : w - 1/2 ≠ 0 := sub_ne_zero.mpr (by
      change a < w.re at h; rintro rfl; norm_num at h; linarith)
    have val := identity (K := K) ha hc w h
    rw [localValue,← val,left,mul_div_cancel_right₀ _ hn,sub_sub_cancel,
      mul_div_cancel_left₀ _ wz]
  have conv := Taylor.extend hg ab (t := 2*d) (r := 3*d) (by linarith) (by linarith) hc eq
    (fun _ hw => (show AnalyticAt ℂ (localValue K) _ from (hb (sub hw)).1).differentiableAt.differentiableWithinAt)
  have below : b - 2*d ∈ S := ⟨by unfold b; linarith,fun _ hs => toRight conv hs.le⟩
  have z : a ≤ b-2*d := csInf_le ⟨1/2,fun _ h => h.1⟩ below
  unfold b at z; linarith

lemma comparison (hg : ∀ x ∈ Ioi (1:ℝ), 0 ≤ g K x) (s : ℂ) :
    ‖G (g K) s‖ ≤ ‖G (g K) s.re‖ := by
  have e : G (g K) s.re = ((∫ x in Ioi (1:ℝ), ‖kernel (g K) s x‖ : ℝ) : ℂ) := by
    rw [G,← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Taylor.norm_kernel _ _ hx,abs_of_nonneg (hg x hx),ofReal_mul,
      ofReal_cpow (by exact (one_pos.trans hx).le),ofReal_sub,ofReal_neg,ofReal_one,kernel]
  rw [e,norm_real,Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans (le_abs_self _)

lemma regular (hg : ∀ x ∈ Ioi (1:ℝ), 0 ≤ g K x) (s : ℂ) (hs : 1/2 < s.re) :
    left K s = right s := identity (a := 1/2) le_rfl (reaches K hg) s hs

lemma zeroLine (hg : ∀ x ∈ Ioi (1:ℝ), 0 ≤ g K x) {s : ℂ} (h : 0 < s.re)
    (h' : s.re < 1) (hz : riemannZeta s = 0) : s.re = 1/2 := by
  have exclude (w : ℂ) (hw : 1/2 < w.re) (hu : w.re < 1) (z : riemannZeta w = 0) : False := by
    have n : w ≠ 1 := by rintro rfl; simp at hu
    have d : w ≠ 1/2 := by rintro rfl; norm_num at hw
    have e := regular hg w hw
    rw [left,Zeta.D_eq (by linarith) n,z,mul_zero,mul_zero,right] at e
    exact (mul_ne_zero (sub_ne_zero.mpr d) (sub_ne_zero.mpr n)) e.symm
  rcases lt_trichotomy s.re (1/2) with a|a|a
  · exact (exclude (1-s) (by rw [sub_re,one_re]; linarith)
      (by rw [sub_re,one_re];linarith) (Zeta.reflect h h' hz)).elim
  · exact a
  exact (exclude s a h' hz).elim

lemma simple (hg : ∀ x ∈ Ioi (1:ℝ), 0 ≤ g K x) {s : ℂ} (h : 0 < s.re)
    (h' : s.re < 1) (hz : riemannZeta s = 0) : deriv riemannZeta s ≠ 0 := by
  intro he
  have line := zeroLine hg h h' hz
  have n : s ≠ 1 := by rintro rfl; simp at h'
  have dn : Zeta.D s = 0 := by rw [Zeta.D_eq h n,hz,mul_zero]
  have realnz : Zeta.D (1/2) ≠ 0 := by
    simpa using Zeta.nonzero (x := 1/2) (by norm_num)
  have half : s ≠ 1/2 := by rintro rfl; exact realnz dn
  have d : HasDerivAt Zeta.D 0 s := by
    have dz := (differentiableAt_riemannZeta n).hasDerivAt
    rw [he] at dz
    have dl := (((hasDerivAt_id' s).sub_const 1).mul (hasDerivAt_id' s)).mul dz
    simp only [hz,mul_zero,add_zero] at dl
    apply dl.congr_of_eventuallyEq
    filter_upwards [continuous_re.continuousAt.eventually (lt_mem_nhds h),
      eventually_ne_nhds n] with t ht tn
    exact Zeta.D_eq ht tn
  let v := fun t : ℝ => s + (t:ℂ)
  have approach : Tendsto v (𝓝[>] 0) (𝓝[≠] s) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · simpa [v] using ((continuous_ofReal.tendsto 0).const_add s).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ne := (mem_Ioi.mp ht).ne'
    simp [v,ne]
  have ds : Tendsto (fun t : ℝ => Zeta.D (v t) / t) (𝓝[>] 0) (𝓝 0) := by
    simpa [Function.comp_def,slope_def_field,dn,v] using d.tendsto_slope.comp approach

  have rc : Continuous right := by unfold right; fun_prop
  let w := fun t : ℝ => ((1/2+t : ℝ) : ℂ)
  have wt : Tendsto w (𝓝[>] 0) (𝓝 (1/2)) := by
    simpa [w] using (show Continuous w by unfold w; fun_prop).continuousWithinAt
      (x := 0) (s := Ioi 0) |>.tendsto
  have bd : IsBoundedUnder (· ≤ ·) (𝓝[>] (0:ℝ))
      ((‖·‖) ∘ (fun t : ℝ => (t:ℂ)*G (g K) (v t))) := by
    have lim := ((rc.tendsto _ |>.comp wt).div
      ((Zeta.analytic (s := 1/2) (by norm_num)).continuousAt.tendsto.comp wt) realnz).const_sub (K:ℂ)
    obtain ⟨C,hC⟩ := lim.norm.isBoundedUnder_le
    refine ⟨C, ?_⟩
    change ∀ᶠ (t : ℝ) in 𝓝[>] (0:ℝ), ‖(t:ℂ)*G (g K) (v t)‖ ≤ C
    filter_upwards [self_mem_nhdsWithin, show ∀ᶠ (t : ℝ) in 𝓝[>] (0:ℝ),
      ‖(K:ℂ) - right (w t) / Zeta.D (w t)‖ ≤ C from hC] with t ht bound
    have tp : 0 < t := ht
    have eq := regular hg (w t) (by simp [w,tp])
    have nz : Zeta.D (w t) ≠ 0 := Zeta.nonzero (by linarith : (0:ℝ) < 1/2+t)
    have ew : w t - 1/2 = (t:ℂ) := by simp [w]
    rw [← eq,left,mul_div_cancel_right₀ _ nz,sub_sub_cancel,ew] at bound
    apply le_trans _ bound
    rw [norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_left (by simpa [v,line,w] using comparison hg (v t)) (norm_nonneg _)

  have vt := approach.mono_right nhdsWithin_le_nhds
  have dt := (Zeta.analytic h).continuousAt.tendsto.comp vt
  rw [dn] at dt
  have z : Tendsto (fun t => right (v t)) (𝓝[>] 0) (𝓝 0) := by
    have l := (dt.const_mul (K:ℂ)).sub ((vt.sub_const (1/2)).mul (ds.zero_mul_isBoundedUnder_le bd))
    simp only [mul_zero,sub_zero] at l
    apply l.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have tp : 0 < t := ht
    have nz : (t:ℂ) ≠ 0 := ofReal_ne_zero.mpr tp.ne'
    rw [← regular hg (v t) (by simp [v,line,tp]),left]
    simp only [Function.comp_apply]
    field_simp
  exact (mul_ne_zero (sub_ne_zero.mpr half) (sub_ne_zero.mpr n))
    (tendsto_nhds_unique ((rc.tendsto s).comp vt) z)

theorem certificate (bound : ∃ K x₀ : ℝ, ∀ x ≥ x₀, M x ≤ K * Real.sqrt x)
    (s : ℂ) (h : 0 < s.re) (hu : s.re < 1) (hz : riemannZeta s = 0) :
    s.re = 1/2 ∧ deriv riemannZeta s ≠ 0 := by
  obtain ⟨K,x₀,hK⟩ := bound
  obtain ⟨C,_,hg⟩ := Transform.enlarge K x₀ hK
  exact ⟨zeroLine hg h hu hz, simple hg h hu hz⟩

end
end Arche.Lessons.Astra.NtOscillation3.Zeros
