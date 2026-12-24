import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Arche.Lessons.PlaneFlows.Defs

/-! The integral `∫ x'(t) / (x(t) - w) dt` along an arc in the plane `ℂ`, and branches of the
logarithm. These facts are used in the certificates of `ana.plane-flows.transversal.proof` and
`ana.plane-flows.inside.proof`. -/

open Set Filter Topology Metric Complex
namespace Arche.Lessons.PlaneFlows.Shared

/-- `x` is an arc on `[a, b]` with the continuous derivative `v`. -/
structure Arc (x v : ℝ → ℂ) (a b : ℝ) : Prop where
  le : a ≤ b
  cont : ContinuousOn v (Icc a b)
  deriv : ∀ t ∈ Icc a b, HasDerivWithinAt x (v t) (Icc a b) t

/-- The integral for the winding number. -/
noncomputable def arcInt (x v : ℝ → ℂ) (a b : ℝ) (w : ℂ) : ℂ := ∫ t in a..b, v t / (x t - w)

variable {x v : ℝ → ℂ} {a b : ℝ} {w : ℂ}

lemma Arc.continuousOn (h : Arc x v a b) : ContinuousOn x (Icc a b) :=
  fun t ht => (h.deriv t ht).continuousWithinAt

lemma Arc.isCompact (h : Arc x v a b) : IsCompact (x '' Icc a b) :=
  isCompact_Icc.image_of_continuousOn h.continuousOn

lemma Arc.integrand (h : Arc x v a b) (hw : w ∉ x '' Icc a b) :
    ContinuousOn (fun t => v t / (x t - w)) (Icc a b) :=
  h.cont.div (h.continuousOn.sub continuousOn_const)
    fun t ht e => hw ⟨t, ht, sub_eq_zero.1 e⟩

/-- If the arc, seen from `w`, stays in the domain of a branch of the logarithm, the integral is
the difference of the values of this branch. -/
lemma Arc.primitive (h : Arc x v a b) {c : ℂ} (hc : c ≠ 0)
    (hs : ∀ t ∈ Icc a b, c * (x t - w) ∈ slitPlane) :
    arcInt x v a b w = log (c * (x b - w)) - log (c * (x a - w)) := by
  have hw : w ∉ x '' Icc a b := by
    rintro ⟨t, ht, e⟩
    have := hs t ht
    simp [e] at this
  have d (t) (ht : t ∈ Icc a b) :
      HasDerivWithinAt (fun t => log (c * (x t - w))) (v t / (x t - w)) (Icc a b) t := by
    have d1 : HasDerivWithinAt (fun t => c * (x t - w)) (c * v t) (Icc a b) t :=
      ((h.deriv t ht).sub_const w).const_mul c
    have := d1.clog_real (hs t ht)
    rwa [mul_div_mul_left _ _ hc] at this
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h.le
    (fun t ht => (d t ht).continuousWithinAt)
    (fun t ht => (d t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    ((h.integrand hw).intervalIntegrable_of_Icc h.le)

/-- The exponential of the integral. -/
lemma Arc.exp (h : Arc x v a b) (hw : w ∉ x '' Icc a b) :
    Complex.exp (arcInt x v a b w) = (x b - w) / (x a - w) := by
  let G := IccExtend h.le ((Icc a b).domRestrict fun t => v t / (x t - w))
  have cG : Continuous G := (continuousOn_iff_continuous_domRestrict.1 (h.integrand hw)).Icc_extend'
  have eG : EqOn G (fun t => v t / (x t - w)) (Icc a b) := fun t ht => IccExtend_of_mem _ _ ht
  let F := fun t => Complex.exp (-∫ s in a..t, G s) * (x t - w)
  have dF (t) (ht : t ∈ Icc a b) : HasDerivWithinAt F 0 (Icc a b) t := by
    have i := (intervalIntegral.integral_hasDerivAt_right (cG.intervalIntegrable a t)
      (cG.stronglyMeasurableAtFilter _ _) cG.continuousAt).hasDerivWithinAt (s := Icc a b)
    have := i.neg.cexp.mul ((h.deriv t ht).sub_const w)
    have n : x t - w ≠ 0 := fun e => hw ⟨t, ht, sub_eq_zero.1 e⟩
    convert this using 1
    rw [eG ht]
    field_simp
    ring
  have key : F b = F a := constant_of_derivWithin_zero
    (fun t ht => (dF t ht).differentiableWithinAt)
    (fun t ht => (dF t (Ico_subset_Icc_self ht)).derivWithin
      (uniqueDiffOn_Icc (ht.1.trans_lt ht.2) t (Ico_subset_Icc_self ht))) b ⟨h.le, le_rfl⟩
  have ei : (∫ s in a..b, G s) = arcInt x v a b w :=
    intervalIntegral.integral_congr (by rw [uIcc_of_le h.le]; exact eG)
  simp only [F, ei, intervalIntegral.integral_same, Complex.exp_zero, one_mul,
    Complex.exp_neg, inv_one] at key
  have n : x a - w ≠ 0 := fun e => hw ⟨a, ⟨le_rfl, h.le⟩, sub_eq_zero.1 e⟩
  rw [eq_div_iff n, ← key]
  field_simp [Complex.exp_ne_zero]

/-- The integral is continuous in `w` outside the arc. -/
lemma Arc.continuousAt (h : Arc x v a b) (hw : w ∉ x '' Icc a b) :
    ContinuousAt (arcInt x v a b) w := by
  obtain ⟨ρ, hρ, hb⟩ := Metric.isOpen_iff.1 h.isCompact.isClosed.isOpen_compl w hw
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn h.cont
  have far {z : ℂ} (hz : z ∈ ball w (ρ/2)) {t : ℝ} (ht : t ∈ Icc a b) : ρ/2 ≤ ‖x t - z‖ := by
    have : ρ ≤ dist (x t) w := by
      by_contra! hl
      exact hb hl (mem_image_of_mem x ht)
    have t1 := dist_triangle (x t) z w
    rw [Metric.mem_ball] at hz
    rw [← dist_eq_norm]; linarith
  have nb : ball w (ρ/2) ∈ 𝓝 w := ball_mem_nhds _ (by linarith)
  have sub : uIoc a b ⊆ Icc a b := by rw [uIoc_of_le h.le]; exact Ioc_subset_Icc_self
  have off {z : ℂ} (hz : z ∈ ball w (ρ/2)) : z ∉ x '' Icc a b :=
    fun ⟨t, ht, e⟩ => by have := far hz ht; rw [e, sub_self, norm_zero] at this; linarith
  refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ => C / (ρ/2))
    ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [nb] with z hz
    exact ((h.integrand (off hz)).mono sub).aestronglyMeasurable measurableSet_uIoc
  · filter_upwards [nb] with z hz
    refine Eventually.of_forall fun t ht => ?_
    rw [norm_div]
    have := hC t (sub ht)
    gcongr
    · exact (norm_nonneg _).trans this
    · exact far hz (sub ht)
  · refine Eventually.of_forall fun t ht => ?_
    have n : x t - w ≠ 0 := fun e => hw ⟨t, sub ht, sub_eq_zero.1 e⟩
    have c : ContinuousAt (fun z => x t - z) w := by fun_prop
    exact (continuousAt_const (y := v t)).div c n

lemma log_div_of_re {u v : ℂ} (hu : 0 < u.re) (hv : 0 < v.re) : log (u / v) = log u - log v := by
  have a := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (.inl hu))
  have b := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (.inl hv))
  have hp := Real.pi_pos
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv
  have n : v.arg ≠ Real.pi := by linarith [b.2]
  rw [div_eq_mul_inv, sub_eq_add_neg, ← log_inv v n, log_mul_eq_add_log_iff hu0 (inv_ne_zero hv0),
    arg_inv, ite_eq_right n]
  constructor <;> linarith [a.1, a.2, b.1, b.2]

/-- The two branches with the cut upwards and downwards differ by `π i` on the right and by
`-π i` on the left. -/
lemma log_right {z : ℂ} (hz : 0 < z.re) : log (I * z) - log (-I * z) = Real.pi * I := by
  have a := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (.inl hz))
  have hp := Real.pi_pos
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  rw [(log_mul_eq_add_log_iff I_ne_zero hz0).2, (log_mul_eq_add_log_iff (neg_ne_zero.2 I_ne_zero)
    hz0).2, log_I, log_neg_I]
  · ring
  · rw [arg_neg_I]; constructor <;> linarith [a.1, a.2]
  · rw [arg_I]; constructor <;> linarith [a.1, a.2]

lemma log_left {z : ℂ} (hz : z.re < 0) : log (I * z) - log (-I * z) = -(Real.pi * I) := by
  have := log_right (z := -z) (by simpa using hz)
  rw [mul_neg, neg_mul_neg] at this
  rw [neg_mul, ← this]; ring

lemma mem_slit_up {z : ℂ} (h : z.re = 0 → z.im < 0) : I * z ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  by_cases h0 : z.re = 0
  · left; simpa using h h0
  · right; simpa using h0

lemma mem_slit_down {z : ℂ} (h : z.re = 0 → 0 < z.im) : -I * z ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  by_cases h0 : z.re = 0
  · left; simpa using h h0
  · right; simpa using h0

/-- A continuous function with values in the integers is constant on a connected set. -/
lemma const_of_int {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S)
    {N : X → ℂ} (hN : ContinuousOn N S) (hi : ∀ w ∈ S, ∃ n : ℤ, N w = n) {p q : X} (hp : p ∈ S)
    (hq : q ∈ S) : N p = N q := by
  have d : IsDiscrete (range ((↑) : ℤ → ℂ)) :=
    Complex.isClosedEmbedding_intCast.isEmbedding.isDiscrete_range
  exact hS.constant_of_mapsTo d hN (fun w hw => (hi w hw).imp fun _ e => e.symm) hp hq

lemma int_of_exp {z : ℂ} (h : Complex.exp z = 1) : ∃ n : ℤ, z / (2 * Real.pi * I) = n := by
  obtain ⟨n, e⟩ := Complex.exp_eq_one_iff.1 h
  exact ⟨n, by rw [e, mul_div_assoc, div_self Complex.two_pi_I_ne_zero, mul_one]⟩

/-- A function that decreases whenever it has the value `B` does not get above `B`. -/
lemma barrier {g g' : ℝ → ℝ} {T B : ℝ}
    (hg : ∀ t ∈ Icc 0 T, HasDerivWithinAt g (g' t) (Icc 0 T) t) (h0 : g 0 ≤ B)
    (h : ∀ t ∈ Icc 0 T, g t = B → g' t < 0) : ∀ t ∈ Icc 0 T, g t ≤ B :=
  image_le_of_deriv_right_lt_deriv_boundary' (B := fun _ => B) (B' := fun _ => 0)
    (fun t ht => (hg t ht).continuousWithinAt)
    (fun t ht => (hg t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht)) h0 continuousOn_const
    (fun _ _ => hasDerivWithinAt_const _ _ _) (fun t ht => h t (Ico_subset_Icc_self ht))

end Arche.Lessons.PlaneFlows.Shared
