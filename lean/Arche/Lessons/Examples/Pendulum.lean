import Arche.Lessons.LinearOde.Sturm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

open Set Filter Topology Real
open Arche.Lessons.LinearOde.Sturm (Sol Adj comparison)
namespace Arche.Lessons.Examples.Pendulum
noncomputable section

/-- `θ` is twice differentiable, `θ'' = -sin θ`, and the pendulum is let go (with velocity 0) at the
angle `θ₀` between 0 and `π`. -/
structure LetGo (θ : ℝ → ℝ) (θ₀ : ℝ) : Prop where
  diff : Differentiable ℝ θ
  eqn : ∀ t, HasDerivAt (deriv θ) (-sin (θ t)) t
  start : θ 0 = θ₀
  rest : deriv θ 0 = 0
  pos : 0 < θ₀
  lt : θ₀ < π

/-- The energy. -/
def energy (θ : ℝ → ℝ) (t : ℝ) : ℝ := 1/2 * deriv θ t ^ 2 - cos (θ t)

variable {θ : ℝ → ℝ} {θ₀ : ℝ} (h : LetGo θ θ₀)
include h

lemma LetGo.der (t : ℝ) : HasDerivAt θ (deriv θ t) t := (h.diff t).hasDerivAt

lemma energy_deriv (t : ℝ) : HasDerivAt (energy θ) 0 t := by
  refine HasDerivAt.congr_deriv (f := energy θ)
    ((((h.eqn t).pow 2).const_mul (1/2)).sub (h.der t).cos) ?_
  push_cast; ring

lemma energy_eq (t : ℝ) : energy θ t = -cos θ₀ := by
  rw [is_const_of_deriv_eq_zero (fun x => (energy_deriv h x).differentiableAt)
    (fun x => (energy_deriv h x).deriv) t 0]
  simp [energy, h.start, h.rest]

lemma cos_le (t : ℝ) : cos θ₀ ≤ cos (θ t) := by
  have e := energy_eq h t
  unfold energy at e
  nlinarith [sq_nonneg (deriv θ t)]

/-- `|θ|` starts at `θ₀` and would pass a value between `θ₀` and `π`. -/
lemma bound (t : ℝ) : |θ t| ≤ θ₀ := by
  by_contra! hlt
  obtain ⟨u, hu, hu'⟩ := exists_between (lt_min hlt h.lt)
  have c : Continuous fun s => |θ s| := h.diff.continuous.abs
  have : u ∈ Icc |θ 0| |θ t| := by
    rw [h.start, abs_of_pos h.pos]
    exact ⟨hu.le, (hu'.trans_le (min_le_left _ _)).le⟩
  obtain ⟨s, hs⟩ := intermediate_value_univ 0 t c this
  have := cos_le h s
  rw [← cos_abs (θ s), show |θ s| = u from hs] at this
  exact this.not_gt (cos_lt_cos_of_nonneg_of_le_pi h.pos.le (hu'.trans_le (min_le_right _ _)).le hu)

omit h in
/-- The factor `Q`: `sin θ / θ`, and 1 for `θ = 0`. -/
lemma factor (x : ℝ) : sinc x * x = sin x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [sinc_of_ne_zero hx, div_mul_cancel₀ _ hx]

lemma linear : Sol univ 0 (fun t => sinc (θ t)) θ (deriv θ) := fun t _ =>
  ⟨(h.der t).hasDerivWithinAt, ((h.eqn t).congr_deriv (by simp [factor])).hasDerivWithinAt⟩

omit h in
lemma sine (c : ℝ) : Sol univ 0 (fun _ => 1) (fun t => sin (t-c)) (fun t => cos (t-c)) := fun t _ => by
  have d : HasDerivAt (fun t => t-c) 1 t := (hasDerivAt_id' t).sub_const c
  exact ⟨(d.sin.congr_deriv (by ring)).hasDerivWithinAt,
    (d.cos.congr_deriv (by simp)).hasDerivWithinAt⟩

/-- Comparison with `y'' + y = 0`. The exception `Q = 1` would give `sin θ = θ ≠ 0`. -/
lemma compare {a b : ℝ} (adj : Adj θ a b) (c : ℝ) : ∃ t ∈ Ioo a b, sin (t-c) = 0 := by
  rcases comparison ordConnected_univ (continuous_sinc.comp h.diff.continuous).continuousOn
    continuousOn_const (linear h) (sine c) (fun t _ => sinc_le_one _) (mem_univ a) (mem_univ b)
    adj with z | ⟨e, _⟩
  · exact z
  exfalso
  obtain ⟨m, hm⟩ := nonempty_Ioo.mpr adj.1
  have ne := adj.2.2.2 m hm
  have e : 1 = sinc (θ m) := e (Ioo_subset_Icc_self hm)
  have f := factor (θ m)
  rw [← e, one_mul] at f
  have := sin_lt (abs_pos.mpr ne)
  rcases abs_choice (θ m) with g | g <;> rw [g] at this
  · linarith
  · rw [sin_neg] at this; linarith

lemma neighbours {a b : ℝ} (adj : Adj θ a b) : π < b-a := by
  obtain ⟨t, ht, z⟩ := compare h adj a
  by_contra! le
  exact (sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2])).ne' z

/-- Between two zeros `θ` is not 0 throughout, by the energy. So there are neighbouring zeros. -/
lemma gap {s t : ℝ} (st : s < t) (hs : θ s = 0) (ht : θ t = 0) : π < t-s := by
  obtain ⟨m, hm, ne⟩ : ∃ m ∈ Ioo s t, θ m ≠ 0 := by
    by_contra! no
    obtain ⟨m, hm⟩ := nonempty_Ioo.mpr st
    have v : deriv θ m = 0 := by
      have : θ =ᶠ[𝓝 m] fun _ => 0 := eventually_of_mem (Ioo_mem_nhds hm.1 hm.2) no
      rw [this.deriv_eq, deriv_const]
    have e := energy_eq h m
    have := cos_lt_cos_of_nonneg_of_le_pi le_rfl h.lt.le h.pos
    simp [energy, v, no m hm] at e this
    linarith
  have closed : IsClosed {r | θ r = 0} := isClosed_eq h.diff.continuous continuous_const
  obtain ⟨a, ⟨⟨sa, am⟩, za⟩, ga⟩ := ((isCompact_Icc (a := s) (b := m)).inter_right
    closed).exists_isGreatest ⟨s, left_mem_Icc.mpr hm.1.le, hs⟩
  obtain ⟨b, ⟨⟨mb, bt⟩, zb⟩, gb⟩ := ((isCompact_Icc (a := m) (b := t)).inter_right
    closed).exists_isLeast ⟨t, right_mem_Icc.mpr hm.2.le, ht⟩
  have am' := am.lt_of_ne (by rintro rfl; exact ne za)
  have := neighbours h (a := a) (b := b) ⟨am'.trans_le mb, za, zb, fun r hr zr => by
    rcases le_total r m with l | l
    · exact hr.1.not_ge (ga ⟨⟨sa.trans hr.1.le, l⟩, zr⟩)
    · exact hr.2.not_ge (gb ⟨⟨l, hr.2.le.trans bt⟩, zr⟩)⟩
  linarith

/-! ### The period -/

lemma sin_nonneg {t : ℝ} (ht : 0 ≤ θ t) : 0 ≤ sin (θ t) :=
  sin_nonneg_of_nonneg_of_le_pi ht (((le_abs_self _).trans (bound h t)).trans h.lt.le)

/-- As long as `θ ≥ 0` the velocity does not grow. -/
lemma slower {b : ℝ} (hn : ∀ t ∈ Ioo 0 b, 0 ≤ θ t) : AntitoneOn (deriv θ) (Icc 0 b) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc ..)
    (fun t _ => (h.eqn t).continuousAt.continuousWithinAt)
    (fun t _ => (h.eqn t).differentiableAt.differentiableWithinAt) fun t ht => ?_
  rw [interior_Icc] at ht
  rw [(h.eqn t).deriv]
  linarith [sin_nonneg h (hn t ht)]

/-- The velocity is not 0 on a whole interval after the start. -/
lemma moves {b : ℝ} (hb : 0 < b) : ∃ t ∈ Ioo 0 b, deriv θ t ≠ 0 := by
  by_contra! no
  have z : ∀ t ∈ Ioo 0 b, sin (θ t) = 0 := fun t ht => by
    have : deriv θ =ᶠ[𝓝 t] fun _ => 0 := eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) no
    have := (h.eqn t).unique ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq this)
    linarith
  have c : ContinuousOn (fun t => sin (θ t)) (Icc 0 b) := (continuous_sin.comp h.diff.continuous).continuousOn
  have := Set.EqOn.of_subset_closure (g := fun _ => 0) z c continuousOn_const Ioo_subset_Icc_self
    (closure_Ioo hb.ne).ge (left_mem_Icc.mpr hb.le)
  simp only [h.start] at this
  exact (sin_pos_of_pos_of_lt_pi h.pos h.lt).ne' this

/-- The pendulum comes to the lowest point. -/
lemma falls : ∃ a, 0 < a ∧ θ a = 0 := by
  suffices ∃ t, 0 < t ∧ θ t ≤ 0 by
    obtain ⟨t, ht, le⟩ := this
    obtain ⟨a, ha, z⟩ := intermediate_value_Icc' ht.le h.diff.continuous.continuousOn
      (show (0:ℝ) ∈ Icc (θ t) (θ 0) from ⟨le, by rw [h.start]; exact h.pos.le⟩)
    refine ⟨a, ha.1.lt_of_ne ?_, z⟩
    rintro rfl
    exact h.pos.ne' (h.start.symm.trans z)
  by_contra! pos
  have slow (b : ℝ) := slower h (b := b) fun t ht => (pos t ht.1).le
  obtain ⟨s, hs, ne⟩ := moves h one_pos
  have neg : deriv θ s < 0 := lt_of_le_of_ne
    (h.rest ▸ slow 1 (left_mem_Icc.mpr zero_le_one) ⟨hs.1.le, hs.2.le⟩ hs.1.le) ne
  let r := s + θ s / (-deriv θ s)
  have sr : s < r := lt_add_of_pos_right _ (div_pos (pos s hs.1) (neg_pos.mpr neg))
  obtain ⟨m, hm, e⟩ := exists_deriv_eq_slope θ sr h.diff.continuous.continuousOn
    h.diff.differentiableOn
  have m0 := hs.1.trans hm.1
  have le : deriv θ m ≤ deriv θ s := slow m ⟨hs.1.le, hm.1.le⟩ (right_mem_Icc.mpr m0.le) hm.1.le
  rw [eq_div_iff (sub_pos.mpr sr).ne'] at e
  have : deriv θ s * (r-s) = -θ s := by simp only [r]; field_simp [neg.ne]; ring
  nlinarith [pos r (hs.1.trans sr), mul_le_mul_of_nonneg_right le (sub_pos.mpr sr).le]

/-- A solution is determined by angle and velocity at one time. -/
lemma unique {φ w : ℝ → ℝ} (dφ : ∀ t, HasDerivAt φ (w t) t) (dw : ∀ t, HasDerivAt w (-sin (φ t)) t)
    (a : ℝ) (e : φ a = θ a) (e' : w a = deriv θ a) (t : ℝ) : φ t = θ t := by
  let V : ℝ → ℝ × ℝ → ℝ × ℝ := fun _ x => (x.2, -sin x.1)
  have lip (t : ℝ) : LipschitzOnWith 1 (V t) univ := by
    refine (LipschitzWith.of_dist_le_mul fun x y => ?_).lipschitzOnWith
    rw [NNReal.coe_one, one_mul, Prod.dist_eq, Prod.dist_eq]
    refine max_le (le_max_right _ _) (le_trans ?_ (le_max_left _ _))
    have := abs_sin_sub_sin_le x.1 y.1
    rw [Real.dist_eq, Real.dist_eq, neg_sub_neg, abs_sub_comm]
    exact this
  have := ODE_solution_unique_univ (v := V) (s := fun _ => univ) (t₀ := a)
    (f := fun t => (φ t, w t)) (g := fun t => (θ t, deriv θ t)) lip
    (fun t => ⟨(dφ t).prodMk (dw t), mem_univ _⟩)
    (fun t => ⟨(h.der t).prodMk (h.eqn t), mem_univ _⟩) (Prod.ext e e')
  exact congrArg Prod.fst (congrFun this t)

lemma even (t : ℝ) : θ (-t) = θ t := by
  refine unique h (φ := fun t => θ (-t)) (w := fun t => -deriv θ (-t)) (fun t => ?_) (fun t => ?_) 0
    (by simp) (by simp [h.rest]) t
  · exact ((h.der (-t)).comp t (hasDerivAt_neg t)).congr_deriv (by ring)
  · exact ((h.eqn (-t)).comp t (hasDerivAt_neg t)).neg.congr_deriv (by ring)

lemma odd {a : ℝ} (z : θ a = 0) (t : ℝ) : -θ (2*a-t) = θ t := by
  have d (t : ℝ) : HasDerivAt (fun t => 2*a-t) (-1) t := (hasDerivAt_id' t).const_sub _
  refine unique h (φ := fun t => -θ (2*a-t)) (w := fun t => deriv θ (2*a-t)) (fun t => ?_)
    (fun t => ?_) a (by simp [two_mul, z]) (by simp [two_mul]) t
  · exact ((h.der (2*a-t)).comp t (d t)).neg.congr_deriv (by ring)
  · exact ((h.eqn (2*a-t)).comp t (d t)).congr_deriv (by rw [sin_neg]; ring)

lemma periodic {a : ℝ} (z : θ a = 0) : Function.Periodic θ (4*a) := by
  have anti (t : ℝ) : θ (t+2*a) = -θ t := by
    have := odd h z (-t)
    rw [even h, show 2*a - -t = t+2*a by ring] at this
    linarith
  intro t
  rw [show t+4*a = (t+2*a)+2*a by ring, anti, anti, neg_neg]

/-- A period contains two gaps between zeros. -/
lemma period_long {P : ℝ} (hP : 0 < P) (per : Function.Periodic θ P) : 2*π < P := by
  have vP : deriv θ P = 0 := by
    have : (fun t => θ (t+P)) = θ := funext per
    have d := deriv_comp_add_const θ P 0
    rw [this, h.rest, zero_add] at d
    exact d.symm
  obtain ⟨m, hm, neg⟩ : ∃ m ∈ Ioo 0 P, θ m < 0 := by
    by_contra! no
    have anti := slower h no
    obtain ⟨t, ht, ne⟩ := moves h hP
    have tI := Ioo_subset_Icc_self ht
    exact ne (le_antisymm (h.rest ▸ anti (left_mem_Icc.mpr hP.le) tI ht.1.le)
      (vP ▸ anti tI (right_mem_Icc.mpr hP.le) ht.2.le))
  have θP : θ P = θ₀ := by simpa [h.start] using per 0
  obtain ⟨a, ha, za⟩ := intermediate_value_Icc' hm.1.le h.diff.continuous.continuousOn
    (show (0:ℝ) ∈ Icc (θ m) (θ 0) from ⟨neg.le, by rw [h.start]; exact h.pos.le⟩)
  obtain ⟨b, hb, zb⟩ := intermediate_value_Icc hm.2.le h.diff.continuous.continuousOn
    (show (0:ℝ) ∈ Icc (θ m) (θ P) from ⟨neg.le, by rw [θP]; exact h.pos.le⟩)
  have am : a < m := ha.2.lt_of_ne (by rintro rfl; linarith)
  have bP : b ≠ P := by rintro rfl; linarith [h.pos]
  have g1 := gap h (am.trans_le hb.1) za zb
  have g2 := gap h (s := b) (t := a+P) (by linarith [ha.1, hb.2.lt_of_ne bP]) zb ((per a).trans za)
  linarith

/-- ana.ode.eg-pendulum. Energy, amplitude, comparison with `y'' + y = 0`, the distance of the
zeros, and the period. -/
theorem pendulum :
    (∀ t, HasDerivAt (energy θ) (deriv θ t * (-sin (θ t) + sin (θ t))) t) ∧
    (∀ t, energy θ t = -cos θ₀) ∧ (∀ t, cos θ₀ ≤ cos (θ t)) ∧ (∀ t, |θ t| ≤ θ₀) ∧
    (∀ t, HasDerivAt (deriv θ) (-((if θ t = 0 then 1 else sin (θ t) / θ t) * θ t)) t) ∧
    (∀ t, (if θ t = 0 then 1 else sin (θ t) / θ t) ≤ 1) ∧
    (∀ a b, Adj θ a b → ∀ c, ∃ t ∈ Ioo a b, sin (t-c) = 0) ∧
    (∀ s t, s < t → θ s = 0 → θ t = 0 → π < t-s) ∧
    (∃ P, 0 < P ∧ Function.Periodic θ P) ∧
    (∀ P, 0 < P → Function.Periodic θ P → 2*π < P) := by
  have q (t : ℝ) : (if θ t = 0 then 1 else sin (θ t) / θ t) = sinc (θ t) := rfl
  refine ⟨fun t => (energy_deriv h t).congr_deriv (by ring), energy_eq h, cos_le h, bound h,
    fun t => ?_, fun t => ?_, fun a b => compare h, fun s t => gap h, ?_, fun P => period_long h⟩
  · rw [q, factor]; exact h.eqn t
  · rw [q]; exact sinc_le_one _
  · obtain ⟨a, ha, z⟩ := falls h
    exact ⟨4*a, by linarith, periodic h z⟩

end
end Arche.Lessons.Examples.Pendulum
