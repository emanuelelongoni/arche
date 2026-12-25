import Arche.Lessons.Derivatives.Sign

set_option autoImplicit false

open Set Filter Topology

namespace Arche.Developments.UnderYourFeet.Claim11

/-!
Certificate for the claim `m11` of `dev.ana.deriv.sign.under-your-feet`, stated in the problem
"The shortest time".
-/

/-- A journey of the car that takes the time `T`: the speed `v` is continuous, 0 at the start and at
the end, and has at every moment between them a slope `a t` of size at most 1; the way `w` has the
slope `v` and goes from 0 to 1. At the start and at the end the slope of `w` is taken from inside. -/
structure Journey (T : ℝ) (v a w : ℝ → ℝ) : Prop where
  time : 0 ≤ T
  cont : ContinuousOn v (Icc 0 T)
  slope : ∀ t ∈ Ioo 0 T, HasDerivAt v (a t) t
  size : ∀ t ∈ Ioo 0 T, |a t| ≤ 1
  rest : v 0 = 0
  rest' : v T = 0
  way : ∀ t ∈ Icc 0 T, HasDerivWithinAt w (v t) (Icc 0 T) t
  start : w 0 = 0
  finish : w T = 1

variable {T : ℝ} {v a w : ℝ → ℝ}

/-- A function whose slope is nowhere negative does not fall. -/
theorem grow {F D : ℝ → ℝ} (hc : ContinuousOn F (Icc 0 T))
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt F (D t) t) (pos : ∀ t ∈ Ioo 0 T, 0 ≤ D t) :
    MonotoneOn F (Icc 0 T) := by
  refine (Arche.Lessons.Derivatives.Sign.sign ordConnected_Icc hc ?_).2.1.1 ?_ <;>
    rw [interior_Icc]
  · exact fun t ht => (hd t ht).differentiableAt
  · exact fun t ht => (hd t ht).deriv.symm ▸ pos t ht

/-- The same journey backwards. -/
theorem Journey.back (J : Journey T v a w) :
    Journey T (fun t => v (T - t)) (fun t => -a (T - t)) (fun t => 1 - w (T - t)) := by
  have flip (t : ℝ) (ht : t ∈ Icc 0 T) : T - t ∈ Icc 0 T := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have flip' (t : ℝ) (ht : t ∈ Ioo 0 T) : T - t ∈ Ioo 0 T := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine ⟨J.time, J.cont.comp (by fun_prop) flip, fun t ht => ?_, fun t ht => ?_, by simp [J.rest'],
    by simp [J.rest], fun t ht => ?_, by simp [J.finish], by simp [J.start]⟩
  · simpa [Function.comp_def] using
      (J.slope _ (flip' t ht)).comp t ((hasDerivAt_id' t).const_sub T)
  · rw [abs_neg]
    exact J.size _ (flip' t ht)
  · simpa using ((J.way _ (flip t ht)).comp t
      ((hasDerivAt_id' t).const_sub T).hasDerivWithinAt flip).const_sub 1

/-- After the time `t` the speed is at most `t`. -/
theorem Journey.speed (J : Journey T v a w) : ∀ t ∈ Icc 0 T, v t ≤ t := by
  intro t ht
  have m := grow (F := fun t => t - v t) (continuousOn_id.sub J.cont)
    (fun t ht => (hasDerivAt_id' t).sub (J.slope t ht))
    (fun t ht => sub_nonneg.2 (abs_le.1 (J.size t ht)).2) (left_mem_Icc.2 J.time) ht ht.1
  simp only [J.rest] at m
  linarith

/-- The slope of `t²/2 - w` is `t - v`. -/
theorem Journey.gap (J : Journey T v a w) : ∀ t ∈ Icc 0 T,
    HasDerivWithinAt (fun t => t ^ 2 / 2 - w t) (t - v t) (Icc 0 T) t := by
  intro t ht
  have sq : HasDerivAt (fun t : ℝ => t ^ 2 / 2) t t := by
    convert (hasDerivAt_pow 2 t).div_const 2 using 1
    norm_num
  exact sq.hasDerivWithinAt.sub (J.way t ht)

/-- `t²/2 - w` does not fall. -/
theorem Journey.mono (J : Journey T v a w) : MonotoneOn (fun t => t ^ 2 / 2 - w t) (Icc 0 T) :=
  grow (fun t ht => (J.gap t ht).continuousWithinAt)
    (fun t ht => (J.gap t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    (fun t ht => sub_nonneg.2 (J.speed t (Ioo_subset_Icc_self ht)))

/-- After the time `t` the way is at most `t²/2`. -/
theorem Journey.far (J : Journey T v a w) : ∀ t ∈ Icc 0 T, w t ≤ t ^ 2 / 2 := by
  intro t ht
  have m := J.mono (left_mem_Icc.2 J.time) ht ht.1
  simp only [J.start] at m
  linarith

/-- If the bound for the way is exact at an inner moment `p`, the speed was `t` all the time until
then, and the slope of the speed at `p` is 1. -/
theorem Journey.exact (J : Journey T v a w) {p : ℝ} (hp : p ∈ Ioo 0 T) (h : w p = p ^ 2 / 2) :
    (∀ t ∈ Icc 0 p, v t = t) ∧ a p = 1 := by
  have sub : Icc 0 p ⊆ Icc 0 T := Icc_subset_Icc_right hp.2.le
  have zero : ∀ t ∈ Icc 0 p, t ^ 2 / 2 - w t = 0 := by
    intro t ht
    have m := J.mono (sub ht) (Ioo_subset_Icc_self hp) ht.2
    simp only [h, sub_self] at m
    linarith [J.far t (sub ht)]
  have full : ∀ t ∈ Icc 0 p, v t = t := by
    intro t ht
    have u := uniqueDiffOn_Icc hp.1 t ht
    have e := u.eq_deriv _ ((J.gap t (sub ht)).mono sub)
      ((hasDerivWithinAt_const t (Icc 0 p) (0 : ℝ)).congr zero (zero t ht))
    linarith
  have r := right_mem_Icc.2 hp.1.le
  exact ⟨full, (uniqueDiffOn_Icc hp.1 p r).eq_deriv _ (J.slope p hp).hasDerivWithinAt
    ((hasDerivAt_id' p).hasDerivWithinAt.congr full (full p r))⟩

/-- For every `T > 2` there is a journey: the speed is `√(T²/4 + δ²) - √((t - T/2)² + δ²)`, a hill
with a round top, for a small `δ`, divided by the way that it makes. -/
theorem slower (hT : 2 < T) : ∃ v a w : ℝ → ℝ, Journey T v a w := by
  obtain ⟨δ, hδ, small⟩ : ∃ δ : ℝ, 0 < δ ∧ 1 + δ * T ≤ T ^ 2 / 4 :=
    ⟨(T ^ 2 / 4 - 1) / T, div_pos (by nlinarith) (by linarith), by
      rw [div_mul_cancel₀ _ (by linarith)]; linarith⟩
  have T0 : 0 < T := by linarith
  let r : ℝ → ℝ := fun t => √((t - T / 2) ^ 2 + δ ^ 2)
  let V : ℝ → ℝ := fun t => √((T / 2) ^ 2 + δ ^ 2) - r t
  have rpos (t : ℝ) : 0 < (t - T / 2) ^ 2 + δ ^ 2 := by positivity
  have cV : Continuous V := by unfold V r; fun_prop
  have dV (t : ℝ) : HasDerivAt V (-((t - T / 2) / r t)) t := by
    have h := ((((hasDerivAt_id' t).sub_const (T / 2)).pow 2).add_const (δ ^ 2)).sqrt (rpos t).ne'
    convert h.const_sub (√((T / 2) ^ 2 + δ ^ 2)) using 1
    simp only [r]
    norm_num
    field_simp
  have aV (t : ℝ) : |-((t - T / 2) / r t)| ≤ 1 := by
    have : 0 < r t := Real.sqrt_pos.2 (rpos t)
    rw [abs_neg, abs_div, abs_of_pos this, div_le_one this]
    exact Real.abs_le_sqrt (by linarith [sq_nonneg δ])
  -- the way is at least 1
  let W : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, V s
  have dW (t : ℝ) : HasDerivAt W (V t) t := cV.integral_hasStrictDerivAt 0 t |>.hasDerivAt
  have low (t : ℝ) : T / 2 - |t - T / 2| - δ ≤ V t := by
    have h1 : T / 2 ≤ √((T / 2) ^ 2 + δ ^ 2) := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg δ])
    have h2 : r t ≤ |t - T / 2| + δ := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      nlinarith [sq_abs (t - T / 2), mul_nonneg (abs_nonneg (t - T / 2)) hδ.le]
    simp only [V]
    linarith
  have big : 1 ≤ W T := by
    have A : T ^ 2 / 8 - δ * (T / 2) ≤ ∫ s in (0 : ℝ)..(T / 2), V s := by
      have e : ∫ s in (0 : ℝ)..(T / 2), (s - δ) = T ^ 2 / 8 - δ * (T / 2) := by
        rw [intervalIntegral.integral_sub (by simp) (by simp), integral_id]
        simp
        ring
      rw [← e]
      refine intervalIntegral.integral_mono_on (by linarith)
        ((by fun_prop : Continuous fun s : ℝ => s - δ).intervalIntegrable _ _)
        (cV.intervalIntegrable _ _) fun s hs => ?_
      have := low s
      rw [abs_of_nonpos (by linarith [hs.2])] at this
      linarith
    have B : T ^ 2 / 8 - δ * (T / 2) ≤ ∫ s in (T / 2)..T, V s := by
      have e : ∫ s in (T / 2)..T, (T - δ - s) = T ^ 2 / 8 - δ * (T / 2) := by
        rw [intervalIntegral.integral_sub (by simp) (by simp), integral_id]
        simp
        ring
      rw [← e]
      refine intervalIntegral.integral_mono_on (by linarith)
        ((by fun_prop : Continuous fun s : ℝ => T - δ - s).intervalIntegrable _ _)
        (cV.intervalIntegrable _ _) fun s hs => ?_
      have := low s
      rw [abs_of_nonneg (by linarith [hs.1])] at this
      linarith
    have C : W T = (∫ s in (0 : ℝ)..(T / 2), V s) + ∫ s in (T / 2)..T, V s :=
      (intervalIntegral.integral_add_adjacent_intervals (cV.intervalIntegrable _ _)
        (cV.intervalIntegrable _ _)).symm
    linarith
  have WT : 0 < W T := by linarith
  refine ⟨fun t => V t / W T, fun t => -((t - T / 2) / r t) / W T, fun t => W t / W T, T0.le,
    (cV.div_const _).continuousOn, fun t _ => (dV t).div_const _, fun t _ => ?_, ?_, ?_,
    fun t _ => ((dW t).div_const _).hasDerivWithinAt, by simp [W], div_self WT.ne'⟩
  · rw [abs_div, abs_of_pos WT]
    exact (div_le_one WT).2 ((aV t).trans big)
  · simp [V, r]
  · simp only [V, r]
    rw [show T - T / 2 = T / 2 by ring, sub_self, zero_div]

/-- The claim `m11`. -/
theorem certificate :
    (∀ (T : ℝ) (v a w : ℝ → ℝ), Journey T v a w →
      -- the speed and the way after the time `t`
      (∀ t ∈ Icc 0 T, v t ≤ t) ∧ (∀ t ∈ Icc 0 T, w t ≤ t ^ 2 / 2) ∧
      -- the way that is left when the time `t` is left
      (∀ t ∈ Icc 0 T, 1 - w (T - t) ≤ t ^ 2 / 2) ∧
      -- the bound for the time, and it is not reached
      2 ≤ T ∧ T ≠ 2) ∧
    -- every longer time is possible
    (∀ T : ℝ, 2 < T → ∃ v a w : ℝ → ℝ, Journey T v a w) := by
  refine ⟨fun T v a w J => ?_, fun T hT => slower hT⟩
  have left := J.back.far
  have T0 := J.time
  have mid : T / 2 ∈ Icc 0 T := ⟨by linarith, by linarith⟩
  have h1 := J.far _ mid
  have h2 : 1 - w (T / 2) ≤ (T / 2) ^ 2 / 2 := by
    have := left _ mid
    rwa [show T - T / 2 = T / 2 by ring] at this
  refine ⟨J.speed, J.far, left, by nlinarith, ?_⟩
  rintro rfl
  -- in the middle both bounds are exact, so the slope of the speed there would be 1 and -1
  norm_num at h1 h2
  have half : w 1 = 1 / 2 := by linarith
  have one : (1 : ℝ) ∈ Ioo 0 2 := by norm_num
  have p := (J.exact one (by rw [half]; norm_num)).2
  have q := (J.back.exact one (by norm_num [half])).2
  norm_num at q
  linarith

end Arche.Developments.UnderYourFeet.Claim11
