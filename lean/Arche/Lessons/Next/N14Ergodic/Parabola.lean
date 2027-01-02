import Arche.Lessons.Next.N14Ergodic.Arcs
import Arche.Lessons.Next.N14Ergodic.Strangers
import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! The map `x ↦ 4x(1-x)` of the unit interval as the shadow of doubling, its weight and its shares. -/

open MeasureTheory Set Function Filter Real
open scoped Topology ENNReal unitInterval

namespace Arche.Lessons.Next.N14Ergodic.Parabola

open Stretching Arcs Strangers

/-- The step `x ↦ 4x(1-x)` of the unit interval. -/
def T (x : I) : I := ⟨4 * x * (1 - x), by
  have h0 := x.2.1; have h1 := x.2.2
  exact ⟨by nlinarith, by nlinarith [sq_nonneg (2 * (x : ℝ) - 1)]⟩⟩

/-- Doubling on the circle. -/
def D (θ : UnitAddCircle) : UnitAddCircle := 2 • θ

/-- The shadow `h(θ) = sin² πθ`. -/
noncomputable def h (θ : UnitAddCircle) : I := ⟨sin (π * rep θ) ^ 2, sq_nonneg _, sin_sq_le_one _⟩

lemma h_coe (t : ℝ) : (h (t : UnitAddCircle) : ℝ) = sin (π * t) ^ 2 := by
  have e : ((rep (t : UnitAddCircle) - t : ℝ) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_sub, coe_rep, sub_self]
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff 1).1 e
  have r : rep (t : UnitAddCircle) = t + n := by
    simp only [zsmul_eq_mul, mul_one] at hn
    linarith
  change sin (π * rep (t : UnitAddCircle)) ^ 2 = _
  rw [r, show π * (t + n) = π * t + n * π by ring, sin_add_int_mul_pi, mul_pow, ← zpow_natCast,
    ← zpow_mul, mul_comm n, zpow_mul]
  norm_num

lemma measurable_h : Measurable h :=
  (((measurable_const.mul measurable_rep).sin).pow_const 2).subtype_mk

lemma measurable_T : Measurable T := by
  unfold T
  exact Measurable.subtype_mk (by fun_prop)

/-- `h(2θ) = sin² 2πθ = 4 sin² πθ cos² πθ = T(h(θ))`. -/
lemma shadow (θ : UnitAddCircle) : h (D θ) = T (h θ) := by
  have e : D θ = ((2 * rep θ : ℝ) : UnitAddCircle) := by
    rw [two_mul, AddCircle.coe_add, coe_rep, D, two_nsmul]
  apply Subtype.ext
  rw [e, h_coe, show π * (2 * rep θ) = 2 * (π * rep θ) by ring, sin_two_mul]
  change _ = 4 * sin (π * rep θ) ^ 2 * (1 - sin (π * rep θ) ^ 2)
  rw [← cos_sq']
  ring

/-- The weight: `μ(B)` is the length of `h⁻¹(B)`. -/
noncomputable def μ : Measure I := Measure.map h volume

instance : IsProbabilityMeasure μ := ⟨by
  rw [μ, Measure.map_apply measurable_h MeasurableSet.univ, preimage_univ, measure_univ]⟩

lemma preserves_T : MeasurePreserving T μ μ := by
  refine ⟨measurable_T, ?_⟩
  ext B hB
  rw [Measure.map_apply measurable_T hB, μ, Measure.map_apply measurable_h (measurable_T hB),
    Measure.map_apply measurable_h hB, ← preimage_comp,
    show T ∘ h = h ∘ D from funext fun θ => (shadow θ).symm, preimage_comp]
  exact (preserves two_pos).measure_preimage (measurable_h hB).nullMeasurableSet

lemma ergodic_T : ZeroOne T μ := by
  intro B hB inv
  rw [μ, Measure.map_apply measurable_h hB]
  refine ergodic one_lt_two _ (measurable_h hB) ?_
  change D ⁻¹' (h ⁻¹' B) = h ⁻¹' B
  conv_rhs => rw [← inv]
  ext θ
  simp only [mem_preimage, shadow]

/-- The share of `[0, u]`. -/
noncomputable def F (u : ℝ) : ℝ := 2 / π * arcsin √u

/-- The condition `sin² πθ ≤ u` describes the arc `|θ| ≤ arcsin(√u)/π` around `0`. -/
lemma weight_Iic (u : I) : μ (Iic u) = ENNReal.ofReal (F u) := by
  have hs0 : 0 ≤ √(u : ℝ) := sqrt_nonneg _
  have hs1 : √(u : ℝ) ≤ 1 := by simpa using sqrt_le_sqrt u.2.2
  have hp := pi_pos
  have ha0 : 0 ≤ arcsin √(u : ℝ) := arcsin_nonneg.2 hs0
  have ha1 : arcsin √(u : ℝ) ≤ π / 2 := arcsin_le_pi_div_two _
  set a := arcsin √(u : ℝ) / π
  have ha2 : a ≤ 1 / 2 := by rw [div_le_iff₀ hp]; linarith
  have key (t : ℝ) (h1 : -(1 / 2) ≤ t) (h2 : t ≤ 1 / 2) : sin (π * t) ^ 2 ≤ u ↔ t ∈ Icc (-a) a := by
    have m : π * t ∈ Icc (-(π / 2)) (π / 2) := ⟨by nlinarith, by nlinarith⟩
    rw [Real.sq_le u.2.1, ← le_arcsin_iff_sin_le m ⟨by linarith, hs1⟩,
      ← arcsin_le_iff_le_sin ⟨by linarith, by linarith⟩ m, arcsin_neg, mem_Icc, ← neg_div,
      div_le_iff₀ hp, le_div_iff₀ hp, mul_comm t]
  rw [μ, Measure.map_apply measurable_h measurableSet_Iic,
    AddCircle.add_projection_respects_measure 1 (-(1 / 2)) (measurable_h measurableSet_Iic)]
  have e : (QuotientAddGroup.mk ⁻¹' (h ⁻¹' Iic u) ∩ Ioc (-(1 / 2) : ℝ) (-(1 / 2) + 1) : Set ℝ) =ᵐ[volume]
      Icc (-a) a := by
    filter_upwards [(countable_singleton (-(1 / 2) : ℝ)).ae_notMem volume] with t ht
    change (h (t : UnitAddCircle) ≤ u ∧ t ∈ Ioc (-(1 / 2) : ℝ) (-(1 / 2) + 1)) ↔ t ∈ Icc (-a) a
    rw [← Subtype.coe_le_coe, h_coe]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact (key t h2.le (by linarith)).1 h1
    · intro h1
      have h2 : -(1 / 2) ≤ t := by linarith [h1.1]
      have h3 : t ≤ 1 / 2 := by linarith [h1.2]
      exact ⟨(key t h2 h3).2 h1, lt_of_le_of_ne h2 (Ne.symm ht), by linarith⟩
  rw [measure_congr e, Real.volume_Icc, F]
  congr 1
  simp only [a]
  ring

/-- The density `1/(π √(x(1-x)))`. -/
noncomputable def ρ (x : ℝ) : ℝ := 1 / (π * √(x * (1 - x)))

lemma ρ_pos {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : 0 < ρ x := by
  have : 0 < x * (1 - x) := mul_pos hx.1 (by linarith [hx.2])
  have := pi_pos
  unfold ρ
  positivity

lemma ρ_nonneg (x : ℝ) : 0 ≤ ρ x := by
  have := pi_pos
  unfold ρ
  positivity

/-- The density is the derivative of the share of `[0, u]`. -/
lemma lintegral_ρ {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    ∫⁻ x in Ioc 0 u, ENNReal.ofReal (ρ x) = ENNReal.ofReal (F u) := by
  have cont : ContinuousOn F (Icc 0 u) := by unfold F; fun_prop
  have der (x : ℝ) (hx : x ∈ Ioo 0 u) : HasDerivAt F (ρ x) x := by
    have a : 0 < x := hx.1
    have b : 0 < 1 - x := by linarith [hx.2]
    have s1 : √x < 1 := by rw [sqrt_lt' one_pos]; linarith
    have s0 : 0 < √x := sqrt_pos.2 a
    have d := ((hasDerivAt_arcsin (by linarith) s1.ne).comp x (hasDerivAt_sqrt a.ne')).const_mul (2 / π)
    refine d.congr_deriv ?_
    have := pi_pos
    have : 0 < √(1 - x) := sqrt_pos.2 b
    rw [sq_sqrt a.le, ρ, sqrt_mul a.le]
    field_simp
  have int := intervalIntegral.integrableOn_deriv_of_nonneg cont der fun x _ => ρ_nonneg x
  rw [← ofReal_integral_eq_lintegral_ofReal int (Eventually.of_forall ρ_nonneg),
    ← intervalIntegral.integral_of_le h0, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h0 cont
      der ((intervalIntegrable_iff_integrableOn_Ioc_of_le h0).2 int)]
  simp [F]

lemma measurable_ρ : Measurable ρ := by unfold ρ; fun_prop

/-- The weight has the density `ρ`. -/
lemma density : μ = volume.withDensity fun x : I => ENNReal.ofReal (ρ x) := by
  refine Measure.ext_of_Iic _ _ fun u => ?_
  have e : (Subtype.val '' Iic u : Set ℝ) = Icc (0 : ℝ) u := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.2.1, hy⟩
    · rintro ⟨h0, h1⟩
      exact ⟨⟨x, h0, h1.trans u.2.2⟩, h1, rfl⟩
  rw [weight_Iic, withDensity_apply _ measurableSet_Iic, ← lintegral_ρ u.2.1 u.2.2,
    Measure.restrict_congr_set Ioc_ae_eq_Icc, ← e]
  exact (setLIntegral_subtype measurableSet_Icc (Iic u) fun x => ENNReal.ofReal (ρ x)).symm

lemma ends_null : ∀ᵐ x : I, x ≠ 0 ∧ x ≠ 1 := by
  have : (volume : Measure I) ({0, 1} : Set I) = 0 := (Set.toFinite _).measure_zero _
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 this] with x hx
  simpa [not_or] using hx

/-- The weight and length have the same sets of measure `0`. -/
lemma same_null (B : Set I) : μ B = 0 ↔ volume B = 0 := by
  have h1 : μ ≪ volume := by rw [density]; exact withDensity_absolutelyContinuous _ _
  have h2 : volume ≪ μ := by
    rw [density]
    refine withDensity_absolutelyContinuous' (measurable_ρ.comp measurable_subtypeVal).ennreal_ofReal.aemeasurable ?_
    filter_upwards [ends_null] with x hx
    exact (ENNReal.ofReal_pos.2 (ρ_pos ⟨lt_of_le_of_ne x.2.1 fun q => hx.1 (Subtype.ext q.symm),
      lt_of_le_of_ne x.2.2 fun q => hx.2 (Subtype.ext q)⟩)).ne'
  exact ⟨fun h => h2 h, fun h => h1 h⟩

/-- The interval from `a` to `b` inside the unit interval. -/
def J (a b : ℝ) : Set I := {x | (x : ℝ) ∈ Icc a b}

lemma measurableSet_J (a b : ℝ) : MeasurableSet (J a b) := measurable_subtypeVal measurableSet_Icc

lemma F_nonneg (u : ℝ) : 0 ≤ F u := by
  have := pi_pos
  have := arcsin_nonneg.2 (sqrt_nonneg u)
  unfold F
  positivity

lemma weight_J0 {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : μ.real (J 0 u) = F u := by
  have e : J 0 u = Iic ⟨u, h0, h1⟩ := by
    ext x
    exact ⟨fun h => h.2, fun h => ⟨x.2.1, h⟩⟩
  rw [e, Measure.real, weight_Iic, ENNReal.toReal_ofReal (F_nonneg _)]

lemma weight_J {a b : ℝ} (h0 : 0 ≤ a) (hab : a ≤ b) (h1 : b ≤ 1) : μ.real (J a b) = F b - F a := by
  have z : μ {(⟨a, h0, hab.trans h1⟩ : I)} = 0 := (same_null _).2 (measure_singleton _)
  have e : J a b =ᵐ[μ] (J 0 b \ J 0 a : Set I) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 z] with x hx
    change ((x : ℝ) ∈ Icc a b) ↔ ((x : ℝ) ∈ Icc 0 b ∧ ¬ (x : ℝ) ∈ Icc 0 a)
    constructor
    · intro h
      exact ⟨⟨x.2.1, h.2⟩, fun q => hx (Subtype.ext (le_antisymm q.2 h.1))⟩
    · rintro ⟨h, q⟩
      exact ⟨le_of_not_ge fun w => q ⟨x.2.1, w⟩, h.2⟩
  rw [measureReal_congr e, measureReal_sdiff (show J 0 a ⊆ J 0 b from fun x hx => ⟨hx.1, hx.2.trans hab⟩)
      (measurableSet_J 0 a),
    weight_J0 (h0.trans hab) h1, weight_J0 h0 (hab.trans h1)]

/-- Numbers: `F u ≥ r` and `F u < r` are statements on a sine. -/
lemma le_F {u r q : ℝ} (hr0 : 0 ≤ r) (hq : r * 3.141593 / 2 ≤ q) (hq1 : q ≤ 3.141592 / 2)
    (hs : sin q ≤ √u) (hu : √u ≤ 1) : r ≤ F u := by
  have p1 := pi_gt_d6
  have p2 := pi_lt_d6
  have hu0 := sqrt_nonneg u
  have h : r * π / 2 ≤ arcsin √u := by
    have m : r * π / 2 ≤ q := le_trans (by nlinarith) hq
    refine (le_arcsin_iff_sin_le ⟨by nlinarith, by linarith⟩ ⟨by linarith, hu⟩).2 (le_trans ?_ hs)
    exact sin_le_sin_of_le_of_le_pi_div_two (by nlinarith) (by linarith) m
  rw [F, div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  linarith

lemma F_lt {u r q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ r * 3.141592 / 2) (hr : r ≤ 1)
    (hs : √u < sin q) (hu : √u ≤ 1) : F u < r := by
  have p1 := pi_gt_d6
  have p2 := pi_lt_d6
  have hu0 := sqrt_nonneg u
  have hr0 : 0 ≤ r := by linarith
  have h : arcsin √u < r * π / 2 := by
    have m : q ≤ r * π / 2 := le_trans hq (by nlinarith)
    refine (arcsin_lt_iff_lt_sin ⟨by linarith, hu⟩ ⟨by nlinarith, by nlinarith⟩).2 (lt_of_lt_of_le hs ?_)
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by nlinarith) m
  rw [F, div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
  linarith

lemma F_tenth : F 0.1 ∈ Ico (0.2048 : ℝ) 0.2049 := by
  have hu : √(0.1 : ℝ) ≤ 1 := by simpa using sqrt_le_sqrt (show (_ : ℝ) ≤ 1 by norm_num)
  constructor
  · refine le_F (q := 0.3217) (by norm_num) (by norm_num) (by norm_num) ?_ hu
    refine (sin_lt_sub_cube_add_pow_five (by norm_num)).le.trans ?_
    apply le_sqrt_of_sq_le
    norm_num
  · refine F_lt (q := 0.3218) (by norm_num) (by norm_num) (by norm_num) ?_ hu
    refine lt_trans ?_ (sin_gt_sub_cube (by norm_num))
    rw [sqrt_lt' (by norm_num)]
    norm_num

lemma F_half : F 0.5 = 1 / 2 := by
  have e : √(0.5 : ℝ) = sin (π / 4) := by
    rw [sin_pi_div_four, sqrt_eq_iff_mul_self_eq (by norm_num) (by positivity)]
    have := mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    linarith
  have := pi_pos
  rw [F, e, arcsin_sin (by linarith) (by linarith)]
  field_simp
  norm_num

lemma F_two_fifths : F 0.4 ∈ Ioc (0.4359 : ℝ) 0.436 := by
  have hu : √(0.4 : ℝ) ≤ 1 := by simpa using sqrt_le_sqrt (show (_ : ℝ) ≤ 1 by norm_num)
  constructor
  · refine lt_of_lt_of_le (by norm_num) (le_F (r := 0.435901) (q := 0.684712) (by norm_num)
      (by norm_num) (by norm_num) ?_ hu)
    refine (sin_lt_sum_of_pos (n := 5) (by norm_num) (by decide)).le.trans ?_
    apply le_sqrt_of_sq_le
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · refine (F_lt (q := 0.68486) (by norm_num) (by norm_num) (by norm_num) ?_ hu).le
    refine lt_trans ?_ (sum_lt_sin_of_pos (n := 4) (by norm_num) (by decide) (by norm_num))
    rw [sqrt_lt' (by norm_num [Finset.sum_range_succ, Nat.factorial])]
    norm_num [Finset.sum_range_succ, Nat.factorial]

/-- The preimage of `[0, 0.1]` consists of two intervals. -/
lemma preimage_J : T ⁻¹' J 0 0.1 = J 0 ((1 - √0.9) / 2) ∪ J ((1 + √0.9) / 2) 1 := by
  ext x
  have x0 := x.2.1
  have x1 := x.2.2
  have t0 := (T x).2.1
  have hs := sq_sqrt (show (0 : ℝ) ≤ 0.9 by norm_num)
  have hs0 := sqrt_nonneg (0.9 : ℝ)
  have e : ((T x : I) : ℝ) = 4 * x * (1 - x) := rfl
  rw [e] at t0
  change ((T x : I) : ℝ) ∈ Icc 0 0.1 ↔ (x : ℝ) ∈ Icc 0 _ ∨ (x : ℝ) ∈ Icc _ 1
  simp only [mem_Icc, t0, x0, x1, true_and, and_true, e]
  constructor
  · intro h
    by_contra! q
    have := sq_lt_sq' (by linarith [q.1] : -√0.9 < 2 * (x : ℝ) - 1) (by linarith [q.2])
    nlinarith
  · rintro (h | h)
    · nlinarith [pow_le_pow_left₀ hs0 (show √0.9 ≤ 1 - 2 * (x : ℝ) by linarith) 2]
    · nlinarith [pow_le_pow_left₀ hs0 (show √0.9 ≤ 2 * (x : ℝ) - 1 by linarith) 2]

lemma length_J {a b : ℝ} (h0 : 0 ≤ a) (h1 : b ≤ 1) : volume (J a b) = ENNReal.ofReal (b - a) := by
  have e : (Subtype.val '' J a b : Set ℝ) = Icc a b := by
    ext x
    exact ⟨fun ⟨y, hy, q⟩ => q ▸ hy, fun h => ⟨⟨x, h0.trans h.1, h.2.trans h1⟩, h, rfl⟩⟩
  have := setLIntegral_subtype (μ := volume) (measurableSet_Icc (a := (0 : ℝ)) (b := 1)) (J a b) fun _ => 1
  rw [setLIntegral_one, setLIntegral_one, e, Real.volume_Icc] at this
  exact this

lemma root_bounds : √(0.9 : ℝ) ∈ Ioo (0.9486 : ℝ) 0.9487 :=
  ⟨lt_sqrt_of_sq_lt (by norm_num), by rw [sqrt_lt' (by norm_num)]; norm_num⟩

lemma length_preimage : volume (T ⁻¹' J 0 0.1) = ENNReal.ofReal (1 - √0.9) := by
  have r := root_bounds
  rw [preimage_J, measure_union (disjoint_left.2 fun x h1 h2 => ?_) (measurableSet_J _ _),
    length_J le_rfl (by linarith [r.1]), length_J (by linarith [r.1]) le_rfl,
    ← ENNReal.ofReal_add (by linarith [r.2]) (by linarith [r.2])]
  · congr 1; ring
  · linarith [h1.2, h2.1, r.1]

/-- The starting point `0.75`. -/
noncomputable def start : I := ⟨0.75, by norm_num, by norm_num⟩

lemma rests : T start = start := Subtype.ext (by simp only [T, start]; norm_num)

/-- `ana.orbit-means.eg-parabola`. For `T(x) = 4x(1-x)` on `[0,1]`, doubling `D` on the circle,
`h(θ) = sin² πθ` and the weight `μ(B) = |h⁻¹(B)|`:
the shadow relation; `T` preserves `μ` and is ergodic; the weight of `[0, u]`, the two numbers;
the density, which is positive on `(0,1)`; the same null sets as length; the shares of time for almost
every start in the sense of `μ` and of length; length is not kept, and the start `0.75` rests outside
of both intervals. -/
theorem parabola :
    (∀ θ, h (D θ) = T (h θ)) ∧ (∀ t : ℝ, (h (t : UnitAddCircle) : ℝ) = sin (π * t) ^ 2) ∧
    (∀ B, MeasurableSet B → μ B = volume (h ⁻¹' B)) ∧
    MeasurePreserving T μ μ ∧ ZeroOne T μ ∧
    (∀ u ∈ Icc (0 : ℝ) 1, μ.real (J 0 u) = 2 / π * arcsin √u) ∧
    μ.real (J 0 0.1) ∈ Ico (0.2048 : ℝ) 0.2049 ∧ μ.real (J 0.4 0.5) ∈ Ico (0.0640 : ℝ) 0.0641 ∧
    (μ = volume.withDensity fun x : I => ENNReal.ofReal (1 / (π * √((x : ℝ) * (1 - x))))) ∧
    (∀ x ∈ Ioo (0 : ℝ) 1, 0 < 1 / (π * √(x * (1 - x)))) ∧ (∀ B, μ B = 0 ↔ volume B = 0) ∧
    (∀ᵐ x ∂μ, Tendsto (fun n => share T (J 0 0.1) n x) atTop (𝓝 (μ.real (J 0 0.1))) ∧
      Tendsto (fun n => share T (J 0.4 0.5) n x) atTop (𝓝 (μ.real (J 0.4 0.5)))) ∧
    (∀ᵐ x : I, Tendsto (fun n => share T (J 0 0.1) n x) atTop (𝓝 (μ.real (J 0 0.1))) ∧
      Tendsto (fun n => share T (J 0.4 0.5) n x) atTop (𝓝 (μ.real (J 0.4 0.5)))) ∧
    (T ⁻¹' J 0 0.1 = J 0 ((1 - √0.9) / 2) ∪ J ((1 + √0.9) / 2) 1 ∧
      volume (T ⁻¹' J 0 0.1) = ENNReal.ofReal (1 - √0.9) ∧ 1 - √0.9 ∈ Ico (0.0513 : ℝ) 0.0514 ∧
      volume (J 0 0.1) = ENNReal.ofReal 0.1) ∧
    T start = start ∧ ∀ n, T^[n] start ∉ J 0 0.1 ∧ T^[n] start ∉ J 0.4 0.5 := by
  have sh : ∀ᵐ x ∂μ, Tendsto (fun n => share T (J 0 0.1) n x) atTop (𝓝 (μ.real (J 0 0.1))) ∧
      Tendsto (fun n => share T (J 0.4 0.5) n x) atTop (𝓝 (μ.real (J 0.4 0.5))) := by
    filter_upwards [share_tendsto preserves_T ergodic_T (measurableSet_J 0 0.1),
      share_tendsto preserves_T ergodic_T (measurableSet_J 0.4 0.5)] with x h1 h2 using ⟨h1, h2⟩
  have r : √(0.9 : ℝ) ∈ Ioc (0.9486 : ℝ) 0.9487 := ⟨root_bounds.1, root_bounds.2.le⟩
  refine ⟨shadow, h_coe, fun B hB => Measure.map_apply measurable_h hB, preserves_T, ergodic_T,
    fun u hu => weight_J0 hu.1 hu.2, ?_, ?_, density, fun x hx => ρ_pos hx, same_null, sh,
    ae_iff.2 ((same_null _).1 (ae_iff.1 sh)),
    ⟨preimage_J, length_preimage, ⟨by linarith [r.2], by linarith [r.1]⟩, ?_⟩, rests, fun n => ?_⟩
  · rw [weight_J0 (by norm_num) (by norm_num)]
    exact F_tenth
  · rw [weight_J (by norm_num) (by norm_num) (by norm_num), F_half]
    exact ⟨by linarith [F_two_fifths.2], by linarith [F_two_fifths.1]⟩
  · rw [length_J le_rfl (by norm_num), sub_zero]
  · rw [iterate_fixed rests]
    constructor <;> intro q <;> have := q.2 <;> simp only [start] at this <;> norm_num at this

end Arche.Lessons.Next.N14Ergodic.Parabola
