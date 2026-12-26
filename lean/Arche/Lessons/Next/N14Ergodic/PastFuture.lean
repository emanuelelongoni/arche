import Arche.Lessons.Ergodic.GaussMap

/-! The two-sided form of Gauss's map: the map moves one digit of a continued fraction from the
future to the past, and it preserves the measure with the density `1/(ln 2 (1+xy)²)`. -/

open MeasureTheory Set Function
open scoped ENNReal

namespace Arche.Lessons.Next.N14Ergodic.PastFuture

open Arche.Lessons.Ergodic.GaussMap

/-- `S(x, y) = (1/x - a, 1/(a + y))` with `a = ⌊1/x⌋`. The set `X` consists of the irrational numbers
in `(0, 1)`. -/
noncomputable def S (p : ℝ × ℝ) : ℝ × ℝ := (1 / p.1 - ⌊1 / p.1⌋, 1 / (⌊1 / p.1⌋ + p.2))

lemma floor_digit {x : ℝ} (hx : x ∈ X) : ((⌊1 / x⌋ : ℤ) : ℝ) = digit x := by
  rw [one_div, digit, natCast_floor_eq_intCast_floor (inv_nonneg.2 hx.1.1.le)]

lemma S_eq {x : ℝ} (hx : x ∈ X) (y : ℝ) : S (x, y) = (G x, (y + digit x)⁻¹) := by
  simp only [S, floor_digit hx]
  rw [← floor_digit hx, G, one_div, one_div, add_comm]

/-- The inverse formulas: `a = ⌊1/y'⌋`, `x = 1/(a + x')`, `y = 1/y' - a`. -/
noncomputable def R (q : ℝ × ℝ) : ℝ × ℝ := (1 / (⌊1 / q.2⌋ + q.1), 1 / q.2 - ⌊1 / q.2⌋)

/-- The exchange of `x` and `y` turns `S` into `R`. -/
lemma R_swap (q : ℝ × ℝ) : R q = (S q.swap).swap := rfl

lemma R_eq {y : ℝ} (hy : y ∈ X) (x : ℝ) : R (x, y) = ((x + digit y)⁻¹, G y) := by
  have h := S_eq hy x
  exact congrArg Prod.swap h

lemma S_maps : MapsTo S (X ×ˢ X) (X ×ˢ X) := by
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  rw [S_eq hx]
  exact ⟨maps hx, (prepend hy _ (digitPos hx)).1⟩

lemma R_maps : MapsTo R (X ×ˢ X) (X ×ˢ X) := fun q hq => by
  have := S_maps (show q.swap ∈ X ×ˢ X from ⟨hq.2, hq.1⟩)
  exact ⟨this.2, this.1⟩

lemma R_S : LeftInvOn R S (X ×ˢ X) := by
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  have h := prepend hy _ (digitPos hx)
  rw [S_eq hx, R_eq h.1, h.2.1, h.2.2, ← unfoldG hx]

lemma S_R : RightInvOn R S (X ×ˢ X) := by
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  have h := prepend hx _ (digitPos hy)
  rw [R_eq hy, S_eq h.1, h.2.1, h.2.2, ← unfoldG hy]

/-- Step 1: `S` is a bijection of `X × X`. -/
lemma bijective : BijOn S (X ×ˢ X) (X ×ˢ X) := InvOn.bijOn ⟨R_S, S_R⟩ S_maps R_maps

/-- Step 1: the first digit of `x` becomes the first digit of `y`. -/
lemma digits {x y : ℝ} {a b : ℕ → ℕ} (hx : Expansion x a) (hy : Expansion y b) :
    Expansion (S (x, y)).1 (fun n => a (n + 1)) ∧
      Expansion (S (x, y)).2 (fun n => Nat.casesOn n (a 0) b) := by
  have mx : x ∈ X := by
    obtain ⟨t, rfl, h⟩ := hx
    exact (h 0).1
  rw [S_eq mx, (shift hx).1]
  refine ⟨(shift hx).2, ?_⟩
  obtain ⟨s, -, hs⟩ := hx
  obtain ⟨t, rfl, ht⟩ := hy
  refine ⟨fun n => Nat.casesOn n (t 0 + a 0)⁻¹ t, rfl, fun i => ?_⟩
  cases i with
  | zero => exact ⟨(prepend (ht 0).1 _ (hs 0).2.1).1, (hs 0).2.1, rfl⟩
  | succ i => exact ht i

/-! ### Step 2 -/

/-- The part of `X` where the first digit is `k`. -/
def strip (k : ℕ) : Set ℝ := {x | x ∈ X ∧ digit x = k}

lemma measurable_digit : Measurable digit := by unfold digit; fun_prop

lemma measurableSet_strip (k : ℕ) : MeasurableSet (strip k) :=
  mx.inter (measurable_digit (measurableSet_singleton k))

lemma strip_disjoint {i j : ℕ} (h : i ≠ j) : Disjoint (strip i) (strip j) :=
  disjoint_left.2 fun _ hi hj => h (hi.2.symm.trans hj.2)

lemma strip_union : ⋃ k, strip k = X := by
  ext x
  simp [strip]

lemma image_u {k : ℕ} (hk : 1 ≤ k) : (fun x : ℝ => x⁻¹ - k) '' strip k = X := by
  ext z
  constructor
  · rintro ⟨x, ⟨hx, rfl⟩, rfl⟩
    have := maps hx
    rwa [G, ← one_div, floor_digit hx, one_div] at this
  · intro hz
    have h := prepend hz k hk
    exact ⟨(z + k)⁻¹, ⟨h.1, h.2.1⟩, by simp⟩

lemma image_v {k : ℕ} (hk : 1 ≤ k) : (fun y : ℝ => (y + k)⁻¹) '' X = strip k := by
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    have h := prepend hy k hk
    exact ⟨h.1, h.2.1⟩
  · rintro ⟨hz, rfl⟩
    exact ⟨G z, maps hz, (unfoldG hz).symm⟩

/-- The substitution `x' = 1/x - k`. -/
lemma substitute_x {k : ℕ} (hk : 1 ≤ k) (H : ℝ → ℝ≥0∞) :
    ∫⁻ x in X, H x = ∫⁻ x in strip k, ENNReal.ofReal (1 / x ^ 2) * H (x⁻¹ - k) := by
  have d (x : ℝ) (hx : x ∈ strip k) :
      HasDerivWithinAt (fun x : ℝ => x⁻¹ - k) (-(x ^ 2)⁻¹) (strip k) x :=
    ((hasDerivAt_inv hx.1.1.1.ne').sub_const _).hasDerivWithinAt
  have inj : InjOn (fun x : ℝ => x⁻¹ - k) (strip k) := fun x _ y _ h => by
    simpa using h
  have h := lintegral_image_eq_lintegral_abs_deriv_mul (measurableSet_strip k) d inj H
  rw [image_u hk] at h
  rw [h]
  refine lintegral_congr fun x => ?_
  rw [abs_neg, abs_of_nonneg (by positivity), one_div]

/-- The substitution `y' = 1/(k + y)`. -/
lemma substitute_y {k : ℕ} (hk : 1 ≤ k) (H : ℝ → ℝ≥0∞) :
    ∫⁻ y in strip k, H y = ∫⁻ y in X, ENNReal.ofReal (1 / (k + y) ^ 2) * H ((y + k)⁻¹) := by
  have d (y : ℝ) (hy : y ∈ X) :
      HasDerivWithinAt (fun y : ℝ => (y + k)⁻¹) (-1 / (y + k) ^ 2) X y := by
    have : y + k ≠ 0 := (add_pos_of_pos_of_nonneg hy.1.1 k.cast_nonneg).ne'
    exact (((hasDerivAt_id' y).add_const _).fun_inv this).hasDerivWithinAt
  have inj : InjOn (fun y : ℝ => (y + k)⁻¹) X := fun x _ y _ h => by
    simpa using h
  have h := lintegral_image_eq_lintegral_abs_deriv_mul mx d inj H
  rw [image_v hk] at h
  rw [h]
  refine lintegral_congr fun y => ?_
  rw [neg_div, abs_neg, abs_of_nonneg (by positivity), add_comm (k : ℝ)]

/-- Both substitutions, one variable after the other. -/
lemma substitute {k : ℕ} (hk : 1 ≤ k) {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p in X ×ˢ strip k, f p = ∫⁻ p in strip k ×ˢ X,
      ENNReal.ofReal (1 / p.1 ^ 2) * (ENNReal.ofReal (1 / (k + p.2) ^ 2) *
        f (p.1⁻¹ - k, (p.2 + k)⁻¹)) := by
  rw [Measure.volume_eq_prod, setLIntegral_prod _ hf.aemeasurable,
    setLIntegral_prod _ (Measurable.aemeasurable (by fun_prop)), substitute_x hk]
  refine lintegral_congr fun x => ?_
  rw [substitute_y hk]
  exact (lintegral_const_mul _ (by fun_prop)).symm

/-- The density `1/(ln 2 (1+xy)²)`. -/
noncomputable def w (p : ℝ × ℝ) : ℝ := 1 / Real.log 2 * (1 / (1 + p.1 * p.2) ^ 2)

lemma measurable_w : Measurable w := by unfold w; fun_prop

/-- The measure `ν` on `X × X`. -/
noncomputable def ν : Measure (ℝ × ℝ) :=
  (volume.restrict (X ×ˢ X)).withDensity fun p => ENNReal.ofReal (w p)

lemma log_two_pos : 0 < Real.log 2 := Real.log_pos one_lt_two

/-- On the strip `1 + x'y' = (1+xy)/(x(a+y))`, so the derivatives cancel in the density. -/
lemma cancel {k : ℕ} {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    1 / x ^ 2 * (1 / (k + y) ^ 2 * w (x⁻¹ - k, (y + k)⁻¹)) = w (x, y) := by
  have hk : 0 < y + k := add_pos_of_pos_of_nonneg hy k.cast_nonneg
  have e : 1 + (x⁻¹ - k) * (y + k)⁻¹ = (1 + x * y) / (x * (k + y)) := by
    rw [add_comm (k : ℝ)]
    field_simp
    ring
  have : 0 < 1 + x * y := by positivity
  have := log_two_pos
  simp only [w, e]
  rw [add_comm (k : ℝ)]
  field_simp

lemma ν_apply {B : Set (ℝ × ℝ)} (hB : MeasurableSet B) :
    ν B = ∫⁻ p in X ×ˢ X, B.indicator (fun p => ENNReal.ofReal (w p)) p := by
  rw [ν, withDensity_apply _ hB, ← lintegral_indicator hB]

lemma measurable_S : Measurable S := by unfold S; fun_prop

/-- The strip with the digit `k`. -/
lemma on_strip {k : ℕ} {B : Set (ℝ × ℝ)} (hB : MeasurableSet B) :
    ∫⁻ p in X ×ˢ strip k, B.indicator (fun p => ENNReal.ofReal (w p)) p =
      ∫⁻ p in strip k ×ˢ X, (S ⁻¹' B).indicator (fun p => ENNReal.ofReal (w p)) p := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have : strip 0 = ∅ := eq_empty_of_forall_notMem fun x hx => by
      have := digitPos hx.1
      have := hx.2
      omega
    simp [this]
  rw [substitute hk (measurable_w.ennreal_ofReal.indicator hB)]
  refine setLIntegral_congr_fun ((measurableSet_strip k).prod mx) ?_
  rintro ⟨x, y⟩ ⟨⟨hx, rfl⟩, hy⟩
  have e : S (x, y) = (x⁻¹ - digit x, (y + digit x)⁻¹) := by
    rw [S_eq hx, G, ← one_div x, floor_digit hx]
  classical
  have i : (S ⁻¹' B).indicator (fun p => ENNReal.ofReal (w p)) (x, y) =
      if (x⁻¹ - (digit x : ℝ), (y + (digit x : ℝ))⁻¹) ∈ B then ENNReal.ofReal (w (x, y)) else 0 := by
    rw [indicator_apply, mem_preimage, e]
  simp only [i, indicator_apply]
  split_ifs
  · rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      cancel hx.1.1 hy.1.1]
  · simp

/-- Step 2: add over all strips. -/
lemma preserves_S : MeasurePreserving S ν ν := by
  refine ⟨measurable_S, ?_⟩
  ext B hB
  rw [Measure.map_apply measurable_S hB, ν_apply hB, ν_apply (measurable_S hB)]
  have e1 : X ×ˢ X = ⋃ k, X ×ˢ strip k := by rw [← prod_iUnion, strip_union]
  have e2 : X ×ˢ X = ⋃ k, strip k ×ˢ X := by rw [← iUnion_prod_const, strip_union]
  conv_rhs => rw [e1]
  conv_lhs => rw [e2]
  rw [lintegral_iUnion (fun k => mx.prod (measurableSet_strip k))
      (fun i j h => disjoint_left.2 fun p hi hj => disjoint_left.1 (strip_disjoint h) hi.2 hj.2),
    lintegral_iUnion (fun k => (measurableSet_strip k).prod mx)
      (fun i j h => disjoint_left.2 fun p hi hj => disjoint_left.1 (strip_disjoint h) hi.1 hj.1)]
  exact tsum_congr fun k => (on_strip hB).symm

lemma ν_support : ν (X ×ˢ X)ᶜ = 0 := by
  rw [ν_apply (mx.prod mx).compl, setLIntegral_congr_fun (g := fun _ => 0) (mx.prod mx)
    fun p hp => indicator_of_notMem (notMem_compl_iff.2 hp) _, lintegral_zero]

lemma measurable_R : Measurable R := by unfold R; fun_prop

/-- Step 2: a Borel set and its image have the same weight. -/
lemma image_weight {B : Set (ℝ × ℝ)} (hB : MeasurableSet B) (hX : B ⊆ X ×ˢ X) :
    MeasurableSet (S '' B) ∧ ν (S '' B) = ν B := by
  have e : S '' B = R ⁻¹' B ∩ X ×ˢ X := by
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨by rw [mem_preimage, R_S (hX hp)]; exact hp, S_maps (hX hp)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨R q, h1, S_R h2⟩
  have m : MeasurableSet (S '' B) := e ▸ (measurable_R hB).inter (mx.prod mx)
  refine ⟨m, ?_⟩
  rw [← preserves_S.measure_preimage m.nullMeasurableSet]
  refine measure_congr ?_
  filter_upwards [ae_iff.2 ν_support] with p hp
  exact ⟨fun ⟨q, hq, h⟩ => bijective.injOn (hX hq) hp h ▸ hq, fun h => ⟨p, h, rfl⟩⟩

/-! ### Step 3 -/

lemma continuous_inner {x : ℝ} (hx : 0 < x) :
    ContinuousOn (fun y : ℝ => 1 / (1 + x * y) ^ 2) (Icc 0 1) := by
  have h : ContinuousOn (fun y : ℝ => (1 + x * y) ^ 2) (Icc 0 1) := by fun_prop
  refine ContinuousOn.div continuousOn_const h fun y hy => pow_ne_zero 2 ?_
  have := mul_nonneg hx.le hy.1
  exact (by linarith : 0 < 1 + x * y).ne'

/-- `∫₀¹ dy/(1+xy)² = [y/(1+xy)]₀¹ = 1/(1+x)`. -/
lemma inner_integral {x : ℝ} (hx : 0 < x) : ∫ y in (0 : ℝ)..1, 1 / (1 + x * y) ^ 2 = 1 / (1 + x) := by
  have pos (y : ℝ) (hy : y ∈ uIcc (0 : ℝ) 1) : 0 < 1 + x * y := by
    rw [uIcc_of_le zero_le_one] at hy
    have := mul_nonneg hx.le hy.1
    linarith
  have d (y : ℝ) (hy : y ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt (fun y => y / (1 + x * y)) (1 / (1 + x * y) ^ 2) y := by
    have h := (hasDerivAt_id' y).fun_div (((hasDerivAt_id' y).const_mul x).const_add 1) (pos y hy).ne'
    refine h.congr_deriv ?_
    congr 1
    ring
  have c : ContinuousOn (fun y : ℝ => 1 / (1 + x * y) ^ 2) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact continuous_inner hx
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d c.intervalIntegrable]
  simp

lemma X_ae : X =ᵐ[volume] Ioc (0 : ℝ) 1 := by
  filter_upwards [irr] with x hx
  exact ⟨fun h => ⟨h.1.1, h.1.2.le⟩, fun h => ⟨⟨h.1, lt_of_le_of_ne h.2 hx.ne_one⟩, hx⟩⟩

lemma inner {x : ℝ} (hx : x ∈ X) : ∫⁻ y in X, ENNReal.ofReal (w (x, y)) = ENNReal.ofReal (ρ x) := by
  have c : IntegrableOn (fun y : ℝ => w (x, y)) (Ioc 0 1) := by
    have h : ContinuousOn (fun y : ℝ => w (x, y)) (Icc 0 1) := by
      unfold w
      exact (continuous_inner hx.1.1).const_mul (1 / Real.log 2)
    exact h.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have n : ∀ y, 0 ≤ w (x, y) := fun y => by
    have := log_two_pos
    unfold w
    positivity
  rw [setLIntegral_congr X_ae, ← ofReal_integral_eq_lintegral_ofReal c (Filter.Eventually.of_forall n),
    ← intervalIntegral.integral_of_le zero_le_one]
  simp only [w]
  rw [intervalIntegral.integral_const_mul, inner_integral hx.1.1, ρ]
  congr 1
  ring

/-- Step 3: the weight of `A × X`. -/
lemma cylinder_weight {A : Set ℝ} (hA : MeasurableSet A) (hX : A ⊆ X) : ν (A ×ˢ X) = gamma A := by
  rw [ν, withDensity_apply _ (hA.prod mx), Measure.restrict_restrict (hA.prod mx),
    inter_eq_self_of_subset_left (prod_mono hX le_rfl), Measure.volume_eq_prod,
    setLIntegral_prod _ measurable_w.ennreal_ofReal.aemeasurable,
    setLIntegral_congr_fun hA fun x hx => inner (hX hx), gamma, withDensity_apply _ hA, lam,
    Measure.restrict_restrict hA, inter_eq_self_of_subset_left hX]

lemma gamma_formula {A : Set ℝ} (hA : MeasurableSet A) (hX : A ⊆ X) :
    gamma A = ENNReal.ofReal (1 / Real.log 2 * ∫ x in A, 1 / (1 + x)) := by
  have l := log_two_pos
  have pos {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : 0 < 1 + x := by linarith [hx.1]
  have i : IntegrableOn (fun x : ℝ => ρ x) A := by
    refine (ContinuousOn.integrableOn_Icc (a := 0) (b := 1) ?_).mono_set
      (hX.trans fun x hx => ⟨hx.1.1.le, hx.1.2.le⟩)
    exact (continuousOn_const.div (by fun_prop) fun x hx => (pos hx).ne').div_const _
  have n : 0 ≤ᵐ[volume.restrict A] fun x => ρ x := by
    filter_upwards [ae_restrict_mem hA] with x hx
    have := (hX hx).1.1
    change 0 ≤ ρ x
    unfold ρ
    positivity
  rw [gamma, withDensity_apply _ hA, lam, Measure.restrict_restrict hA,
    inter_eq_self_of_subset_left hX, ← ofReal_integral_eq_lintegral_ofReal i n]
  simp only [ρ]
  rw [integral_div]
  congr 1
  ring

lemma gamma_inter {A : Set ℝ} : gamma A = gamma (A ∩ X) := by
  refine measure_congr ?_
  filter_upwards [support] with x hx
  exact ⟨fun h => ⟨h, hx⟩, fun h => h.1⟩

/-- Step 3: `S⁻¹(A × X) = G⁻¹(A) × X` on `X × X`, so Gauss's map preserves its measure. -/
lemma gauss_preserves : MeasurePreserving G gamma gamma := by
  refine ⟨mg, ?_⟩
  ext A hA
  rw [Measure.map_apply mg hA, gamma_inter, gamma_inter (A := A),
    ← cylinder_weight ((mg hA).inter mx) inter_subset_right,
    ← cylinder_weight (hA.inter mx) inter_subset_right,
    ← preserves_S.measure_preimage ((hA.inter mx).prod mx).nullMeasurableSet]
  refine measure_congr ?_
  filter_upwards [ae_iff.2 ν_support] with p hp
  have m := S_maps hp
  have e : (S p).1 = G p.1 := congrArg Prod.fst (S_eq hp.1 p.2)
  refine ⟨fun h => ⟨⟨?_, m.1⟩, m.2⟩, fun h => ⟨⟨?_, hp.1⟩, hp.2⟩⟩
  · rw [e]; exact h.1.1
  · rw [mem_preimage, ← e]; exact h.1.1

/-- `ana.orbit-means.past-and-future.proof`. Let `X` be the set of the irrational numbers in `(0,1)`
and `S(x, y) = (1/x - a, 1/(a+y))` with `a = ⌊1/x⌋`.
(a) `S` is a bijection of `X × X`, and it moves the first digit of `x` in front of the digits of `y`
(every number of `X` has digits).
(b) `S` preserves `ν`, the measure on `X × X` with the density `1/(ln 2 (1+xy)²)`, and `ν(X × X) = 1`.
(c) `ν(A × X) = (1/ln 2) ∫_A dx/(1+x)` for a Borel set `A ⊆ X`, and Gauss's map preserves the measure
`gamma` given by the right side. -/
theorem past_and_future :
    (BijOn S (X ×ˢ X) (X ×ˢ X) ∧ (∀ x ∈ X, ∃ a, Expansion x a) ∧
      ∀ x y a b, Expansion x a → Expansion y b → Expansion (S (x, y)).1 (fun n => a (n + 1)) ∧
        Expansion (S (x, y)).2 (fun n => Nat.casesOn n (a 0) b)) ∧
    ((∀ B, MeasurableSet B → B ⊆ X ×ˢ X →
        ν B = ∫⁻ p in B, ENNReal.ofReal (1 / Real.log 2 * (1 / (1 + p.1 * p.2) ^ 2))) ∧
      ν (X ×ˢ X)ᶜ = 0 ∧ MeasurePreserving S ν ν ∧
      (∀ B, MeasurableSet B → B ⊆ X ×ˢ X → ν (S '' B) = ν B) ∧ ν (X ×ˢ X) = 1) ∧
    (∀ A, MeasurableSet A → A ⊆ X →
      ν (A ×ˢ X) = ENNReal.ofReal (1 / Real.log 2 * ∫ x in A, 1 / (1 + x)) ∧
      gamma A = ENNReal.ofReal (1 / Real.log 2 * ∫ x in A, 1 / (1 + x))) ∧
    gamma Xᶜ = 0 ∧ (∀ x, G x = 1 / x - ⌊1 / x⌋) ∧ MeasurePreserving G gamma gamma := by
  refine ⟨⟨bijective, fun x hx => ⟨_, canonical hx⟩, fun _ _ _ _ => digits⟩,
    ⟨fun B hB hX => ?_, ν_support, preserves_S, fun B hB hX => (image_weight hB hX).2, ?_⟩,
    fun A hA hX => ⟨(cylinder_weight hA hX).trans (gamma_formula hA hX), gamma_formula hA hX⟩,
    ae_iff.1 support, fun x => by rw [G, one_div], gauss_preserves⟩
  · rw [ν, withDensity_apply _ hB, Measure.restrict_restrict hB, inter_eq_self_of_subset_left hX]
    rfl
  · rw [cylinder_weight mx le_rfl]
    exact (mem_ae_iff_prob_eq_one mx).1 support

end Arche.Lessons.Next.N14Ergodic.PastFuture
