import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic
import Arche.Lessons.ContinuousFunctions.Intermediate
import Arche.Lessons.Derivatives.Sign

noncomputable section
namespace Arche.Lessons.InequalitiesTwo.WirtingerCalculus
open Real Set MeasureTheory Filter Topology

/-- The function `κ(x) = cot 2π(x - p)`. -/
def kap (p x : ℝ) : ℝ := cos (2 * π * (x - p)) / sin (2 * π * (x - p))

/-- The square `(w' - 2π w κ)²`. -/
def Q (p : ℝ) (w w' : ℝ → ℝ) (x : ℝ) : ℝ := (w' x - 2 * π * w x * kap p x) ^ 2

section Real

variable {u u' w w' : ℝ → ℝ} {p : ℝ}

/-- Step 1. Two equal values at half a period. -/
lemma equalValues (hu : Continuous u) (per : Function.Periodic u 1) :
    ∃ z, u z = u (z + 1 / 2) := by
  let d := fun x => u x - u (x + 1 / 2)
  have flip : d (1 / 2) = -d 0 := by
    have e : u (1 / 2 + 1 / 2) = u 0 := by
      rw [show (1 / 2 + 1 / 2 : ℝ) = 0 + 1 by norm_num, per 0]
    simp only [d, e, zero_add]
    ring
  have dc : Continuous d := by unfold d; fun_prop
  obtain ⟨z, -, hz⟩ := ContinuousFunctions.Intermediate.bisection
    (show (0 : ℝ) < 1 / 2 by norm_num) dc.continuousOn (c := 0) (by
      rw [flip, mem_uIcc]
      rcases le_total (d 0) 0 with h | h
      · exact .inl ⟨h, by linarith⟩
      · exact .inr ⟨by linarith, h⟩)
  exact ⟨z, sub_eq_zero.mp hz⟩

lemma sin_pos_on {x : ℝ} (hx : x ∈ Ioo p (p + 1 / 2)) : 0 < sin (2 * π * (x - p)) := by
  apply sin_pos_of_pos_of_lt_pi
  · have := hx.1; have := pi_pos; nlinarith
  · have := hx.2; have := pi_pos; nlinarith

/-- The sine is at least four times the distance to the nearer end. -/
lemma sin_large {x : ℝ} (hx : x ∈ Ioo p (p + 1 / 2)) :
    4 * min (x - p) (p + 1 / 2 - x) ≤ sin (2 * π * (x - p)) := by
  have pp := pi_pos
  have key {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 4) : 4 * t ≤ sin (2 * π * t) := by
    have := mul_le_sin (x := 2 * π * t) (by positivity) (by nlinarith)
    calc
      4 * t = 2 / π * (2 * π * t) := by field_simp; ring
      _ ≤ _ := this
  rcases le_total (x - p) (1 / 4) with h | h
  · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)).trans
      (key (by linarith [hx.1]) h)
  · have e : sin (2 * π * (x - p)) = sin (2 * π * (p + 1 / 2 - x)) := by
      rw [← sin_pi_sub]; congr 1; ring
    rw [e]
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)).trans
      (key (by linarith [hx.2]) (by linarith))

/-- `wκ` is bounded, because `w` vanishes at both ends and has a bounded derivative. -/
lemma bounded (hw : ∀ x, HasDerivAt w (w' x) x) (cw : Continuous w')
    (h0 : w p = 0) (h1 : w (p + 1 / 2) = 0) :
    ∃ B, 0 ≤ B ∧ ∀ x ∈ Ioo p (p + 1 / 2), |w x * kap p x| ≤ B := by
  obtain ⟨L, hL⟩ := (isCompact_Icc (a := p) (b := p + 1 / 2)).exists_bound_of_continuousOn
    cw.continuousOn
  have L0 : 0 ≤ L := (norm_nonneg _).trans (hL p ⟨le_rfl, by linarith⟩)
  have lip {s t : ℝ} (hs : s ∈ Icc p (p + 1 / 2)) (ht : t ∈ Icc p (p + 1 / 2)) :
      |w t - w s| ≤ L * |t - s| :=
    (convex_Icc p (p + 1 / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x _ => (hw x).hasDerivWithinAt) hL hs ht
  refine ⟨L / 4, by positivity, fun x hx => ?_⟩
  have hx' := Ioo_subset_Icc_self hx
  let δ := min (x - p) (p + 1 / 2 - x)
  have δ0 : 0 < δ := lt_min (by linarith [hx.1]) (by linarith [hx.2])
  have wb : |w x| ≤ L * δ := by
    have a := lip ⟨le_rfl, by linarith⟩ hx'
    have b := lip ⟨by linarith, le_rfl⟩ hx'
    rw [h0, sub_zero, abs_of_pos (a := x - p) (by linarith [hx.1])] at a
    rw [h1, sub_zero, abs_of_neg (a := x - (p + 1 / 2)) (by linarith [hx.2])] at b
    rw [show L * δ = min (L * (x - p)) (L * (p + 1 / 2 - x)) from mul_min_of_nonneg _ _ L0]
    exact le_min a (b.trans_eq (by ring))
  have s0 := sin_pos_on hx
  have kb : |kap p x| ≤ 1 / (4 * δ) := by
    rw [kap, abs_div, abs_of_pos s0]
    exact div_le_div₀ zero_le_one (abs_cos_le_one _) (by positivity) (sin_large hx)
  rw [abs_mul]
  calc
    _ ≤ L * δ * (1 / (4 * δ)) := mul_le_mul wb kb (abs_nonneg _) (by positivity)
    _ = L / 4 := by field_simp

lemma kap_deriv {x : ℝ} (hx : x ∈ Ioo p (p + 1 / 2)) :
    HasDerivAt (kap p) (-(2 * π) * (1 + kap p x ^ 2)) x := by
  have s0 := (sin_pos_on hx).ne'
  have inner : HasDerivAt (fun x => 2 * π * (x - p)) (2 * π) x := by
    simpa using! ((hasDerivAt_id' x).sub_const p).const_mul (2 * π)
  refine HasDerivAt.congr_deriv (f := kap p) (inner.cos.div inner.sin s0) ?_
  unfold kap
  field_simp
  ring

lemma Q_continuousOn (hw : ∀ x, HasDerivAt w (w' x) x) (cw : Continuous w') :
    ContinuousOn (Q p w w') (Ioo p (p + 1 / 2)) := by
  have c1 : Continuous w := continuous_iff_continuousAt.mpr fun x => (hw x).continuousAt
  have c2 : ContinuousOn (kap p) (Ioo p (p + 1 / 2)) :=
    fun x hx => (kap_deriv hx).continuousAt.continuousWithinAt
  exact (cw.continuousOn.sub ((continuousOn_const.mul c1.continuousOn).mul c2)).pow 2

lemma Q_integrable (hw : ∀ x, HasDerivAt w (w' x) x) (cw : Continuous w')
    (h0 : w p = 0) (h1 : w (p + 1 / 2) = 0) :
    IntegrableOn (Q p w w') (Ioo p (p + 1 / 2)) := by
  obtain ⟨B, B0, hB⟩ := bounded hw cw h0 h1
  obtain ⟨L, hL⟩ := (isCompact_Icc (a := p) (b := p + 1 / 2)).exists_bound_of_continuousOn
    cw.continuousOn
  refine IntegrableOn.of_bound (C := (L + 2 * π * B) ^ 2) (by simp)
    ((Q_continuousOn hw cw).aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have a := hL x (Ioo_subset_Icc_self hx)
  have b := hB x hx
  rw [Q, norm_pow, Real.norm_eq_abs]
  refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add a ?_)) 2
  rw [mul_assoc, abs_mul, abs_of_pos two_pi_pos]
  exact mul_le_mul_of_nonneg_left b two_pi_pos.le

/-- Step 2. The difference of the two integrals over a half period is the integral of a square.
Mathlib's form of the fundamental theorem for functions with limits at the ends does the passage
from the closed inner intervals to the whole interval. -/
lemma square (hw : ∀ x, HasDerivAt w (w' x) x) (cw : Continuous w')
    (h0 : w p = 0) (h1 : w (p + 1 / 2) = 0) :
    ∫ x in p..p + 1 / 2, (w' x ^ 2 - (2 * π) ^ 2 * w x ^ 2) = ∫ x in p..p + 1 / 2, Q p w w' x := by
  have c1 : Continuous w := continuous_iff_continuousAt.mpr fun x => (hw x).continuousAt
  have lt : p < p + 1 / 2 := by linarith
  have i1 : IntervalIntegrable (fun x => w' x ^ 2 - (2 * π) ^ 2 * w x ^ 2) volume p (p + 1 / 2) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have i2 : IntervalIntegrable (Q p w w') volume p (p + 1 / 2) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le lt.le).mpr (Q_integrable hw cw h0 h1)
  let G := fun x => 2 * π * (w x ^ 2 * kap p x)
  have der (x) (hx : x ∈ Ioo p (p + 1 / 2)) :
      HasDerivAt G (w' x ^ 2 - (2 * π) ^ 2 * w x ^ 2 - Q p w w' x) x := by
    convert (((hw x).pow 2).mul (kap_deriv hx)).const_mul (2 * π) using 1
    unfold Q
    simp
    ring
  obtain ⟨B, B0, hB⟩ := bounded hw cw h0 h1
  have ends {e : ℝ} (he : w e = 0) {l : Filter ℝ} (hl : l ≤ 𝓝 e)
      (hi : ∀ᶠ x in l, x ∈ Ioo p (p + 1 / 2)) : Tendsto G l (𝓝 0) := by
    have lim : Tendsto (fun x => 2 * π * (|w x| * B)) l (𝓝 0) := by
      have c : Continuous fun x => 2 * π * (|w x| * B) := by fun_prop
      simpa [he] using! (c.tendsto e).mono_left hl
    refine squeeze_zero_norm' ?_ lim
    filter_upwards [hi] with x hx
    rw [Real.norm_eq_abs, show G x = 2 * π * (w x * (w x * kap p x)) by unfold G; ring,
      abs_mul, abs_of_pos two_pi_pos, abs_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hB x hx) (abs_nonneg _))
      two_pi_pos.le
  have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto lt der (i1.sub i2)
    (ends h0 nhdsWithin_le_nhds (Ioo_mem_nhdsGT lt)) (ends h1 nhdsWithin_le_nhds (Ioo_mem_nhdsLT lt))
  rw [intervalIntegral.integral_sub i1 i2, sub_zero, sub_eq_zero] at ftc
  exact ftc

lemma Q_nonneg : 0 ≤ ∫ x in p..p + 1 / 2, Q p w w' x :=
  intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _

/-- Step 3, as an equation with the two squares. -/
lemma sumOfSquares (hu : ∀ x, HasDerivAt u (u' x) x) (cu : Continuous u')
    (per : Function.Periodic u 1) (per' : Function.Periodic u' 1) (mz : ∫ x in 0..1, u x = 0)
    {z : ℝ} (hz : u z = u (z + 1 / 2)) :
    ∫ x in 0..1, u' x ^ 2 = (2 * π) ^ 2 * (∫ x in 0..1, u x ^ 2) + (2 * π) ^ 2 * u z ^ 2 +
      (∫ x in z..z + 1 / 2, Q z (fun x => u x - u z) u' x) +
      ∫ x in z + 1 / 2..z + 1 / 2 + 1 / 2, Q (z + 1 / 2) (fun x => u x - u z) u' x := by
  have c1 : Continuous u := continuous_iff_continuousAt.mpr fun x => (hu x).continuousAt
  have hw (x) : HasDerivAt (fun x => u x - u z) (u' x) x := (hu x).sub_const _
  have e : z + 1 / 2 + 1 / 2 = z + 1 := by ring
  rw [← square hw cu (by simp) (by simp [hz]),
    ← square hw cu (by simp [hz]) (by rw [e, per z]; ring), add_assoc,
    intervalIntegral.integral_add_adjacent_intervals
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), e]
  have shift : ∫ x in z..z + 1, (u' x ^ 2 - (2 * π) ^ 2 * (u x - u z) ^ 2) =
      ∫ x in 0..1, (u' x ^ 2 - (2 * π) ^ 2 * (u x - u z) ^ 2) := by
    have P : Function.Periodic (fun x => u' x ^ 2 - (2 * π) ^ 2 * (u x - u z) ^ 2) 1 := by
      intro x; simp only [per x, per' x]
    simpa using P.intervalIntegral_add_eq z 0
  have i {g : ℝ → ℝ} (hg : Continuous g) : IntervalIntegrable g volume 0 1 :=
    hg.intervalIntegrable _ _
  have expand : ∫ x in 0..1, (u x - u z) ^ 2 = (∫ x in 0..1, u x ^ 2) + u z ^ 2 := by
    have pt (x : ℝ) : (u x - u z) ^ 2 = u x ^ 2 - 2 * u z * u x + u z ^ 2 := by ring
    simp_rw [pt]
    rw [intervalIntegral.integral_add (i (by fun_prop)) (i (by fun_prop)),
      intervalIntegral.integral_sub (i (by fun_prop)) (i (by fun_prop)),
      intervalIntegral.integral_const_mul, mz]
    simp
  rw [shift, intervalIntegral.integral_sub (i (by fun_prop)) (i (by fun_prop)),
    intervalIntegral.integral_const_mul, expand]
  ring

/-- Step 3. The inequality for real functions, with the additional term. -/
lemma realInequality (hu : ∀ x, HasDerivAt u (u' x) x) (cu : Continuous u')
    (per : Function.Periodic u 1) (per' : Function.Periodic u' 1) (mz : ∫ x in 0..1, u x = 0)
    {z : ℝ} (hz : u z = u (z + 1 / 2)) :
    (2 * π) ^ 2 * (∫ x in 0..1, u x ^ 2) + (2 * π) ^ 2 * u z ^ 2 ≤ ∫ x in 0..1, u' x ^ 2 := by
  linarith [sumOfSquares hu cu per per' mz hz, Q_nonneg (p := z) (w := fun x => u x - u z) (w' := u'),
    Q_nonneg (p := z + 1 / 2) (w := fun x => u x - u z) (w' := u')]

/-- Step 4 on one half period: if the square has integral zero, the quotient by the sine is
constant. -/
lemma halfSine (hw : ∀ x, HasDerivAt w (w' x) x) (cw : Continuous w')
    (h0 : w p = 0) (h1 : w (p + 1 / 2) = 0) (hQ : ∫ x in p..p + 1 / 2, Q p w w' x = 0) :
    ∃ A, ∀ x ∈ Icc p (p + 1 / 2), w x = A * sin (2 * π * (x - p)) := by
  have lt : p < p + 1 / 2 := by linarith
  rw [intervalIntegral.integral_of_le lt.le, integral_Ioc_eq_integral_Ioo] at hQ
  have ae := (setIntegral_eq_zero_iff_of_nonneg_ae (.of_forall fun x => sq_nonneg _)
    (Q_integrable hw cw h0 h1)).mp hQ
  have zero : EqOn (Q p w w') 0 (Ioo p (p + 1 / 2)) :=
    Measure.eqOn_open_of_ae_eq ae isOpen_Ioo (Q_continuousOn hw cw) continuousOn_const
  let r := fun x => w x / sin (2 * π * (x - p))
  have dr (x) (hx : x ∈ Ioo p (p + 1 / 2)) : HasDerivAt r 0 x := by
    have s0 := (sin_pos_on hx).ne'
    have inner : HasDerivAt (fun x => 2 * π * (x - p)) (2 * π) x := by
      simpa using! ((hasDerivAt_id' x).sub_const p).const_mul (2 * π)
    have ode : w' x = 2 * π * w x * kap p x := sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp
      (zero hx))
    convert (hw x).div inner.sin s0 using 1
    rw [ode, kap]
    field_simp
    ring
  have mid : p + 1 / 4 ∈ Ioo p (p + 1 / 2) := ⟨by linarith, by linarith⟩
  have const := (Derivatives.Sign.sign (I := Ioo p (p + 1 / 2)) ordConnected_Ioo
    (fun x hx => (dr x hx).continuousAt.continuousWithinAt)
    (fun x hx => (dr x (interior_subset hx)).differentiableAt)).1
    (fun x hx => (dr x (interior_subset hx)).deriv)
  refine ⟨r (p + 1 / 4), fun x hx => ?_⟩
  rcases hx.1.eq_or_lt with rfl | l
  · simp [h0]
  rcases hx.2.eq_or_lt with rfl | m
  · rw [h1, show 2 * π * (p + 1 / 2 - p) = π by ring, sin_pi, mul_zero]
  · rw [const _ mid x ⟨l, m⟩]
    exact (div_mul_cancel₀ _ (sin_pos_on ⟨l, m⟩).ne').symm

lemma sine_deriv (A x : ℝ) :
    HasDerivAt (fun x => A * sin (2 * π * (x - p))) (A * (cos (2 * π * (x - p)) * (2 * π))) x := by
  have inner : HasDerivAt (fun x => 2 * π * (x - p)) (2 * π) x := by
    simpa using! ((hasDerivAt_id' x).sub_const p).const_mul (2 * π)
  exact inner.sin.const_mul A

/-- Step 4. Equality for a real function. -/
lemma realEquality (hu : ∀ x, HasDerivAt u (u' x) x) (cu : Continuous u')
    (per : Function.Periodic u 1) (per' : Function.Periodic u' 1) (mz : ∫ x in 0..1, u x = 0)
    (eq : ∫ x in 0..1, u' x ^ 2 = (2 * π) ^ 2 * ∫ x in 0..1, u x ^ 2) :
    ∃ A z : ℝ, ∀ x, u x = A * sin (2 * π * (x - z)) := by
  obtain ⟨z, hz⟩ := equalValues
    (continuous_iff_continuousAt.mpr fun x => (hu x).continuousAt) per
  have S := sumOfSquares hu cu per per' mz hz
  have q1 := Q_nonneg (p := z) (w := fun x => u x - u z) (w' := u')
  have q2 := Q_nonneg (p := z + 1 / 2) (w := fun x => u x - u z) (w' := u')
  have b2 : 0 ≤ (2 * π) ^ 2 * u z ^ 2 := by positivity
  -- the number `b` is zero, and so are the integrals of both squares
  have b0 : u z = 0 := by
    have : (2 * π) ^ 2 * u z ^ 2 = 0 := by linarith
    simpa [pi_ne_zero] using this
  simp only [b0, sub_zero] at S q1 q2 b2
  have z1 : ∫ x in z..z + 1 / 2, Q z u u' x = 0 := by linarith
  have z2 : ∫ x in z + 1 / 2..z + 1 / 2 + 1 / 2, Q (z + 1 / 2) u u' x = 0 := by linarith
  have b1 : u (z + 1 / 2) = 0 := hz ▸ b0
  have e : z + 1 / 2 + 1 / 2 = z + 1 := by ring
  obtain ⟨A, hA⟩ := halfSine hu cu b0 b1 z1
  obtain ⟨A', hA'⟩ := halfSine hu cu b1 (by rw [e, per z, b0]) z2
  -- compare the derivatives from the left and from the right at `z + 1/2`
  have left : u' (z + 1 / 2) = -(A * (2 * π)) := by
    have m : z + 1 / 2 ∈ Icc z (z + 1 / 2) := ⟨by linarith, le_rfl⟩
    have d := ((sine_deriv (p := z) A (z + 1 / 2)).hasDerivWithinAt (s := Icc z (z + 1 / 2))).congr
      hA (hA _ m)
    rw [show 2 * π * (z + 1 / 2 - z) = π by ring, cos_pi] at d
    rw [(uniqueDiffOn_Icc (by linarith) _ m).eq_deriv _ (hu _).hasDerivWithinAt d]
    ring
  have right : u' (z + 1 / 2) = A' * (2 * π) := by
    have m : z + 1 / 2 ∈ Icc (z + 1 / 2) (z + 1 / 2 + 1 / 2) := ⟨le_rfl, by linarith⟩
    have d := ((sine_deriv (p := z + 1 / 2) A' (z + 1 / 2)).hasDerivWithinAt
      (s := Icc (z + 1 / 2) (z + 1 / 2 + 1 / 2))).congr hA' (hA' _ m)
    rw [sub_self, mul_zero, cos_zero, one_mul] at d
    exact (uniqueDiffOn_Icc (by linarith) _ m).eq_deriv _ (hu _).hasDerivWithinAt d
  have same : A' = -A := by
    have : (A' + A) * (2 * π) = 0 := by linarith
    linarith [(mul_eq_zero.mp this).resolve_right two_pi_pos.ne']
  -- both halves together, and then all periods
  have whole (x) (hx : x ∈ Ico z (z + 1)) : u x = A * sin (2 * π * (x - z)) := by
    rcases le_total x (z + 1 / 2) with h | h
    · exact hA x ⟨hx.1, h⟩
    · rw [hA' x ⟨h, by linarith [hx.2]⟩, same,
        show 2 * π * (x - (z + 1 / 2)) = 2 * π * (x - z) - π by ring, sin_sub_pi]
      ring
  refine ⟨A, z, fun x => ?_⟩
  have P : Function.Periodic (fun x => u x - A * sin (2 * π * (x - z))) 1 := by
    intro x
    simp only [per x, show 2 * π * (x + 1 - z) = 2 * π * (x - z) + 2 * π by ring, sin_add_two_pi]
  obtain ⟨y, hy, exy⟩ := P.exists_mem_Ico one_pos x z
  rw [whole y hy, sub_self] at exy
  exact sub_eq_zero.mp exy

end Real

section Complex
open Complex

variable {f : ℝ → ℂ}

/-- The function `e^{2πix}`. -/
def E (x : ℝ) : ℂ := Complex.exp (2 * π * I * x)
/-- The function `e^{-2πix}`. -/
def E' (x : ℝ) : ℂ := Complex.exp (-(2 * π * I * x))

lemma E_eq (x : ℝ) : E x = ⟨Real.cos (2 * π * x), Real.sin (2 * π * x)⟩ := by
  rw [E, show (2 * π * I * x : ℂ) = ((2 * π * x : ℝ) : ℂ) * I by push_cast; ring, exp_mul_I,
    ← ofReal_cos, ← ofReal_sin]
  apply Complex.ext <;> simp [-ofReal_mul, -ofReal_cos, -ofReal_sin]

lemma E'_eq (x : ℝ) : E' x = ⟨Real.cos (2 * π * x), -Real.sin (2 * π * x)⟩ := by
  rw [E', show (-(2 * π * I * x) : ℂ) = ((-(2 * π * x) : ℝ) : ℂ) * I by push_cast; ring, exp_mul_I,
    ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg]
  apply Complex.ext <;> simp [-ofReal_mul, -ofReal_cos, -ofReal_sin]

/-- The mixed products have the integral zero. -/
lemma meanSquare (a b : ℂ) : ∫ x in 0..1, ‖a * E x + b * E' x‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  have point (x : ℝ) : ‖a * E x + b * E' x‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 +
      (2 * (a.re * b.re + a.im * b.im) * Real.cos (4 * π * x) +
       2 * (a.re * b.im - a.im * b.re) * Real.sin (4 * π * x)) := by
    rw [show 4 * π * x = 2 * (2 * π * x) by ring, Real.cos_two_mul', Real.sin_two_mul, E_eq, E'_eq]
    simp only [Complex.sq_norm, normSq_apply, add_re, add_im, mul_re, mul_im]
    have := Real.sin_sq_add_cos_sq (2 * π * x)
    linear_combination (a.re ^ 2 + a.im ^ 2 + b.re ^ 2 + b.im ^ 2) * this
  have ne : 4 * π ≠ 0 := by positivity
  have s4 : Real.sin (4 * π) = 0 := by simpa using Real.sin_nat_mul_pi 4
  have c4 : Real.cos (4 * π) = 1 := by
    rw [show 4 * π = 2 * (2 * π) by ring, Real.cos_two_mul, Real.cos_two_pi]; norm_num
  have C : ∫ x in 0..1, Real.cos (4 * π * x) = 0 := by
    rw [intervalIntegral.integral_comp_mul_left (f := Real.cos) ne]
    simp [s4]
  have S : ∫ x in 0..1, Real.sin (4 * π * x) = 0 := by
    rw [intervalIntegral.integral_comp_mul_left (f := Real.sin) ne]
    simp [c4]
  have i {g : ℝ → ℝ} (hg : Continuous g) : IntervalIntegrable g volume 0 1 :=
    hg.intervalIntegrable _ _
  have mixed (P R : ℝ) :
      ∫ x in 0..1, (P * Real.cos (4 * π * x) + R * Real.sin (4 * π * x)) = 0 := by
    rw [intervalIntegral.integral_add (i (by fun_prop)) (i (by fun_prop)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, C, S]
    simp
  simp_rw [point]
  rw [intervalIntegral.integral_add (i continuous_const) (i (by fun_prop)), mixed]
  simp

lemma E_deriv (a b : ℂ) (x : ℝ) :
    HasDerivAt (fun x => a * E x + b * E' x) (2 * π * I * (a * E x + -b * E' x)) x := by
  have l : HasDerivAt (fun x : ℝ => (2 * π * I * x : ℂ)) (2 * π * I) x := by
    simpa using! (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (2 * π * I)
  refine HasDerivAt.congr_deriv (f := fun x => a * E x + b * E' x)
    ((l.cexp.const_mul a).add (l.neg.cexp.const_mul b)) ?_
  unfold E E'
  simp only [Pi.neg_apply]
  ring

/-- A real multiple of a shifted sine is a combination of the two exponentials. -/
lemma sine_eq (A z x : ℝ) : ((A * Real.sin (2 * π * (x - z)) : ℝ) : ℂ) =
    A / (2 * I) * Complex.exp (-(2 * π * I * z)) * E x +
      -(A / (2 * I) * Complex.exp (2 * π * I * z)) * E' x := by
  have e1 : Complex.exp (-(2 * π * I * z)) * E x = Complex.exp (2 * π * (x - z) * I) := by
    rw [E, ← Complex.exp_add]; congr 1; ring
  have e2 : Complex.exp (2 * π * I * z) * E' x = Complex.exp (-(2 * π * (x - z)) * I) := by
    rw [E', ← Complex.exp_add]; congr 1; ring
  rw [mul_assoc (_ / _) _ (E x), e1, neg_mul, mul_assoc (_ / _) _ (E' x), e2]
  push_cast
  rw [Complex.sin]
  field_simp
  rw [I_sq]
  ring

/-- ana.fourier.wirtinger.proof-by-calculus -/
theorem wirtinger (cf : ContDiff ℝ 1 f) (per : Function.Periodic f 1)
    (mz : ∫ x in 0..1, f x = 0) :
    ∫ x in 0..1, ‖f x‖ ^ 2 ≤ 1 / (4 * π ^ 2) * ∫ x in 0..1, ‖deriv f x‖ ^ 2 ∧
    (∫ x in 0..1, ‖f x‖ ^ 2 = 1 / (4 * π ^ 2) * ∫ x in 0..1, ‖deriv f x‖ ^ 2 ↔
      ∃ a b : ℂ, ∀ x : ℝ, f x =
        a * Complex.exp (2 * π * I * x) + b * Complex.exp (-(2 * π * I * x))) := by
  -- Step 5. The real and the imaginary part.
  have d (x) : HasDerivAt f (deriv f x) x := (cf.differentiable one_ne_zero x).hasDerivAt
  have c0 := cf.continuous
  have c1 : Continuous (deriv f) := cf.continuous_deriv le_rfl
  have per' : Function.Periodic (deriv f) 1 := fun x => by
    rw [← deriv_comp_add_const, funext per]
  have du (x) : HasDerivAt (fun x => (f x).re) (deriv f x).re x :=
    reCLM.hasFDerivAt.comp_hasDerivAt x (d x)
  have dv (x) : HasDerivAt (fun x => (f x).im) (deriv f x).im x :=
    imCLM.hasFDerivAt.comp_hasDerivAt x (d x)
  have cu : Continuous fun x => (deriv f x).re := continuous_re.comp c1
  have cv : Continuous fun x => (deriv f x).im := continuous_im.comp c1
  have pu : Function.Periodic (fun x => (f x).re) 1 := fun x => congrArg re (per x)
  have pv : Function.Periodic (fun x => (f x).im) 1 := fun x => congrArg im (per x)
  have pu' : Function.Periodic (fun x => (deriv f x).re) 1 := fun x => congrArg re (per' x)
  have pv' : Function.Periodic (fun x => (deriv f x).im) 1 := fun x => congrArg im (per' x)
  have mu : ∫ x in 0..1, (f x).re = 0 := by
    simpa [mz] using reCLM.intervalIntegral_comp_comm (c0.intervalIntegrable (μ := volume) 0 1)
  have mv : ∫ x in 0..1, (f x).im = 0 := by
    simpa [mz] using imCLM.intervalIntegral_comp_comm (c0.intervalIntegrable (μ := volume) 0 1)
  have split {g : ℝ → ℂ} (cg : Continuous g) : ∫ x in 0..1, ‖g x‖ ^ 2 =
      (∫ x in 0..1, (g x).re ^ 2) + ∫ x in 0..1, (g x).im ^ 2 := by
    have ir : Continuous fun x => (g x).re ^ 2 := (continuous_re.comp cg).pow 2
    have ii : Continuous fun x => (g x).im ^ 2 := (continuous_im.comp cg).pow 2
    rw [← intervalIntegral.integral_add (ir.intervalIntegrable _ _) (ii.intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [Complex.sq_norm, normSq_apply]
    ring
  obtain ⟨s, hs⟩ := equalValues (continuous_re.comp c0) pu
  obtain ⟨t, ht⟩ := equalValues (continuous_im.comp c0) pv
  have iu := realInequality du cu pu pu' mu hs
  have iv := realInequality dv cv pv pv' mv ht
  have bu : 0 ≤ (2 * π) ^ 2 * (f s).re ^ 2 := by positivity
  have bv : 0 ≤ (2 * π) ^ 2 * (f t).im ^ 2 := by positivity
  have k : 0 < 4 * π ^ 2 := by positivity
  rw [one_div_mul_eq_div, le_div_iff₀ k, eq_div_iff k.ne', split c1, split c0]
  refine ⟨by linarith, fun eq => ?_, ?_⟩
  · obtain ⟨A, z, hA⟩ := realEquality du cu pu pu' mu (by linarith)
    obtain ⟨B, y, hB⟩ := realEquality dv cv pv pv' mv (by linarith)
    refine ⟨A / (2 * I) * Complex.exp (-(2 * π * I * z)) +
        I * (B / (2 * I) * Complex.exp (-(2 * π * I * y))),
      -(A / (2 * I) * Complex.exp (2 * π * I * z)) +
        I * -(B / (2 * I) * Complex.exp (2 * π * I * y)), fun x => ?_⟩
    rw [← re_add_im (f x), hA x, hB x, sine_eq, sine_eq]
    unfold E E'
    ring
  · rintro ⟨a, b, h⟩
    have e : f = fun x => a * E x + b * E' x := funext h
    have e' : deriv f = fun x => 2 * π * I * (a * E x + -b * E' x) := by
      rw [e]; exact funext fun x => (E_deriv a b x).deriv
    rw [← split c0, ← split c1, e', e, meanSquare]
    have (x : ℝ) : ‖2 * π * I * (a * E x + -b * E' x)‖ ^ 2 =
        4 * π ^ 2 * ‖a * E x + -b * E' x‖ ^ 2 := by
      have n : ‖(2 * π * I : ℂ)‖ = 2 * π := by simp [abs_of_pos pi_pos]
      rw [norm_mul, mul_pow, n]
      ring
    simp_rw [this]
    rw [intervalIntegral.integral_const_mul, meanSquare, norm_neg]
    ring

end Complex

end Arche.Lessons.InequalitiesTwo.WirtingerCalculus
