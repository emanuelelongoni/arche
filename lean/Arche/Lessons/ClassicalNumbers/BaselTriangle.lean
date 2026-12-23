import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.PSeries
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic

/-!
# The sum of the reciprocal squares, by the area of a triangle

The sum over the odd numbers is the integral of `1/(1 - x²y²)` over a square, and the
substitution `x = sin u / cos v`, `y = sin v / cos u` turns it into the area of a triangle.
-/

namespace Arche.Lessons.ClassicalNumbers.BaselTriangle

open MeasureTheory Set Filter Topology

/-- The open unit square. -/
def Q : Set (ℝ × ℝ) := Ioo 0 1 ×ˢ Ioo 0 1

/-- The open right triangle with two sides of length `π/2`. -/
def Δ : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < Real.pi / 2}

/-- The function under the integral. -/
noncomputable def F (p : ℝ × ℝ) : ℝ := 1 / (1 - p.1 ^ 2 * p.2 ^ 2)

/-- The substitution. -/
noncomputable def Φ (p : ℝ × ℝ) : ℝ × ℝ :=
  (Real.sin p.1 / Real.cos p.2, Real.sin p.2 / Real.cos p.1)

/-- The solution `sin² u` of the two linear equations. -/
noncomputable def w (x y : ℝ) : ℝ := x ^ 2 * (1 - y ^ 2) / (1 - x ^ 2 * y ^ 2)

/-- The inverse substitution. -/
noncomputable def Ψ (p : ℝ × ℝ) : ℝ × ℝ :=
  (Real.arcsin √(w p.1 p.2), Real.arcsin √(w p.2 p.1))

lemma measurableSet_Q : MeasurableSet Q := measurableSet_Ioo.prod measurableSet_Ioo

lemma isOpen_Δ : IsOpen Δ :=
  (isOpen_lt continuous_const continuous_fst).and
    ((isOpen_lt continuous_const continuous_snd).and
      (isOpen_lt (by fun_prop : Continuous fun p : ℝ × ℝ => p.1 + p.2) continuous_const))

lemma denominator {x y : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) :
    0 < 1 - x ^ 2 * y ^ 2 := by
  have h₁ : x ^ 2 < 1 := pow_lt_one₀ hx.1.le hx.2 two_ne_zero
  have h₂ : y ^ 2 < 1 := pow_lt_one₀ hy.1.le hy.2 two_ne_zero
  nlinarith [sq_nonneg x, sq_nonneg y]

/-! ### Step 1: the sum as an integral -/

/-- The integral of `x^(2n)` between `0` and `1`. -/
lemma side (n : ℕ) :
    ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (x ^ (2 * n)) = ENNReal.ofReal (1 / (2 * n + 1)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      integral_pow]
    simp
  · exact ((continuous_pow (2 * n)).integrableOn_Icc (a := 0) (b := 1)).mono_set Ioo_subset_Icc_self
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact pow_nonneg hx.1.le _

/-- The integral of one member of the geometric series over the square, by two integrals in one
variable. -/
lemma member (n : ℕ) :
    ∫⁻ p in Q, ENNReal.ofReal (p.1 ^ (2 * n) * p.2 ^ (2 * n)) =
      ENNReal.ofReal (1 / (2 * n + 1) ^ 2) := by
  have hm : Measurable fun x : ℝ => ENNReal.ofReal (x ^ (2 * n)) := by fun_prop
  have : ∀ p ∈ Q, ENNReal.ofReal (p.1 ^ (2 * n) * p.2 ^ (2 * n)) =
      ENNReal.ofReal (p.1 ^ (2 * n)) * ENNReal.ofReal (p.2 ^ (2 * n)) := fun p hp =>
    ENNReal.ofReal_mul (pow_nonneg hp.1.1.le _)
  rw [setLIntegral_congr_fun measurableSet_Q this, Q, Measure.volume_eq_prod,
    ← Measure.prod_restrict, lintegral_prod_mul hm.aemeasurable hm.aemeasurable, side,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

/-- On the square the function is the sum of a geometric series of positive members. -/
lemma geometric {p : ℝ × ℝ} (hp : p ∈ Q) :
    HasSum (fun n : ℕ => p.1 ^ (2 * n) * p.2 ^ (2 * n)) (F p) := by
  have h := hasSum_geometric_of_lt_one (r := p.1 ^ 2 * p.2 ^ 2) (by positivity)
    (by linarith [denominator hp.1 hp.2])
  rw [F, one_div]
  simpa only [mul_pow, ← pow_mul] using h

/-- Step 1: the integral is the sum over the odd numbers. -/
theorem sum_as_integral :
    ∑' n : ℕ, ENNReal.ofReal (1 / (2 * n + 1) ^ 2) = ∫⁻ p in Q, ENNReal.ofReal (F p) := by
  -- monotone convergence, applied to the partial sums
  have mono := lintegral_tendsto_of_tendsto_of_monotone (μ := volume.restrict Q)
    (f := fun N p => ∑ n ∈ Finset.range N, ENNReal.ofReal (p.1 ^ (2 * n) * p.2 ^ (2 * n)))
    (F := fun p => ENNReal.ofReal (F p))
    (fun N => (Finset.measurable_fun_sum _ fun n _ => by fun_prop).aemeasurable)
    (ae_of_all _ fun p => (Finset.sum_mono_set _).comp Finset.range_mono)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Q] with p hp
      have h := geometric hp
      have pos : ∀ n : ℕ, 0 ≤ p.1 ^ (2 * n) * p.2 ^ (2 * n) := fun n =>
        mul_nonneg (pow_nonneg hp.1.1.le _) (pow_nonneg hp.2.1.le _)
      have := (ENNReal.continuous_ofReal.tendsto _).comp h.tendsto_sum_nat
      refine this.congr fun N => ?_
      exact ENNReal.ofReal_sum_of_nonneg fun n _ => pos n)
  have parts : ∀ N : ℕ, ∫⁻ p in Q, ∑ n ∈ Finset.range N,
      ENNReal.ofReal (p.1 ^ (2 * n) * p.2 ^ (2 * n)) =
      ∑ n ∈ Finset.range N, ENNReal.ofReal (1 / (2 * n + 1) ^ 2) := by
    intro N
    rw [lintegral_finsetSum _ fun n _ => by fun_prop]
    exact Finset.sum_congr rfl fun n _ => member n
  simp only [parts] at mono
  exact tendsto_nhds_unique CompleteLattice.summable.hasSum.tendsto_sum_nat mono

/-! ### Step 2: a map from the triangle to the square -/

/-- The signs on the triangle. -/
lemma signs {p : ℝ × ℝ} (hp : p ∈ Δ) :
    0 < Real.sin p.1 ∧ Real.sin p.1 < Real.cos p.2 ∧
    0 < Real.sin p.2 ∧ Real.sin p.2 < Real.cos p.1 := by
  obtain ⟨hu, hv, h⟩ := hp
  refine ⟨Real.sin_pos_of_pos_of_lt_pi hu (by linarith), ?_,
    Real.sin_pos_of_pos_of_lt_pi hv (by linarith), ?_⟩
  · rw [← Real.sin_pi_div_two_sub]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  · rw [← Real.sin_pi_div_two_sub]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)

/-- `Φ` sends the triangle into the square. -/
lemma mapsTo : MapsTo Φ Δ Q := by
  intro p hp
  obtain ⟨h₁, h₂, h₃, h₄⟩ := signs hp
  exact ⟨⟨div_pos h₁ (h₁.trans h₂), (div_lt_one (h₁.trans h₂)).mpr h₂⟩,
    div_pos h₃ (h₃.trans h₄), (div_lt_one (h₃.trans h₄)).mpr h₄⟩

/-- The two linear equations `a = x²(1 - b)`, `b = y²(1 - a)` have only one solution. -/
lemma linear {x y a b : ℝ} (hd : 0 < 1 - x ^ 2 * y ^ 2) :
    (a = x ^ 2 * (1 - b) ∧ b = y ^ 2 * (1 - a)) ↔ a = w x y ∧ b = w y x := by
  have hd' : 1 - y ^ 2 * x ^ 2 ≠ 0 := by rw [mul_comm]; exact hd.ne'
  unfold w
  rw [eq_div_iff hd.ne', eq_div_iff hd']
  constructor
  · rintro ⟨h₁, h₂⟩
    constructor
    · linear_combination h₁ - x ^ 2 * h₂
    · linear_combination h₂ - y ^ 2 * h₁
  · rintro ⟨h₁, h₂⟩
    constructor
    · apply mul_right_cancel₀ hd.ne'
      linear_combination h₁ + x ^ 2 * h₂
    · apply mul_right_cancel₀ hd.ne'
      linear_combination h₂ + y ^ 2 * h₁

/-- The fraction lies strictly between `0` and `1`. -/
lemma fraction {x y : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) :
    0 < w x y ∧ w x y < 1 := by
  have hd := denominator hx hy
  have h₁ : x ^ 2 < 1 := pow_lt_one₀ hx.1.le hx.2 two_ne_zero
  have h₂ : y ^ 2 < 1 := pow_lt_one₀ hy.1.le hy.2 two_ne_zero
  constructor
  · exact div_pos (mul_pos (pow_pos hx.1 2) (by linarith)) hd
  · have e : 1 - w x y = (1 - x ^ 2) / (1 - x ^ 2 * y ^ 2) := by
      unfold w
      field_simp
      ring
    have : 0 < 1 - w x y := by rw [e]; exact div_pos (by linarith) hd
    linarith

/-- If `Φ(u, v) = (x, y)`, then `sin² u` and `sin² v` satisfy the two equations, and `u` and `v`
are determined by `(x, y)`. -/
lemma leftInv : LeftInvOn Ψ Φ Δ := by
  intro p hp
  have hq := mapsTo hp
  obtain ⟨h₁, h₂, h₃, h₄⟩ := signs hp
  have hcv := (h₁.trans h₂).ne'
  have hcu := (h₃.trans h₄).ne'
  have e₁ : Real.sin p.1 ^ 2 = (Φ p).1 ^ 2 * (1 - Real.sin p.2 ^ 2) := by
    rw [← Real.cos_sq', Φ]
    field_simp
  have e₂ : Real.sin p.2 ^ 2 = (Φ p).2 ^ 2 * (1 - Real.sin p.1 ^ 2) := by
    rw [← Real.cos_sq', Φ]
    field_simp
  obtain ⟨s₁, s₂⟩ := (linear (denominator hq.1 hq.2)).mp ⟨e₁, e₂⟩
  obtain ⟨hu, hv, h⟩ := hp
  apply Prod.ext
  · change Real.arcsin √(w (Φ p).1 (Φ p).2) = p.1
    rw [← s₁, Real.sqrt_sq h₁.le, Real.arcsin_sin (by linarith) (by linarith)]
  · change Real.arcsin √(w (Φ p).2 (Φ p).1) = p.2
    rw [← s₂, Real.sqrt_sq h₃.le, Real.arcsin_sin (by linarith) (by linarith)]

/-- An angle between `0` and `π/2` with a given square of its sine. -/
lemma angle {a : ℝ} (h₀ : 0 < a) (h₁ : a < 1) :
    0 < Real.arcsin √a ∧ Real.arcsin √a < Real.pi / 2 ∧ Real.sin (Real.arcsin √a) ^ 2 = a := by
  have hs : √a < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using h₁
  refine ⟨Real.arcsin_pos.mpr (Real.sqrt_pos.mpr h₀), Real.arcsin_lt_pi_div_two.mpr hs, ?_⟩
  rw [Real.sin_arcsin (by linarith [Real.sqrt_nonneg a]) hs.le, Real.sq_sqrt h₀.le]

/-- Conversely, for `(x, y)` in the square the two angles satisfy `sin u = x cos v` and
`sin v = y cos u`, and they lie in the triangle. -/
lemma converse {q : ℝ × ℝ} (hq : q ∈ Q) : Ψ q ∈ Δ ∧ Φ (Ψ q) = q := by
  obtain ⟨x, y⟩ := q
  obtain ⟨hx, hy⟩ : x ∈ Ioo (0 : ℝ) 1 ∧ y ∈ Ioo (0 : ℝ) 1 := hq
  obtain ⟨u₀, u₁, su⟩ := angle (fraction hx hy).1 (fraction hx hy).2
  obtain ⟨v₀, v₁, sv⟩ := angle (fraction hy hx).1 (fraction hy hx).2
  change (Real.arcsin √(w x y), Real.arcsin √(w y x)) ∈ Δ ∧
    Φ (Real.arcsin √(w x y), Real.arcsin √(w y x)) = (x, y)
  generalize Real.arcsin √(w x y) = u at *
  generalize Real.arcsin √(w y x) = v at *
  have cu : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo ⟨by linarith, u₁⟩
  have cv : 0 < Real.cos v := Real.cos_pos_of_mem_Ioo ⟨by linarith, v₁⟩
  have hsu : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi u₀ (by linarith)
  have hsv : 0 < Real.sin v := Real.sin_pos_of_pos_of_lt_pi v₀ (by linarith)
  obtain ⟨e₁, e₂⟩ := (linear (denominator hx hy)).mpr ⟨su, sv⟩
  rw [← Real.cos_sq', ← mul_pow] at e₁ e₂
  have f₁ : Real.sin u = x * Real.cos v :=
    (pow_left_inj₀ hsu.le (mul_pos hx.1 cv).le two_ne_zero).mp e₁
  have f₂ : Real.sin v = y * Real.cos u :=
    (pow_left_inj₀ hsv.le (mul_pos hy.1 cu).le two_ne_zero).mp e₂
  constructor
  · have lt : Real.sin u < Real.sin (Real.pi / 2 - v) := by
      rw [Real.sin_pi_div_two_sub, f₁]
      exact mul_lt_of_lt_one_left cv hx.2
    have := (Real.strictMonoOn_sin.lt_iff_lt ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩).mp lt
    exact ⟨u₀, v₀, by change u + v < _; linarith⟩
  · change (Real.sin u / Real.cos v, Real.sin v / Real.cos u) = (x, y)
    rw [f₁, f₂, mul_div_cancel_right₀ _ cv.ne', mul_div_cancel_right₀ _ cu.ne']

/-- Step 2: `Φ` is a bijection from the triangle to the square, and `Φ` and its inverse have
continuous partial derivatives. -/
theorem bijection : BijOn Φ Δ Q ∧ InvOn Ψ Φ Δ Q ∧ ContDiffOn ℝ 1 Φ Δ ∧ ContDiffOn ℝ 1 Ψ Q := by
  have inv : InvOn Ψ Φ Δ Q := ⟨leftInv, fun q hq => (converse hq).2⟩
  refine ⟨inv.bijOn mapsTo fun q hq => (converse hq).1, inv, ?_, ?_⟩
  · intro p hp
    obtain ⟨h₁, h₂, h₃, h₄⟩ := signs hp
    apply ContDiffAt.contDiffWithinAt
    exact ((Real.contDiff_sin.comp contDiff_fst).contDiffAt.div
      (Real.contDiff_cos.comp contDiff_snd).contDiffAt (h₁.trans h₂).ne').prodMk
      ((Real.contDiff_sin.comp contDiff_snd).contDiffAt.div
      (Real.contDiff_cos.comp contDiff_fst).contDiffAt (h₃.trans h₄).ne')
  · intro q hq
    apply ContDiffAt.contDiffWithinAt
    have smooth : ∀ a : ℝ × ℝ → ℝ, ContDiffAt ℝ 1 a q → 0 < a q → a q < 1 →
        ContDiffAt ℝ 1 (fun p => Real.arcsin √(a p)) q := by
      intro a ha h₀ h₁
      have hs : √(a q) < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using h₁
      have hs' : √(a q) ≠ -1 := by
        have := Real.sqrt_nonneg (a q)
        intro e
        linarith
      exact ContDiffAt.comp (g := Real.arcsin) (f := fun p => √(a p)) q
        (Real.contDiffAt_arcsin hs' hs.ne) (ha.sqrt h₀.ne')
    have d₁ := (denominator hq.1 hq.2).ne'
    have d₂ := (denominator hq.2 hq.1).ne'
    have hf := fraction hq.1 hq.2
    have hf' := fraction hq.2 hq.1
    refine (smooth (fun p => w p.1 p.2) ?_ hf.1 hf.2).prodMk
      (smooth (fun p => w p.2 p.1) ?_ hf'.1 hf'.2)
    · exact ContDiffAt.div (by fun_prop) (by fun_prop) d₁
    · exact ContDiffAt.div (by fun_prop) (by fun_prop) d₂

/-! ### Step 3: the area -/

/-- The derivative of `Φ`, by its matrix of partial derivatives. -/
noncomputable def D (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  LinearMap.toContinuousLinearMap (Matrix.toLin (Module.Basis.finTwoProd ℝ)
    (Module.Basis.finTwoProd ℝ)
    !![Real.cos p.1 / Real.cos p.2, Real.sin p.1 * Real.sin p.2 / Real.cos p.2 ^ 2;
      Real.sin p.1 * Real.sin p.2 / Real.cos p.1 ^ 2, Real.cos p.2 / Real.cos p.1])

lemma hasFDerivAt {p : ℝ × ℝ} (hp : p ∈ Δ) : HasFDerivAt Φ (D p) p := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := signs hp
  have hcv := (h₁.trans h₂).ne'
  have hcu := (h₃.trans h₄).ne'
  have su := (Real.hasDerivAt_sin p.1).comp_hasFDerivAt p (hasFDerivAt_fst (𝕜 := ℝ) (p := p))
  have sv := (Real.hasDerivAt_sin p.2).comp_hasFDerivAt p (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
  have cu := ((Real.hasDerivAt_cos p.1).inv hcu).comp_hasFDerivAt p
    (hasFDerivAt_fst (𝕜 := ℝ) (p := p))
  have cv := ((Real.hasDerivAt_cos p.2).inv hcv).comp_hasFDerivAt p
    (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
  have h := (su.mul cv).prodMk (sv.mul cu)
  rw [D, Matrix.toLin_finTwoProd_toContinuousLinearMap]
  refine (h.congr_fderiv ?_).congr_of_eventuallyEq (.of_forall fun x => ?_)
  · refine ContinuousLinearMap.ext fun t => Prod.ext ?_ ?_ <;> simp <;> field_simp
    ring
  · simp [Φ, div_eq_mul_inv]

/-- The determinant is `1 - x²y²` with `(x, y) = Φ(u, v)`. -/
lemma determinant {p : ℝ × ℝ} (hp : p ∈ Δ) :
    (D p).det = 1 - (Φ p).1 ^ 2 * (Φ p).2 ^ 2 := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := signs hp
  have hcv := (h₁.trans h₂).ne'
  have hcu := (h₃.trans h₄).ne'
  rw [D, LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin, Matrix.det_fin_two_of, Φ]
  field_simp

/-- The area of the triangle. -/
lemma area : volume Δ = ENNReal.ofReal (Real.pi ^ 2 / 8) := by
  have hp := Real.pi_pos
  have e : Δ = regionBetween (fun _ => 0) (fun u => Real.pi / 2 - u) (Ioo 0 (Real.pi / 2)) := by
    ext ⟨u, v⟩
    simp only [Δ, regionBetween, mem_ofPred_eq, mem_Ioo]
    constructor
    · rintro ⟨h₁, h₂, h₃⟩; exact ⟨⟨h₁, by linarith⟩, h₂, by linarith⟩
    · rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩; exact ⟨h₁, h₃, by linarith⟩
  have int : ∀ f : ℝ → ℝ, Continuous f → IntegrableOn f (Ioo 0 (Real.pi / 2)) := fun f hf =>
    (hf.integrableOn_Icc (a := 0) (b := Real.pi / 2)).mono_set Ioo_subset_Icc_self
  rw [e, Measure.volume_eq_prod, volume_regionBetween_eq_integral (int _ continuous_const)
    (int _ (by fun_prop)) measurableSet_Ioo fun u hu => by linarith [hu.2]]
  congr 1
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith)]
  simp only [Pi.sub_apply, sub_zero]
  rw [intervalIntegral.integral_sub (by simp) (by simp), intervalIntegral.integral_const,
    integral_id]
  simp only [smul_eq_mul]
  ring

/-- Step 3: the integral over the square is the area of the triangle. -/
theorem integral_as_area : ∫⁻ q in Q, ENNReal.ofReal (F q) = ENNReal.ofReal (Real.pi ^ 2 / 8) := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  have change := lintegral_image_eq_lintegral_abs_det_fderiv_mul (volume : Measure (ℝ × ℝ))
    isOpen_Δ.measurableSet
    (fun p hp => (hasFDerivAt hp).hasFDerivWithinAt) bijection.1.injOn
    (fun q => ENNReal.ofReal (F q))
  rw [bijection.1.image_eq] at change
  have one : ∀ p ∈ Δ, ENNReal.ofReal |(D p).det| * ENNReal.ofReal (F (Φ p)) = 1 := by
    intro p hp
    have hd := denominator (mapsTo hp).1 (mapsTo hp).2
    rw [determinant hp, abs_of_pos hd, ← ENNReal.ofReal_mul hd.le, F,
      mul_one_div_cancel hd.ne', ENNReal.ofReal_one]
  rw [change, setLIntegral_congr_fun isOpen_Δ.measurableSet one, setLIntegral_one, area]

/-- Step 3 for the integral of a real function. -/
theorem integral_value : ∫ q in Q, F q = Real.pi ^ 2 / 8 := by
  rw [integral_eq_lintegral_of_nonneg_ae, integral_as_area, ENNReal.toReal_ofReal (by positivity)]
  · filter_upwards [ae_restrict_mem measurableSet_Q] with q hq
    exact (one_div_pos.mpr (denominator hq.1 hq.2)).le
  · exact (by unfold F; fun_prop : Measurable F).aestronglyMeasurable

/-! ### Step 4: all numbers -/

/-- The series converges, and so does its even part and its odd part, by comparison. -/
lemma converges : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) ∧
    Summable (fun k : ℕ => 1 / (2 * (k : ℝ) + 1) ^ 2) ∧
    Summable (fun k : ℕ => 1 / (2 * (k : ℝ) + 2) ^ 2) := by
  have all : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
    simpa using (summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow (p := 2).mpr one_lt_two)
  refine ⟨all, all.of_nonneg_of_le (fun k => by positivity) fun k => ?_,
    all.of_nonneg_of_le (fun k => by positivity) fun k => ?_⟩
  all_goals
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    exact one_div_le_one_div_of_le (by positivity) (by gcongr <;> linarith)

/-- Steps 1 and 3: the sum over the odd numbers. -/
theorem odd_sum : ∑' k : ℕ, 1 / (2 * (k : ℝ) + 1) ^ 2 = Real.pi ^ 2 / 8 := by
  have h := sum_as_integral.trans integral_as_area
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) converges.2.1] at h
  exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun k => by positivity) (by positivity)).mp h

/-- Certifies ana.series.basel.proof-by-the-area-of-a-triangle: the series `∑ 1/n²` over `n ≥ 1`
converges and has the sum `π²/6`. -/
theorem basel : HasSum (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 6) := by
  obtain ⟨all, odd, even⟩ := converges
  -- the index `n` stands for the number `n + 1`, so the odd numbers have the even indices
  have split := tsum_even_add_odd (f := fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2)
    (by simpa using odd) (by simpa [add_assoc, one_add_one_eq_two] using even)
  have h₁ : ∑' k : ℕ, 1 / (((2 * k : ℕ) : ℝ) + 1) ^ 2 = Real.pi ^ 2 / 8 := by
    simpa using odd_sum
  have h₂ : ∑' k : ℕ, 1 / (((2 * k + 1 : ℕ) : ℝ) + 1) ^ 2 =
      1 / 4 * ∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 2 := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k => ?_
    push_cast
    field_simp
    ring
  rw [h₁, h₂] at split
  have total : ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 2 = Real.pi ^ 2 / 6 := by linarith
  exact total ▸ all.hasSum

end Arche.Lessons.ClassicalNumbers.BaselTriangle
