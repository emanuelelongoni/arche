import Mathlib
import Arche.Lessons.GammaFunction.ZetaFunctional
import Arche.Lessons.AnalyticPrimes.Zeta
import Arche.Lessons.AnalyticPrimes.LineOne
import Arche.Lessons.ExplicitFormula.GammaProduct
import Arche.Lessons.ExplicitFormula.Growth

/-! nt.explicit.continuation.proof, Steps 3 and 4: the functional equation and the zeros. -/

open Set Filter Complex MeasureTheory
open scoped Topology Real ComplexConjugate
noncomputable section
namespace Arche.Lessons.ExplicitFormula.Symmetry
open GammaFunction.ZetaFunctional (omegaSum factor folded)
local notation "ζ" => riemannZeta

lemma realZeta {x : ℝ} (hx : 1 < x) : ζ x = (GammaFunction.ZetaFunctional.zeta x : ℂ) := by
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by simpa using hx), GammaFunction.ZetaFunctional.zeta,
    ofReal_tsum]
  refine tsum_congr fun n => ?_
  rw [ofReal_cpow (by positivity), one_div, ← cpow_neg]
  push_cast; rfl

/-- Functions that are holomorphic outside `1` and agree for real `x > 1` agree. -/
lemma identity {u v : ℂ → ℂ} (hu : ∀ z ≠ 1, DifferentiableAt ℂ u z)
    (hv : ∀ z ≠ 1, DifferentiableAt ℂ v z) (h : ∀ x : ℝ, 1 < x → u x = v x) {s : ℂ}
    (hs : s ≠ 1) : u s = v s := by
  have o : IsOpen ({1}ᶜ : Set ℂ) := isOpen_compl_singleton
  refine (DifferentiableOn.analyticOnNhd (fun z hz => (hu z hz).differentiableWithinAt)
      o).eqOn_of_preconnected_of_frequently_eq
    (DifferentiableOn.analyticOnNhd (fun z hz => (hv z hz).differentiableWithinAt) o) Growth.conn
    (show ((2 : ℝ) : ℂ) ∈ ({1}ᶜ : Set ℂ) by simp) ?_ hs
  have t : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] 2) (𝓝[≠] ((2 : ℝ) : ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(continuous_ofReal.tendsto _).mono_left nhdsWithin_le_nhds, by
      filter_upwards [self_mem_nhdsWithin] with x hx h
      exact hx (ofReal_injective h)⟩
  refine t.frequently (Eventually.frequently ?_)
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (1 : ℝ) < 2))] with x hx
  exact h x hx

/-- `∫_1^∞ t^{w-1} ω(t) dt`. -/
def M (w : ℂ) : ℂ := ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (w - 1) * (omegaSum t : ℂ)

lemma omegaMeas : Measurable omegaSum := by
  unfold omegaSum GammaFunction.ZetaFunctional.term; fun_prop

lemma omegaNonneg (t : ℝ) : 0 ≤ omegaSum t := tsum_nonneg fun _ => (Real.exp_pos _).le

/-- As `ω(t) ≤ 2e^{-πt}` for `t ≥ 1`, the integral is holomorphic on the plane. -/
lemma mDiff : Differentiable ℂ M := by
  intro w
  let g : ℝ → ℂ := (Ioi (1 : ℝ)).indicator fun x : ℝ => (omegaSum x : ℂ)
  have e : M = mellin g := by
    ext w
    have : (fun x : ℝ => (x : ℂ) ^ (w - 1) • g x) =
        (Ioi (1 : ℝ)).indicator fun x : ℝ => (x : ℂ) ^ (w - 1) * (omegaSum x : ℂ) := by
      ext x
      by_cases h : x ∈ Ioi (1 : ℝ)
      · simp [g, indicator_of_mem h]
      · simp [g, indicator_of_notMem h]
    rw [mellin, this, setIntegral_indicator measurableSet_Ioi,
      inter_eq_right.mpr (Ioi_subset_Ioi zero_le_one), M]
  have gb (x : ℝ) : ‖g x‖ ≤ 2 * Real.exp (-π * x) := by
    by_cases h : x ∈ Ioi (1 : ℝ)
    · simp only [g, indicator_of_mem h, norm_real, Real.norm_eq_abs, abs_of_nonneg (omegaNonneg x)]
      exact GammaFunction.ZetaFunctional.bound (le_of_lt h)
    · simp only [g, indicator_of_notMem h, norm_zero]; positivity
  have gm : Measurable g := (measurable_ofReal.comp omegaMeas).indicator measurableSet_Ioi
  have loc : LocallyIntegrableOn g (Ioi 0) := by
    refine LocallyIntegrable.locallyIntegrableOn ?_ _
    refine (show Continuous fun x : ℝ => 2 * Real.exp (-π * x) by
      fun_prop).locallyIntegrable.mono gm.aestronglyMeasurable (.of_forall fun x => ?_)
    exact (gb x).trans (le_abs_self _)
  rw [e]
  refine mellin_differentiableAt_of_isBigO_rpow_exp Real.pi_pos (b := w.re - 1) loc ?_ ?_
    (by linarith)
  · exact Asymptotics.IsBigO.of_bound 2 (.of_forall fun x => by
      simpa [abs_of_pos (Real.exp_pos _)] using gb x)
  · refine Asymptotics.IsBigO.of_bound 0 ?_
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (zero_lt_one (α := ℝ)))] with x hx
    have hx' : x ∉ Ioi (1 : ℝ) := fun h => lt_asymm (show x < 1 from hx) h
    simp [g, indicator_of_notMem hx']

/-- `s(s-1)H(s)`, which has no poles. -/
def N (s : ℂ) : ℂ := 1 + s * (s - 1) * (M (s / 2) + M ((1 - s) / 2))
/-- `π^{s/2}/Γ(s/2)`. -/
def A (s : ℂ) : ℂ := (π : ℂ) ^ (s / 2) * (Complex.Gamma (s / 2))⁻¹

lemma nSymm (s : ℂ) : N (1 - s) = N s := by
  unfold N; rw [sub_sub_cancel]; ring

lemma piC : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero

lemma aDiff : Differentiable ℂ A :=
  ((show Differentiable ℂ fun s : ℂ => s / 2 by fun_prop).const_cpow (.inl piC)).mul
    (GammaProduct.invDiff.comp (show Differentiable ℂ fun s : ℂ => s / 2 by fun_prop))

lemma aZero {s : ℂ} : A s = 0 ↔ ∃ n : ℕ, s / 2 = -(n : ℂ) := by
  rw [A, mul_eq_zero, or_iff_right (by simp [cpow_eq_zero_iff]), GammaProduct.product.2.1]

/-- The real formula of ana.gamma.zeta-functional continued to the plane. -/
lemma folded_ {s : ℂ} (hs : s ≠ 1) : s * (s - 1) * ζ s = A s * N s := by
  have dN : Differentiable ℂ N := by
    have h1 : Differentiable ℂ fun s : ℂ => M (s / 2) :=
      Differentiable.comp (g := M) (f := fun s : ℂ => s / 2) mDiff (by fun_prop)
    have h2 : Differentiable ℂ fun s : ℂ => M ((1 - s) / 2) :=
      Differentiable.comp (g := M) (f := fun s : ℂ => (1 - s) / 2) mDiff (by fun_prop)
    exact ((differentiable_id.mul (differentiable_id.sub_const 1)).mul (h1.add h2)).const_add 1
  refine identity (u := fun s => s * (s - 1) * ζ s) (v := fun s => A s * N s)
    (fun z hz => by have := differentiableAt_riemannZeta hz; fun_prop)
    (fun z _ => (aDiff z).mul (dN z)) (fun x hx => ?_) hs
  have F := GammaFunction.ZetaFunctional.functional.1 x hx
  have xp : 0 < x := by linarith
  have I (y : ℝ) : M (y / 2) = ((∫ t in Ioi (1 : ℝ), t ^ (y / 2 - 1) * omegaSum t : ℝ) : ℂ) := by
    rw [M, ← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [ofReal_mul, ofReal_cpow (by linarith [show 1 < t from ht])]
    push_cast; rfl
  have I2 : M ((1 - (x : ℂ)) / 2) =
      ((∫ t in Ioi (1 : ℝ), t ^ ((1 - x) / 2 - 1) * omegaSum t : ℝ) : ℂ) := by
    rw [show (1 - (x : ℂ)) = ((1 - x : ℝ) : ℂ) by push_cast; rfl, I (1 - x)]
  have sum : folded x = 1 / (x * (x - 1)) + ((∫ t in Ioi (1 : ℝ), t ^ (x / 2 - 1) * omegaSum t) +
      ∫ t in Ioi (1 : ℝ), t ^ ((1 - x) / 2 - 1) * omegaSum t) := by
    have t := integral_add (GammaFunction.ZetaFunctional.tail x)
      (GammaFunction.ZetaFunctional.tail (1 - x))
    simp only [GammaFunction.ZetaFunctional.kernel, ← add_mul] at t
    rw [folded, t]
  have x1 : x - 1 ≠ 0 := by linarith
  have gx := (Real.Gamma_pos_of_pos (show 0 < x / 2 by linarith)).ne'
  have R : x * (x - 1) * GammaFunction.ZetaFunctional.zeta x = π ^ (x / 2) *
      (Real.Gamma (x / 2))⁻¹ * (1 + x * (x - 1) * ((∫ t in Ioi (1 : ℝ), t ^ (x / 2 - 1) *
      omegaSum t) + ∫ t in Ioi (1 : ℝ), t ^ ((1 - x) / 2 - 1) * omegaSum t)) := by
    rw [sum, factor, neg_div, Real.rpow_neg Real.pi_pos.le] at F
    have : π ^ (x / 2) ≠ 0 := by positivity
    have : x ≠ 0 := xp.ne'
    field_simp at F ⊢
    linear_combination F
  simp only [A, N]
  rw [realZeta hx, I2, I, show (x : ℂ) / 2 = ((x / 2 : ℝ) : ℂ) by push_cast; rfl,
    Complex.Gamma_ofReal, ← ofReal_cpow Real.pi_pos.le]
  exact_mod_cast R

/-- The symmetric form, written without quotients. -/
lemma symmetric {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) : ζ s * A (1 - s) = A s * ζ (1 - s) := by
  have a := folded_ h1
  have b := folded_ (s := 1 - s) (by simpa using h0)
  rw [nSymm] at b
  have : s * (s - 1) ≠ 0 := mul_ne_zero h0 (sub_ne_zero.mpr h1)
  refine mul_left_cancel₀ this ?_
  linear_combination A (1 - s) * a - A s * b

/-- `π^{-s/2}Γ(s/2)ζ(s)` does not change if `s` is replaced by `1-s`. -/
lemma symmetricForm {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) (h : ∀ n : ℕ, s / 2 ≠ -(n : ℂ))
    (h' : ∀ n : ℕ, (1 - s) / 2 ≠ -(n : ℂ)) :
    (π : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2) * ζ s =
      (π : ℂ) ^ (-(1 - s) / 2) * Complex.Gamma ((1 - s) / 2) * ζ (1 - s) := by
  have e (s : ℂ) : (π : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2) = (A s)⁻¹ := by
    rw [A, mul_inv, inv_inv, neg_div, cpow_neg]
  have a : A s ≠ 0 := fun k => by obtain ⟨n, hn⟩ := aZero.mp k; exact h n hn
  have b : A (1 - s) ≠ 0 := fun k => by obtain ⟨n, hn⟩ := aZero.mp k; exact h' n hn
  rw [e, e]
  have := symmetric h0 h1
  field_simp
  linear_combination this

/-- Reflection for `s/2` and duplication for `(1-s)/2`. -/
lemma gammas {s : ℂ} (h : ∀ n : ℕ, s ≠ (n : ℂ) + 1) :
    A s = 2 ^ s * (π : ℂ) ^ (s - 1) * sin (π * s / 2) * Complex.Gamma (1 - s) * A (1 - s) := by
  have r := GammaProduct.reflection (s / 2)
  have d := GammaProduct.duplication ((1 - s) / 2)
  rw [show 2 * ((1 - s) / 2) = 1 - s by ring, show (1 - s) / 2 + 1/2 = 1 - s / 2 by ring,
    show 1 - (1 - s) = s by ring] at d
  have g : Complex.Gamma (1 - s) ≠ 0 := Complex.Gamma_ne_zero fun n hn => h n (by
    linear_combination -hn)
  have p : (π : ℂ) ^ (s - 1) * π * (π : ℂ) ^ ((1 - s) / 2) = (√π : ℝ) * (π : ℂ) ^ (s / 2) := by
    have q : ((√π : ℝ) : ℂ) = (π : ℂ) ^ (1/2 : ℂ) := by
      rw [Real.sqrt_eq_rpow, ofReal_cpow Real.pi_pos.le]; push_cast; rfl
    rw [q, ← cpow_add _ _ piC]
    nth_rw 2 [← cpow_one (π : ℂ)]
    rw [← cpow_add _ _ piC, ← cpow_add _ _ piC]
    congr 1; ring
  have d' : Complex.Gamma (1 - s) * (2 ^ s * (√π : ℝ) * ((Complex.Gamma ((1 - s) / 2))⁻¹ *
      (Complex.Gamma (1 - s / 2))⁻¹)) = 1 := by rw [← d, mul_inv_cancel₀ g]
  rw [show π * s / 2 = π * (s / 2) by ring, r]
  unfold A
  linear_combination (-(π : ℂ) ^ (s / 2) * (Complex.Gamma (s / 2))⁻¹) * d' -
    2 ^ s * (Complex.Gamma (s / 2))⁻¹ * (Complex.Gamma (1 - s / 2))⁻¹ * Complex.Gamma (1 - s) *
      (Complex.Gamma ((1 - s) / 2))⁻¹ * p

/-- Part (b), for all `s` at which both sides are defined. -/
lemma functional {s : ℂ} (h0 : s ≠ 0) (h : ∀ n : ℕ, s ≠ (n : ℂ) + 1) :
    ζ s = 2 ^ s * (π : ℂ) ^ (s - 1) * sin (π * s / 2) * Complex.Gamma (1 - s) * ζ (1 - s) := by
  have b : A (1 - s) ≠ 0 := fun k => by
    obtain ⟨n, hn⟩ := aZero.mp k
    exact h (2 * n) (by push_cast; linear_combination (-2) * hn)
  refine mul_right_cancel₀ b ?_
  rw [symmetric h0 (by simpa using h 0), gammas h]
  ring

/-- No zeros in the closed half-plane `Re s ≥ 1`. -/
lemma right {s : ℂ} (h : 1 ≤ s.re) (h1 : s ≠ 1) : ζ s ≠ 0 := by
  rcases h.lt_or_eq with h | h
  · exact (AnalyticPrimes.Zeta.product h).2
  · have e : s = 1 + I * s.im := by apply Complex.ext <;> simp [← h]
    rw [e]
    exact AnalyticPrimes.LineOne.nonzero _ fun k => h1 (by rw [e, k]; simp)

lemma left {s : ℂ} (h : s.re ≤ 0) (n : ℕ) : s ≠ (n : ℂ) + 1 := by
  rintro rfl
  simp at h
  linarith [n.cast_nonneg (α := ℝ)]

lemma leftFactor {s : ℂ} (h : s.re ≤ 0) (h0 : s ≠ 0) :
    2 ^ s * (π : ℂ) ^ (s - 1) * Complex.Gamma (1 - s) * ζ (1 - s) ≠ 0 := by
  have g : Complex.Gamma (1 - s) ≠ 0 := Complex.Gamma_ne_zero fun n hn => left h n (by
    linear_combination -hn)
  have := right (s := 1 - s) (by simpa using h) (by simpa using h0)
  have : (2 : ℂ) ^ s ≠ 0 := by simp [cpow_eq_zero_iff]
  have : (π : ℂ) ^ (s - 1) ≠ 0 := by simp [cpow_eq_zero_iff]
  positivity

/-- For `Re s ≤ 0`, `s ≠ 0` the zeros are those of the sine: `-2,-4,…`. -/
lemma leftZeros {s : ℂ} (h : s.re ≤ 0) (h0 : s ≠ 0) :
    ζ s = 0 ↔ ∃ n : ℕ, s = -(2 * ((n : ℂ) + 1)) := by
  have f := leftFactor h h0
  rw [functional h0 (left h), show 2 ^ s * (π : ℂ) ^ (s - 1) * sin (π * s / 2) *
    Complex.Gamma (1 - s) * ζ (1 - s) = 2 ^ s * (π : ℂ) ^ (s - 1) * Complex.Gamma (1 - s) *
    ζ (1 - s) * sin (π * s / 2) by ring, mul_eq_zero, or_iff_right f, Complex.sin_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩
    have e : s = 2 * k := by
      have := piC
      field_simp at hk
      linear_combination hk
    have kn : k < 0 := by
      have r : s.re = 2 * k := by rw [e]; simp
      rw [r] at h
      have : (k : ℝ) ≤ 0 := by linarith
      refine lt_of_le_of_ne (by exact_mod_cast this) ?_
      rintro rfl; exact h0 (by simp [e])
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -k - 1 by omega)
    refine ⟨n, ?_⟩
    have : (k : ℂ) = -((n : ℂ) + 1) := by
      have : k = -((n : ℤ) + 1) := by omega
      rw [this]; push_cast; rfl
    rw [e, this]; ring
  · rintro ⟨n, rfl⟩
    exact ⟨-((n : ℤ) + 1), by push_cast; ring⟩

lemma zAnalytic {s : ℂ} (hs : s ≠ 1) : AnalyticAt ℂ ζ s :=
  analyticAt_iff_eventually_differentiableAt.mpr (by
    filter_upwards [isOpen_ne.mem_nhds hs] with z hz using differentiableAt_riemannZeta hz)

/-- The trivial zeros are simple. -/
lemma trivialSimple (n : ℕ) : analyticOrderAt ζ (-(2 * ((n : ℂ) + 1))) = 1 := by
  let a : ℂ := -(2 * ((n : ℂ) + 1))
  have ar : a.re < 0 := by simp [a]; positivity
  have a0 : a ≠ 0 := by rintro h; simp [h] at ar
  have a1 : a ≠ 1 := by rintro h; norm_num [h] at ar
  let g := fun s : ℂ => 2 ^ s * (π : ℂ) ^ (s - 1) * Complex.Gamma (1 - s) * ζ (1 - s)
  have U : {z : ℂ | z.re < 0} ∈ 𝓝 a := (isOpen_lt continuous_re continuous_const).mem_nhds ar
  have ga : AnalyticAt ℂ g a := by
    refine analyticAt_iff_eventually_differentiableAt.mpr ?_
    filter_upwards [U] with z hz
    have hz : z.re < 0 := hz
    have d1 : DifferentiableAt ℂ (fun s => Complex.Gamma (1 - s)) z :=
      DifferentiableAt.comp (f := fun s : ℂ => 1 - s) z (Complex.differentiableAt_Gamma _
        fun m hm => left hz.le m (by linear_combination -hm)) (by fun_prop)
    have d2 : DifferentiableAt ℂ (fun s => ζ (1 - s)) z :=
      DifferentiableAt.comp (f := fun s : ℂ => 1 - s) z (differentiableAt_riemannZeta
        (by rintro h; simp at h; simp [h] at hz)) (by fun_prop)
    have d3 : DifferentiableAt ℂ (fun s : ℂ => (2 : ℂ) ^ s) z :=
      differentiableAt_id.const_cpow (.inl two_ne_zero)
    have d4 : DifferentiableAt ℂ (fun s : ℂ => (π : ℂ) ^ (s - 1)) z :=
      (differentiableAt_id.sub_const 1).const_cpow (.inl piC)
    exact ((d3.mul d4).mul d1).mul d2
  have sa : AnalyticAt ℂ (fun s : ℂ => sin (π * s / 2)) a :=
    (show Differentiable ℂ fun s : ℂ => sin (π * s / 2) by fun_prop).analyticAt a
  have e : ζ =ᶠ[𝓝 a] g * fun s => sin (π * s / 2) := by
    filter_upwards [U] with z hz
    have hz : z.re < 0 := hz
    rw [functional (by rintro h; simp [h] at hz) (left hz.le)]
    simp only [Pi.mul_apply, g]; ring
  have arg : π * a / 2 = ((-((n : ℤ) + 1) : ℤ) : ℂ) * π := by simp only [a]; push_cast; ring
  have so : analyticOrderAt (fun s : ℂ => sin (π * s / 2)) a = 1 := by
    refine sa.analyticOrderAt_eq_one_of_zero_deriv_ne_zero (by rw [arg]; exact sin_int_mul_pi _) ?_
    have d : HasDerivAt (fun s : ℂ => sin (π * s / 2)) (cos (π * a / 2) * (π * 1 / 2)) a :=
      (((hasDerivAt_id a).const_mul (π : ℂ)).div_const 2).csin
    rw [d.deriv]
    refine mul_ne_zero ?_ (by simp)
    intro hc
    have := sin_sq_add_cos_sq (π * a / 2)
    rw [hc, arg, sin_int_mul_pi] at this
    norm_num at this
  rw [analyticOrderAt_congr e, analyticOrderAt_mul ga sa, so,
    analyticOrderAt_eq_zero.mpr (.inr (show g a ≠ 0 from leftFactor ar.le a0)), zero_add]

/-- `ζ(0) = -1/2`, by `s → 0` in part (b). -/
lemma atZero : ζ 0 = -1/2 := by
  have t1 : Tendsto (fun s : ℂ => s * ζ (1 - s)) (𝓝[≠] 0) (𝓝 (-1)) := by
    have m : Tendsto (fun s : ℂ => 1 - s) (𝓝[≠] 0) (𝓝[≠] 1) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have : Tendsto (fun s : ℂ => 1 - s) (𝓝 0) (𝓝 (1 - 0)) := Continuous.tendsto (by fun_prop) 0
        rw [sub_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs h
        exact hs (by simpa using h)
    refine (Growth.pole.comp m).neg.congr fun s => ?_
    simp only [Function.comp_apply]; ring
  have t2 : Tendsto (fun s : ℂ => sin (π * s / 2) / s) (𝓝[≠] 0) (𝓝 (π / 2)) := by
    have d : HasDerivAt (fun s : ℂ => sin (π * s / 2)) (cos (π * 0 / 2) * (π * 1 / 2)) 0 :=
      (((hasDerivAt_id (0 : ℂ)).const_mul (π : ℂ)).div_const 2).csin
    have := d.tendsto_slope
    simp only [mul_zero, zero_div, Complex.cos_zero, one_mul, mul_one] at this
    refine this.congr fun s => ?_
    simp [slope, div_eq_inv_mul]
  have t3 : Tendsto (fun s : ℂ => 2 ^ s * (π : ℂ) ^ (s - 1) * Complex.Gamma (1 - s)) (𝓝[≠] 0)
      (𝓝 (2 ^ (0 : ℂ) * (π : ℂ) ^ (0 - 1 : ℂ) * Complex.Gamma (1 - 0))) := by
    have d1 : DifferentiableAt ℂ (fun s => Complex.Gamma (1 - s)) 0 :=
      DifferentiableAt.comp (f := fun s : ℂ => 1 - s) 0 (Complex.differentiableAt_Gamma _
        fun m hm => left (s := 0) (by simp) m (by linear_combination -hm)) (by fun_prop)
    have d3 : DifferentiableAt ℂ (fun s : ℂ => (2 : ℂ) ^ s) 0 :=
      differentiableAt_id.const_cpow (.inl two_ne_zero)
    have d4 : DifferentiableAt ℂ (fun s : ℂ => (π : ℂ) ^ (s - 1)) 0 :=
      (differentiableAt_id.sub_const 1).const_cpow (.inl piC)
    exact ((d3.mul d4).mul d1).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have T := (t3.mul t2).mul t1
  have L : Tendsto ζ (𝓝[≠] 0) (𝓝 (ζ 0)) :=
    (differentiableAt_riemannZeta zero_ne_one).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine (tendsto_nhds_unique L (T.congr' ?_)).trans ?_
  · have U : {z : ℂ | z.re < 1} ∈ 𝓝 (0 : ℂ) :=
      (isOpen_lt continuous_re continuous_const).mem_nhds (by simp)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds U] with s hs hr
    have h0 : s ≠ 0 := hs
    have hr : s.re < 1 := hr
    rw [functional h0 (by
      rintro n rfl; simp at hr; linarith [n.cast_nonneg (α := ℝ)])]
    field_simp
  · have := piC
    rw [zero_sub, cpow_neg_one, cpow_zero, sub_zero, Complex.Gamma_one]
    field_simp

/-- Every zero is trivial or lies in the open strip. -/
lemma zeros {s : ℂ} (h1 : s ≠ 1) (h : ζ s = 0) :
    (∃ n : ℕ, s = -(2 * ((n : ℂ) + 1))) ∨ (0 < s.re ∧ s.re < 1) := by
  by_cases a : s.re ≤ 0
  · have h0 : s ≠ 0 := by rintro rfl; rw [atZero] at h; norm_num at h
    exact .inl ((leftZeros a h0).mp h)
  · exact .inr ⟨not_le.mp a, not_le.mp fun b => right b h1 h⟩

lemma aStrip {s : ℂ} (h0 : 0 < s.re) : A s ≠ 0 := fun k => by
  obtain ⟨n, hn⟩ := aZero.mp k
  have : s.re = -(2 * n) := by
    rw [show s = -(2 * n) by linear_combination 2 * hn]; simp
  linarith [n.cast_nonneg (α := ℝ)]

/-- In the strip `ρ` and `1-ρ` have the same order. -/
lemma orderReflect {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    analyticOrderAt ζ (1 - s) = analyticOrderAt ζ s := by
  have U : {z : ℂ | 0 < z.re ∧ z.re < 1} ∈ 𝓝 s :=
    IsOpen.mem_nhds (s := {z : ℂ | 0 < z.re ∧ z.re < 1})
      ((isOpen_Ioo (a := (0 : ℝ)) (b := 1)).preimage continuous_re) ⟨h0, h1⟩
  have ne {z : ℂ} (a : 0 < z.re) (b : z.re < 1) : z ≠ 0 ∧ z ≠ 1 :=
    ⟨by rintro rfl; simp at a, by rintro rfl; simp at b⟩
  have r : AnalyticAt ℂ (fun s : ℂ => 1 - s) s := by fun_prop
  have dr : deriv (fun s : ℂ => 1 - s) s ≠ 0 := by simp
  have z1 : 1 - s ≠ 1 := by simpa using (ne h0 h1).1
  have a1 : AnalyticAt ℂ (fun s => A (1 - s)) s := (aDiff.analyticAt (1 - s)).comp r
  have a2 : AnalyticAt ℂ (ζ ∘ fun s => 1 - s) s := (zAnalytic z1).comp r
  have e : ζ * (fun s => A (1 - s)) =ᶠ[𝓝 s] A * (ζ ∘ fun s => 1 - s) := by
    filter_upwards [U] with z hz using symmetric (ne hz.1 hz.2).1 (ne hz.1 hz.2).2
  have oA : analyticOrderAt (fun s => A (1 - s)) s = 0 :=
    analyticOrderAt_eq_zero.mpr (.inr (aStrip (s := 1 - s) (by simpa using h1)))
  have o := analyticOrderAt_congr e
  rw [analyticOrderAt_mul (zAnalytic (ne h0 h1).2) a1, analyticOrderAt_mul (aDiff.analyticAt s) a2,
    oA,
    analyticOrderAt_eq_zero.mpr (.inr (aStrip h0)), add_zero, zero_add,
    analyticOrderAt_comp_of_deriv_ne_zero r dr] at o
  exact o.symm

/-- `ζ(s̄)` is the conjugate of `ζ(s)`, because both agree for real `s > 1`. -/
lemma conjugate {s : ℂ} (hs : s ≠ 1) : conj (ζ (conj s)) = ζ s := by
  refine identity (u := fun s => conj (ζ (conj s))) (fun z hz => ?_)
    (fun z hz => differentiableAt_riemannZeta hz) (fun x hx => ?_) hs
  · have : conj z ≠ 1 := fun h => hz (by simpa using congrArg conj h)
    have := (differentiableAt_riemannZeta this).conj_conj
    rwa [conj_conj] at this
  · simp [realZeta hx]

/-- `ρ` and its conjugate have the same order. -/
lemma orderConj {s : ℂ} (hs : s ≠ 1) : analyticOrderAt ζ (conj s) = analyticOrderAt ζ s := by
  have key {s : ℂ} (hs : s ≠ 1) (n : ℕ) (h : (n : ℕ∞) ≤ analyticOrderAt ζ s) :
      (n : ℕ∞) ≤ analyticOrderAt ζ (conj s) := by
    have hs' : conj s ≠ 1 := fun h => hs (by simpa using congrArg conj h)
    obtain ⟨g, hg, e⟩ := (natCast_le_analyticOrderAt (zAnalytic hs)).mp h
    refine (natCast_le_analyticOrderAt (zAnalytic hs')).mpr ⟨fun z => conj (g (conj z)), ?_, ?_⟩
    · rw [analyticAt_iff_eventually_differentiableAt] at hg ⊢
      have := (continuous_conj.tendsto (conj s))
      rw [conj_conj] at this
      filter_upwards [this.eventually hg] with z hz
      have := hz.conj_conj
      rwa [conj_conj] at this
    · have := (continuous_conj.tendsto (conj s))
      rw [conj_conj] at this
      filter_upwards [this.eventually e, isOpen_ne.mem_nhds hs'] with z hz h1
      rw [← conjugate h1, hz]
      simp
  have hs' : conj s ≠ 1 := fun h => hs (by simpa using congrArg conj h)
  refine le_antisymm (ENat.forall_natCast_le_iff_le.mp fun n h => ?_)
    (ENat.forall_natCast_le_iff_le.mp fun n h => key hs n h)
  simpa using key hs' n h

end Arche.Lessons.ExplicitFormula.Symmetry
