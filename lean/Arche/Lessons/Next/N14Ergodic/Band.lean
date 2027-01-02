import Arche.Lessons.Next.N14Ergodic.Divide
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The pairs of points of the circle at a distance less than `1/4`: a set that the square of a rotation
does not change, and the operator with this kernel. -/

open MeasureTheory Set Function Filter
open scoped Topology ENNReal Real

noncomputable section
namespace Arche.Lessons.Next.N14Ergodic.Band

open Stretching Arcs

/-- The circle `ℝ/ℤ`. -/
abbrev S := UnitAddCircle

/-- The rotation `R(x) = x + α`. -/
def R (α : ℝ) (x : S) : S := x + (α : S)

/-! ### The band -/

/-- The pairs with a distance less than `1/4`. -/
def E : Set (S × S) := {p | dist p.1 p.2 < 1 / 4}

lemma measurableSet_E : MeasurableSet E :=
  (isOpen_lt continuous_dist continuous_const).measurableSet

lemma E_invariant (α : ℝ) : Prod.map (R α) (R α) ⁻¹' E = E := by
  ext p
  simp [E, R]

lemma dist_coe {x y : ℝ} (h : |x - y| ≤ 1 / 2) : dist (x : S) (y : S) = |x - y| := by
  rw [dist_eq_norm, ← AddCircle.coe_sub]
  exact (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).2 (by simpa using h)

/-- For each `x` the `y` with `(x, y) ∈ E` form the arc from `x - 1/4` to `x + 1/4`. -/
lemma section_arc (x : ℝ) :
    Prod.mk (x : S) ⁻¹' E = (fun t : ℝ => (t : S)) '' Ioo (x - 1 / 4) (x + 1 / 4) := by
  ext y
  constructor
  · intro h
    change dist (x : S) y < 1 / 4 at h
    rw [dist_comm, dist_eq_norm] at h
    obtain ⟨t, ht, hn⟩ := QuotientAddGroup.norm_lt_iff.1 h
    rw [Real.norm_eq_abs, abs_lt] at hn
    refine ⟨t + x, ⟨by linarith [hn.1], by linarith [hn.2]⟩, ?_⟩
    change ((t + x : ℝ) : S) = y
    rw [AddCircle.coe_add]
    exact eq_sub_iff_add_eq.1 ht
  · rintro ⟨t, ht, rfl⟩
    have : |x - t| < 1 / 4 := abs_lt.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩
    change dist (x : S) (t : S) < 1 / 4
    rwa [dist_coe (by linarith)]

lemma section_length (x : S) : volume (Prod.mk x ⁻¹' E) = ENNReal.ofReal (1 / 2) := by
  have : Prod.mk x ⁻¹' E = Metric.ball x (1 / 4) := by
    ext y
    simp [E, dist_comm]
  rw [this, ← measure_congr AddCircle.closedBall_ae_eq_ball, AddCircle.volume_closedBall]
  norm_num

lemma area : (volume : Measure (S × S)) E = ENNReal.ofReal (1 / 2) := by
  rw [Measure.volume_eq_prod, Measure.prod_apply measurableSet_E]
  simp only [section_length, lintegral_const, measure_univ, mul_one]

/-! ### The operator -/

/-- The function of `E`. -/
def F (p : S × S) : ℂ := E.indicator (fun _ => 1) p

/-- `(Kg)(x) = ∫ F(x,y) g(y) dy`. -/
def K (g : S → ℂ) (x : S) : ℂ := ∫ y, F (x, y) * g y

/-- `(Kg)(x)` is the integral of `g` from `x - 1/4` to `x + 1/4`. -/
lemma K_coe (g : S → ℂ) (x : ℝ) : K g x = ∫ y in (x - 1 / 4)..(x + 1 / 4), g y := by
  have h := UnitAddCircle.intervalIntegral_preimage (x - 1 / 2) fun y => F ((x : S), y) * g y
  rw [K, ← h, intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith)]
  have e : ∫ y in Ioc (x - 1 / 2) (x - 1 / 2 + 1), F ((x : S), (y : S)) * g y =
      ∫ y in Ioc (x - 1 / 2) (x - 1 / 2 + 1),
        (Ioo (x - 1 / 4) (x + 1 / 4)).indicator (fun y : ℝ => g y) y := by
    refine setIntegral_congr_fun measurableSet_Ioc fun y hy => ?_
    have d := dist_coe (x := x) (y := y) (abs_le.2 ⟨by linarith [hy.2], by linarith [hy.1]⟩)
    have m : ((x : S), (y : S)) ∈ E ↔ y ∈ Ioo (x - 1 / 4) (x + 1 / 4) := by
      change dist (x : S) (y : S) < 1 / 4 ↔ _
      rw [d, abs_lt, mem_Ioo]
      constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith
    by_cases q : y ∈ Ioo (x - 1 / 4) (x + 1 / 4)
    · simp only [F, indicator_of_mem q, indicator_of_mem (m.2 q), one_mul]
    · simp only [F, indicator_of_notMem q, indicator_of_notMem (mt m.1 q), zero_mul]
  rw [e, setIntegral_indicator measurableSet_Ioo, inter_eq_right.2, integral_Ioc_eq_integral_Ioo]
  exact fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩

/-- The numbers `κₙ`. -/
def κ (n : ℤ) : ℝ := if n = 0 then 1 / 2 else Real.sin (π * n / 2) / (π * n)

/-- `K eₙ = κₙ eₙ`. -/
lemma K_e (n : ℤ) (x : S) : K (AddCircle.fourier n) x = κ n * AddCircle.fourier n x := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [K_coe]
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [AddCircle.fourier_zero, intervalIntegral.integral_const, κ, ite_true]
    rw [show x + 1 / 4 - (x - 1 / 4) = 1 / 2 by ring]
    simp
  · have n0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    have p0 : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have c0 : 2 * π * Complex.I * n ≠ 0 := by simp [n0, p0]
    have e (y : ℝ) : (AddCircle.fourier n (y : S) : ℂ) = Complex.exp (2 * π * Complex.I * n * y) := by
      rw [AddCircle.fourier_coe_apply]
      simp
    simp only [e]
    rw [integral_exp_mul_complex c0, κ, ite_eq_right hn]
    have a : 2 * π * Complex.I * n * ((x + 1 / 4 : ℝ) : ℂ) =
        2 * π * Complex.I * n * x + (π * n / 2 : ℂ) * Complex.I := by push_cast; ring
    have b : 2 * π * Complex.I * n * ((x - 1 / 4 : ℝ) : ℂ) =
        2 * π * Complex.I * n * x + -(π * n / 2 : ℂ) * Complex.I := by push_cast; ring
    rw [a, b, Complex.exp_add, Complex.exp_add]
    push_cast
    rw [Complex.sin]
    have I0 := Complex.I_ne_zero
    have I2 := Complex.I_sq
    field_simp
    rw [I2]
    ring

lemma κ_neg (n : ℤ) : κ (-n) = κ n := by
  unfold κ
  by_cases h : n = 0
  · simp [h]
  · rw [ite_eq_right h, ite_eq_right (neg_ne_zero.2 h)]
    push_cast
    rw [show π * -(n : ℝ) / 2 = -(π * n / 2) by ring, Real.sin_neg, mul_neg, neg_div_neg_eq]

lemma κ_one : κ 1 = 1 / π := by simp [κ]

lemma κ_two : κ 2 = 0 := by simp [κ]

/-- `|κₙ| ≤ 1/(3π)` for all `n` different from `0`, `1` and `-1`. -/
lemma κ_small {n : ℤ} (h0 : n ≠ 0) (h1 : n ≠ 1) (h2 : n ≠ -1) : |κ n| ≤ 1 / (3 * π) := by
  have p := Real.pi_pos
  by_cases t : n = 2 ∨ n = -2
  · have : κ n = 0 := by
      rcases t with rfl | rfl
      · exact κ_two
      · rw [κ_neg, κ_two]
    rw [this, abs_zero]
    positivity
  · have a : (3 : ℝ) ≤ |(n : ℝ)| := by
      have : (3 : ℤ) ≤ |n| := by
        rcases abs_cases n with ⟨q, _⟩ | ⟨q, _⟩ <;> rw [q] <;> omega
      exact_mod_cast this
    rw [κ, ite_eq_right h0, abs_div, abs_mul, abs_of_pos p, mul_comm (3 : ℝ)]
    exact div_le_div₀ zero_le_one (Real.abs_sin_le_one _) (by positivity)
      (mul_le_mul_of_nonneg_left a p.le)

lemma κ_ne {n : ℤ} (h1 : n ≠ 1) (h2 : n ≠ -1) : κ n ≠ 1 / π := by
  have p := Real.pi_pos
  rcases eq_or_ne n 0 with rfl | h0
  · rw [κ, ite_eq_left rfl]
    intro h
    have := Real.pi_gt_three
    rw [div_eq_div_iff two_ne_zero p.ne'] at h
    linarith
  · intro h
    have b := κ_small h0 h1 h2
    rw [h, abs_of_pos (by positivity)] at b
    have : 1 / (3 * π) < 1 / π := one_div_lt_one_div_of_lt p (by linarith)
    linarith

/-! ### The eigenspace for `1/π` -/

lemma haar_eq : (AddCircle.haarAddCircle : Measure S) = volume := by
  rw [AddCircle.volume_eq_smul_haarAddCircle]
  simp

lemma norm_F (p : S × S) : ‖F p‖ ≤ 1 := by
  by_cases h : p ∈ E <;> simp [F, h]

lemma F_symm (x y : S) : F (x, y) = F (y, x) := by
  have : (x, y) ∈ E ↔ (y, x) ∈ E := by simp [E, dist_comm]
  by_cases h : (x, y) ∈ E <;> simp [F, h, ← this]

lemma measurable_F : Measurable F := measurable_const.indicator measurableSet_E

/-- The coefficient of `Kg` for `eₙ` is `κₙ` times that of `g`. -/
lemma coeff_K {g : S → ℂ} (hg : Integrable g volume) (n : ℤ) :
    AddCircle.fourierCoeff (K g) n = κ n * AddCircle.fourierCoeff g n := by
  simp only [AddCircle.fourierCoeff, haar_eq, smul_eq_mul]
  have int : Integrable (uncurry fun x y : S => AddCircle.fourier (-n) x * (F (x, y) * g y))
      ((volume : Measure S).prod volume) := by
    have m : Measurable fun p : S × S => (AddCircle.fourier (-n) p.1 : ℂ) * F p :=
      (((AddCircle.fourier (-n)).continuous.comp continuous_fst).measurable).mul measurable_F
    refine ((hg.comp_snd volume).bdd_mul (c := 1) m.aestronglyMeasurable (ae_of_all _ fun p => ?_)).congr
      (ae_of_all _ fun p => ?_)
    · rw [norm_mul]
      refine (mul_le_mul ?_ (norm_F p) (norm_nonneg _) zero_le_one).trans (one_mul _).le
      exact ((AddCircle.fourier (-n)).norm_coe_le_norm p.1).trans (AddCircle.fourier_norm (-n)).le
    · simp only [uncurry, mul_assoc]
  calc ∫ x, AddCircle.fourier (-n) x * K g x
      = ∫ x, ∫ y, AddCircle.fourier (-n) x * (F (x, y) * g y) := by
        simp only [K, integral_const_mul]
    _ = ∫ y, ∫ x, AddCircle.fourier (-n) x * (F (x, y) * g y) := integral_integral_swap int
    _ = ∫ y, κ n * (AddCircle.fourier (-n) y * g y) := by
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        have : ∀ x : S, AddCircle.fourier (-n) x * (F (x, y) * g y) = F (y, x) * AddCircle.fourier (-n) x * g y :=
          fun x => by rw [F_symm x y]; ring
        simp only [this]
        rw [integral_mul_const]
        change K (AddCircle.fourier (-n)) y * g y = _
        rw [K_e, κ_neg, mul_assoc]
    _ = κ n * ∫ y, AddCircle.fourier (-n) y * g y := integral_const_mul _ _

/-- `Kg` is continuous. -/
lemma continuous_K {g : S → ℂ} (hg : Integrable g volume) : Continuous (K g) := by
  have ii (a b : ℝ) : IntervalIntegrable (fun t : ℝ => g t) volume a b := by
    have per : Periodic (fun t : ℝ => g t) 1 := fun t => by simp
    refine per.intervalIntegrable₀ one_ne_zero ?_ a b
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    have := (UnitAddCircle.measurePreserving_mk 0).integrable_comp_of_integrable hg
    rwa [zero_add] at this
  have c := intervalIntegral.continuous_primitive ii 0
  refine continuous_coinduced_dom.2 ?_
  have e : K g ∘ (fun t : ℝ => (t : S)) =
      fun x : ℝ => (∫ t in (0 : ℝ)..(x + 1 / 4), g t) - ∫ t in (0 : ℝ)..(x - 1 / 4), g t := by
    funext x
    rw [comp_apply, K_coe, intervalIntegral.integral_interval_sub_left (ii _ _) (ii _ _)]
  change Continuous (K g ∘ fun t : ℝ => (t : S))
  rw [e]
  exact (c.comp (by fun_prop)).sub (c.comp (by fun_prop))

/-- A continuous function on the circle is `0` if all its coefficients are `0`. -/
lemma eq_zero (h : C(S, ℂ)) (z : ∀ n, AddCircle.fourierCoeff h n = 0) : h = 0 := by
  have e : AddCircle.fourierCoeff h = 0 := funext z
  have s := AddCircle.hasSum_fourier_series_of_summable (f := h) (by rw [e]; exact summable_zero)
  have s' : HasSum (fun _ : ℤ => (0 : C(S, ℂ))) h := by
    convert s using 2 with n
    rw [z n]
    ext x
    simp
  exact s'.unique hasSum_zero

lemma integrable_cont (h : C(S, ℂ)) : Integrable h (AddCircle.haarAddCircle : Measure S) :=
  h.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma coeff_e (m n : ℤ) : AddCircle.fourierCoeff (AddCircle.fourier m : S → ℂ) n = if n = m then 1 else 0 := by
  rw [AddCircle.fourierCoeff_fourier, Pi.single_apply]

/-- If `Kg = g/π`, then `g = ĝ(1) e₁ + ĝ(-1) e₋₁`. -/
lemma eigen {g : S → ℂ} (hg : Integrable g volume) (h : K g =ᵐ[volume] fun x => (1 / π : ℂ) * g x) :
    g =ᵐ[volume] fun x => AddCircle.fourierCoeff g 1 * AddCircle.fourier 1 x + AddCircle.fourierCoeff g (-1) * AddCircle.fourier (-1) x := by
  have p0 : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  -- `g = π Kg` is continuous after a change on a set of measure `0`
  let G : C(S, ℂ) := ⟨fun x => π * K g x, (continuous_K hg).const_mul _⟩
  have hG : g =ᵐ[volume] G := by
    filter_upwards [h] with x hx
    change g x = π * K g x
    rw [hx]
    field_simp
  have cG (n : ℤ) : AddCircle.fourierCoeff G n = AddCircle.fourierCoeff g n := by
    refine congrFun (AddCircle.fourierCoeff_congr_ae ?_) n
    rw [haar_eq]
    exact hG.symm
  -- compare the coefficients of both sides
  have rel (n : ℤ) : AddCircle.fourierCoeff g n = π * (κ n * AddCircle.fourierCoeff g n) := by
    rw [← coeff_K hg, ← AddCircle.fourierCoeff_const_mul, ← cG]
    rfl
  have van (n : ℤ) (h1 : n ≠ 1) (h2 : n ≠ -1) : AddCircle.fourierCoeff g n = 0 := by
    by_contra q
    have r := rel n
    have : (π * κ n : ℂ) = 1 := mul_right_cancel₀ q (by rw [one_mul, mul_assoc]; exact r.symm)
    refine κ_ne h1 h2 ?_
    rw [eq_div_iff Real.pi_ne_zero, mul_comm]
    exact_mod_cast this
  let P : C(S, ℂ) := AddCircle.fourierCoeff g 1 • AddCircle.fourier 1 + AddCircle.fourierCoeff g (-1) • AddCircle.fourier (-1)
  have cP (n : ℤ) : AddCircle.fourierCoeff P n =
      AddCircle.fourierCoeff g 1 * (if n = 1 then 1 else 0) + AddCircle.fourierCoeff g (-1) * (if n = -1 then 1 else 0) := by
    have := AddCircle.fourierCoeff_add (integrable_cont (AddCircle.fourierCoeff g 1 • AddCircle.fourier 1))
      (integrable_cont (AddCircle.fourierCoeff g (-1) • AddCircle.fourier (-1)))
    rw [← coeff_e, ← coeff_e, ← AddCircle.fourierCoeff_const_mul, ← AddCircle.fourierCoeff_const_mul]
    exact congrFun this n
  have z : G + (-1 : ℂ) • P = 0 := by
    refine eq_zero _ fun n => ?_
    have a := congrFun (AddCircle.fourierCoeff_add (integrable_cont G) (integrable_cont ((-1 : ℂ) • P))) n
    have b := AddCircle.fourierCoeff_const_mul (T := 1) P (-1) n
    refine a.trans ?_
    change AddCircle.fourierCoeff G n + AddCircle.fourierCoeff (fun x => (-1 : ℂ) * P x) n = 0
    rw [b, cG, cP]
    by_cases h1 : n = 1
    · subst h1; simp
    · by_cases h2 : n = -1
      · subst h2; simp
      · rw [van n h1 h2]; simp [h1, h2]
  filter_upwards [hG] with x hx
  have := DFunLike.congr_fun z x
  change G x + (-1 : ℂ) * (AddCircle.fourierCoeff g 1 * AddCircle.fourier 1 x + AddCircle.fourierCoeff g (-1) * AddCircle.fourier (-1) x) = 0 at this
  rw [hx]
  linear_combination this

lemma K_congr {f g : S → ℂ} (h : f =ᵐ[volume] g) (x : S) : K f x = K g x := by
  refine integral_congr_ae ?_
  filter_upwards [h] with y hy
  rw [hy]

/-- The functions `a e₁ + b e₋₁` belong to the eigenspace. -/
lemma K_plane (a b : ℂ) (x : S) : K (fun x => a * AddCircle.fourier 1 x + b * AddCircle.fourier (-1) x) x =
    (1 / π : ℂ) * (a * AddCircle.fourier 1 x + b * AddCircle.fourier (-1) x) := by
  have i (n : ℤ) (c : ℂ) : Integrable (fun y : S => c * (F (x, y) * AddCircle.fourier n y)) volume := by
    refine Integrable.const_mul ?_ c
    have := integrable_cont (AddCircle.fourier n)
    rw [haar_eq] at this
    exact this.bdd_mul (c := 1) (measurable_F.comp measurable_prodMk_left).aestronglyMeasurable
      (ae_of_all _ fun y => norm_F _)
  have e : K (fun x => a * AddCircle.fourier 1 x + b * AddCircle.fourier (-1) x) x =
      a * K (AddCircle.fourier 1) x + b * K (AddCircle.fourier (-1)) x := by
    simp only [K]
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (i 1 a) (i (-1) b)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    ring
  rw [e, K_e, K_e, κ_neg, κ_one]
  push_cast
  ring

/-! ### Cosine and sine, and the rotation -/

/-- The function `cos 2πx` on the circle. -/
def C (x : S) : ℝ := (AddCircle.fourier 1 x : ℂ).re

/-- The function `sin 2πx` on the circle. -/
def D (x : S) : ℝ := (AddCircle.fourier 1 x : ℂ).im

lemma e_one (x : ℝ) : (AddCircle.fourier 1 (x : S) : ℂ) = Complex.exp ((2 * π * x : ℝ) * Complex.I) := by
  rw [AddCircle.fourier_coe_apply]
  congr 1
  push_cast
  ring

lemma C_coe (x : ℝ) : C x = Real.cos (2 * π * x) := by rw [C, e_one, Complex.exp_ofReal_mul_I_re]

lemma D_coe (x : ℝ) : D x = Real.sin (2 * π * x) := by rw [D, e_one, Complex.exp_ofReal_mul_I_im]

lemma e_pos (x : S) : (AddCircle.fourier 1 x : ℂ) = C x + D x * Complex.I := (Complex.re_add_im _).symm

lemma e_neg (x : S) : (AddCircle.fourier (-1) x : ℂ) = C x - D x * Complex.I := by
  rw [AddCircle.fourier_neg, e_pos, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
  ring

lemma continuous_C : Continuous C := Complex.continuous_re.comp (AddCircle.fourier 1).continuous

lemma continuous_D : Continuous D := Complex.continuous_im.comp (AddCircle.fourier 1).continuous

/-- The plane is also spanned by the cosine and the sine. -/
lemma same_plane (g : S → ℂ) :
    (∃ a b : ℂ, g =ᵐ[volume] fun x => a * AddCircle.fourier 1 x + b * AddCircle.fourier (-1) x) ↔
      ∃ a b : ℂ, g =ᵐ[volume] fun x => a * C x + b * D x := by
  constructor
  · rintro ⟨a, b, h⟩
    refine ⟨a + b, (a - b) * Complex.I, h.trans (ae_of_all _ fun x => ?_)⟩
    simp only [e_pos, e_neg]
    ring
  · rintro ⟨a, b, h⟩
    refine ⟨(a - b * Complex.I) / 2, (a + b * Complex.I) / 2, h.trans (ae_of_all _ fun x => ?_)⟩
    simp only [e_pos, e_neg]
    linear_combination (b * D x) * Complex.I_sq

lemma C_turn (α : ℝ) (x : S) :
    C (R α x) = Real.cos (2 * π * α) * C x - Real.sin (2 * π * α) * D x := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
  change C ((x : S) + (α : S)) = _ * C (x : S) - _ * D (x : S)
  rw [← AddCircle.coe_add, C_coe, C_coe, D_coe, mul_add, Real.cos_add]
  ring

lemma D_turn (α : ℝ) (x : S) :
    D (R α x) = Real.sin (2 * π * α) * C x + Real.cos (2 * π * α) * D x := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
  change D ((x : S) + (α : S)) = _ * C (x : S) + _ * D (x : S)
  rw [← AddCircle.coe_add, D_coe, C_coe, D_coe, mul_add, Real.sin_add]
  ring

/-- The angle `2πα` is no multiple of `π`. -/
lemma angle {α : ℝ} (hα : Irrational α) (k : ℤ) : 2 * π * α ≠ k * π := by
  intro h
  have : α = ((k / 2 : ℚ) : ℝ) := by
    push_cast
    have := mul_right_cancel₀ Real.pi_ne_zero (show (2 * α) * π = k * π by linarith)
    linarith
  exact hα ⟨_, this.symm⟩

/-- No real function of the plane except `0` is only multiplied by a number. -/
lemma no_multiple {α : ℝ} (hα : Irrational α) {a b : ℝ} {l : ℂ}
    (h : ∀ᵐ x : S, ((a * C (R α x) + b * D (R α x) : ℝ) : ℂ) = l * (a * C x + b * D x : ℝ)) :
    a = 0 ∧ b = 0 := by
  have cR : Continuous (R α) := by unfold R; fun_prop
  have cC := continuous_C
  have cD := continuous_D
  have all := (Continuous.ae_eq_iff_eq (volume : Measure S) (by fun_prop) (by fun_prop)).1 h
  have C0 : C ((0 : ℝ) : S) = 1 := by rw [C_coe]; simp
  have D0 : D ((0 : ℝ) : S) = 0 := by rw [D_coe]; simp
  have q : 2 * π * (1 / 4) = π / 2 := by ring
  have C1 : C ((1 / 4 : ℝ) : S) = 0 := by rw [C_coe, q, Real.cos_pi_div_two]
  have D1 : D ((1 / 4 : ℝ) : S) = 1 := by rw [D_coe, q, Real.sin_pi_div_two]
  have h0 := congrFun all ((0 : ℝ) : S)
  have h1 := congrFun all ((1 / 4 : ℝ) : S)
  simp only [C_turn, D_turn, C0, D0, C1, D1] at h0 h1
  have s : Real.sin (2 * π * α) ≠ 0 := fun z => by
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 z
    exact angle hα k hk.symm
  have key : Real.sin (2 * π * α) * (a ^ 2 + b ^ 2) = 0 := by
    have : ((Real.sin (2 * π * α) * (a ^ 2 + b ^ 2) : ℝ) : ℂ) = 0 := by
      push_cast at h0 h1 ⊢
      linear_combination (b : ℂ) * h0 - (a : ℂ) * h1
    exact_mod_cast this
  have sq := (mul_eq_zero.1 key).resolve_left s
  constructor <;> nlinarith [sq_nonneg a, sq_nonneg b]

/-- The functions `e₁` and `e₋₁` are multiplied by `e^{2πiα}` and `e^{-2πiα}`. -/
lemma e_turn (α : ℝ) (x : S) :
    (AddCircle.fourier 1 (R α x) : ℂ) = Complex.exp (2 * π * Complex.I * α) * AddCircle.fourier 1 x ∧
    (AddCircle.fourier (-1) (R α x) : ℂ) = Complex.exp (-(2 * π * Complex.I * α)) * AddCircle.fourier (-1) x := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
  change (AddCircle.fourier 1 ((x : S) + (α : S)) : ℂ) = _ * AddCircle.fourier 1 (x : S) ∧
    (AddCircle.fourier (-1) ((x : S) + (α : S)) : ℂ) = _ * AddCircle.fourier (-1) (x : S)
  rw [← AddCircle.coe_add]
  constructor <;> rw [AddCircle.fourier_coe_apply, AddCircle.fourier_coe_apply, ← Complex.exp_add] <;> congr 1 <;>
    push_cast <;> ring

/-! ### The overlaps -/

/-- The arc `[0, 1/2)`. -/
def A : Set S := (fun t : ℝ => (t : S)) '' Ico 0 (1 / 2)

lemma mem_A {y : ℝ} (hy : y ∈ Ico (0 : ℝ) 1) : (y : S) ∈ A ↔ y < 1 / 2 := by
  constructor
  · rintro ⟨t, ht, e⟩
    have := congrArg rep e
    simp only at this
    rw [rep_coe hy, rep_coe ⟨ht.1, by linarith [ht.2]⟩] at this
    linarith [ht.2]
  · exact fun h => ⟨y, ⟨hy.1, h⟩, rfl⟩

lemma measurableSet_A : MeasurableSet A := by
  have : A = rep ⁻¹' Iio (1 / 2) := by
    ext y
    rw [← coe_rep y, mem_A (rep_mem y), mem_preimage, coe_rep, mem_Iio]
  rw [this]
  exact measurable_rep measurableSet_Iio

lemma norm_low {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) : ‖(t : S)‖ = t := by
  rw [(AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).2, abs_of_nonneg h0]
  rwa [abs_of_nonneg h0, abs_one]

lemma norm_high {t : ℝ} (h0 : 1 / 2 ≤ t) (h1 : t ≤ 1) : ‖(t : S)‖ = 1 - t := by
  have : (t : S) = ((t - 1 : ℝ) : S) := by
    rw [AddCircle.coe_sub, AddCircle.coe_period, sub_zero]
  have a : |t - 1| = 1 - t := by rw [abs_of_nonpos (by linarith)]; ring
  rw [this, (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).2, a]
  rw [a, abs_one]
  linarith

/-- The arc and the arc turned back by `t` have an overlap of the length `1/2 - ‖t‖`. -/
lemma overlap (s : S) : volume.real ((fun x => x + s) ⁻¹' A ∩ A) = 1 / 2 - ‖s‖ := by
  obtain ⟨t, ht, rfl⟩ : ∃ t ∈ Ico (0 : ℝ) 1, (t : S) = s := ⟨rep s, rep_mem s, coe_rep s⟩
  have m : MeasurableSet ((fun x => x + (t : S)) ⁻¹' A ∩ A) :=
    ((measurable_add_const _) measurableSet_A).inter measurableSet_A
  have null : ({0, 1} : Set ℝ).Countable := by simp
  have mem {x : ℝ} (h0 : x ≠ 0) (h1 : x ≠ 1) :
      (((x : S) + (t : S) ∈ A ∧ (x : S) ∈ A) ∧ x ∈ Ioc (0 : ℝ) (0 + 1)) ↔
        x ∈ Ico (0 : ℝ) (1 / 2) ∧ ((x + t : ℝ) : S) ∈ A := by
    rw [← AddCircle.coe_add]
    constructor
    · rintro ⟨⟨a, b⟩, c, d⟩
      exact ⟨⟨c.le, (mem_A ⟨c.le, lt_of_le_of_ne (by linarith) h1⟩).1 b⟩, a⟩
    · rintro ⟨⟨a, b⟩, c⟩
      exact ⟨⟨c, (mem_A ⟨a, by linarith⟩).2 b⟩, lt_of_le_of_ne a h0.symm, by linarith⟩
  rw [Measure.real, AddCircle.add_projection_respects_measure 1 0 m]
  rcases le_or_gt t (1 / 2) with h | h
  · rw [norm_low ht.1 h]
    have e : volume (((↑) : ℝ → S) ⁻¹' ((fun x => x + (t : S)) ⁻¹' A ∩ A) ∩ Ioc (0 : ℝ) (0 + 1)) =
        volume (Ico (0 : ℝ) (1 / 2 - t)) := by
      refine measure_congr ?_
      filter_upwards [null.ae_notMem volume] with x hx
      simp only [mem_insert_iff, mem_singleton_iff, not_or] at hx
      refine (mem hx.1 hx.2).trans ⟨fun q => ⟨q.1.1, ?_⟩, fun q => ?_⟩
      · have := (mem_A ⟨by linarith [q.1.1, ht.1], by linarith [q.1.2]⟩).1 q.2
        linarith
      · exact ⟨⟨q.1, by linarith [q.2, ht.1]⟩,
          (mem_A ⟨by linarith [q.1, ht.1], by linarith [q.2]⟩).2 (by linarith [q.2])⟩
    rw [e, Real.volume_Ico, ENNReal.toReal_ofReal] <;> linarith
  · rw [norm_high h.le ht.2.le]
    have e : volume (((↑) : ℝ → S) ⁻¹' ((fun x => x + (t : S)) ⁻¹' A ∩ A) ∩ Ioc (0 : ℝ) (0 + 1)) =
        volume (Ico (1 - t) (1 / 2)) := by
      refine measure_congr ?_
      filter_upwards [null.ae_notMem volume] with x hx
      simp only [mem_insert_iff, mem_singleton_iff, not_or] at hx
      have back : ((x + t : ℝ) : S) = ((x + t - 1 : ℝ) : S) := by
        rw [AddCircle.coe_sub (p := (1 : ℝ)) (x + t) 1, AddCircle.coe_period, sub_zero]
      refine (mem hx.1 hx.2).trans ⟨fun q => ⟨?_, q.1.2⟩, fun q => ?_⟩
      · by_contra! n
        have := (mem_A ⟨by linarith [q.1.1, ht.1], by linarith⟩).1 q.2
        linarith [q.1.1]
      · refine ⟨⟨by linarith [q.1, ht.2], q.2⟩, ?_⟩
        rw [back]
        exact (mem_A ⟨by linarith [q.1], by linarith [q.2, ht.2]⟩).2 (by linarith [q.2, ht.2])
    rw [e, Real.volume_Ico, ENNReal.toReal_ofReal]
    linarith

lemma R_iterate (α : ℝ) (i : ℕ) : (R α)^[i] = fun x => x + ((i * α : ℝ) : S) := by
  induction i with
  | zero => funext x; simp
  | succ i ih =>
    funext x
    rw [iterate_succ_apply', ih, R]
    push_cast
    rw [add_mul, one_mul, AddCircle.coe_add, add_assoc]

lemma overlap_iterate (α : ℝ) (i : ℕ) :
    volume.real ((R α)^[i] ⁻¹' A ∩ A) = 1 / 2 - ‖((i * α : ℝ) : S)‖ := by
  rw [R_iterate, overlap]

/-- The multiples of `α` are spread evenly: the averages of a continuous `h` tend to its integral. -/
lemma averages {α : ℝ} (hα : Irrational α) {h : S → ℝ} (hh : Continuous h) :
    Tendsto (fun N : ℕ => (∑ i ∈ Finset.range N, h ((i * α : ℝ) : S)) / N) atTop
      (𝓝 (∫ t in (0 : ℝ)..1, h t)) := by
  have := Divide.averages hα (fun p => h p.1) (hh.comp continuous_fst) (0, 0)
  simpa only [Divide.diagonal_iterate, zero_add] using this

/-- An integral over `[0, 1]` in four parts, on each of which the function is `c + d t`. -/
lemma four {f : ℝ → ℝ} (hf : Continuous f) (c d : Fin 4 → ℝ)
    (h : ∀ j : Fin 4, ∀ t ∈ Icc ((j : ℝ) / 4) ((j + 1 : ℝ) / 4), f t = c j + d j * t) :
    ∫ t in (0 : ℝ)..1, f t = ∑ j : Fin 4, (c j / 4 + d j * (2 * j + 1) / 32) := by
  have one (j : Fin 4) : ∫ t in ((j : ℝ) / 4)..((j + 1 : ℝ) / 4), f t =
      c j / 4 + d j * (2 * j + 1) / 32 := by
    have e : EqOn f (fun t => c j + d j * t) (uIcc ((j : ℝ) / 4) ((j + 1 : ℝ) / 4)) := by
      rw [uIcc_of_le (by linarith)]
      exact h j
    have i : IntervalIntegrable (fun t : ℝ => d j * t) volume ((j : ℝ) / 4) ((j + 1 : ℝ) / 4) :=
      (continuous_const.mul continuous_id).intervalIntegrable _ _
    rw [intervalIntegral.integral_congr e, intervalIntegral.integral_add intervalIntegrable_const i,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id, smul_eq_mul]
    ring
  have i (a b : ℝ) : IntervalIntegrable f volume a b := hf.intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (i 0 (3 / 4)) (i _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (i 0 (2 / 4)) (i _ (3 / 4)),
    ← intervalIntegral.integral_add_adjacent_intervals (i 0 (1 / 4)) (i _ (2 / 4))]
  have o0 := one 0
  have o1 := one 1
  have o2 := one 2
  have o3 := one 3
  simp only [Fin.sum_univ_four]
  rw [← o0, ← o1, ← o2, ← o3]
  norm_num

lemma continuous_norm_coe : Continuous fun t : ℝ => ‖(t : S)‖ :=
  continuous_norm.comp (AddCircle.continuous_mk' 1)

/-- `∫ ‖t‖ dt = 1/4`. -/
lemma integral_norm : ∫ t in (0 : ℝ)..1, ‖(t : S)‖ = 1 / 4 := by
  rw [four continuous_norm_coe ![0, 0, 1, 1] ![1, 1, -1, -1]]
  · simp [Fin.sum_univ_four]
    norm_num
  · intro j t ht
    fin_cases j <;> norm_num at ht ⊢
    · exact norm_low (by linarith [ht.1]) (by linarith [ht.2])
    · exact norm_low (by linarith [ht.1]) (by linarith [ht.2])
    · rw [norm_high (by linarith [ht.1]) (by linarith [ht.2])]; ring
    · rw [norm_high (by linarith [ht.1]) (by linarith [ht.2])]; ring

/-- `∫ |1/4 - ‖t‖| dt = 1/8`. -/
lemma integral_dev : ∫ t in (0 : ℝ)..1, |1 / 4 - ‖(t : S)‖| = 1 / 8 := by
  have c : Continuous fun t : ℝ => |1 / 4 - ‖(t : S)‖| := (continuous_const.sub continuous_norm_coe).abs
  rw [four c ![1 / 4, -(1 / 4), 3 / 4, -(3 / 4)]
    ![-1, 1, -1, 1]]
  · simp [Fin.sum_univ_four]
    norm_num
  · intro j t ht
    fin_cases j <;> norm_num at ht ⊢
    · rw [norm_low (by linarith [ht.1]) (by linarith [ht.2]), abs_of_nonneg (by linarith [ht.2])]; ring
    · rw [norm_low (by linarith [ht.1]) (by linarith [ht.2]), abs_of_nonpos (by linarith [ht.1])]; ring
    · rw [norm_high (by linarith [ht.1]) (by linarith [ht.2]), abs_of_nonpos (by linarith [ht.2])]; ring
    · rw [norm_high (by linarith [ht.1]) (by linarith [ht.2]), abs_of_nonneg (by linarith [ht.1])]; ring

lemma overlaps_mean {α : ℝ} (hα : Irrational α) :
    Tendsto (fun N : ℕ => (∑ i ∈ Finset.range N, volume.real ((R α)^[i] ⁻¹' A ∩ A)) / N) atTop
      (𝓝 (1 / 4)) := by
  have h := averages hα (h := fun s => 1 / 2 - ‖s‖) (by fun_prop)
  rw [intervalIntegral.integral_sub (by simp) (continuous_norm_coe.intervalIntegrable _ _),
    integral_norm, intervalIntegral.integral_const, smul_eq_mul,
    show ((1 : ℝ) - 0) * (1 / 2) - 1 / 4 = 1 / 4 by norm_num] at h
  simpa only [overlap_iterate] using h

lemma overlaps_dev {α : ℝ} (hα : Irrational α) :
    Tendsto (fun N : ℕ => (∑ i ∈ Finset.range N, |volume.real ((R α)^[i] ⁻¹' A ∩ A) - 1 / 4|) / N)
      atTop (𝓝 (1 / 8)) := by
  have h := averages hα (h := fun s => |1 / 4 - ‖s‖|) (by fun_prop)
  rw [integral_dev] at h
  simp only [overlap_iterate]
  refine h.congr fun N => ?_
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  ring

/-- `ana.orbit-means.eg-band`. Let `α` be irrational and `R(x) = x + α` on `ℝ/ℤ`.
*The band.* The set `E` of the pairs with a distance less than `1/4` is not changed by `R × R`. Over
each `x` it is an arc of the length `1/2`, so its area is `1/2`, and `R × R` is not ergodic.
*The operator.* Let `(Kg)(x)` be the integral of `F(x,y) g(y)` with the function `F` of `E`; it is the
integral of `g` from `x - 1/4` to `x + 1/4`. Then `K eₙ = κₙ eₙ`, with the stated values and bounds. A
`g` in `L²` has `Kg = g/π` if and only if it is a combination of `e₁` and `e₋₁`, or of `cos 2πx` and
`sin 2πx`.
*The motion.* `R` turns this plane by the angle `2πα`, which is no multiple of `π`; no real function in
it except `0` is only multiplied by a number, but `e₁` and `e₋₁` are.
*The overlaps.* For `A = [0, 1/2)` the overlap of `R⁻ⁱ(A)` and `A` has the length `1/2 - ‖iα‖`. The
averages of these numbers tend to `1/2 - ∫ ‖t‖ dt = 1/4`, and the averages of their distances from `1/4`
tend to `∫ |1/4 - ‖t‖| dt = 1/8`. -/
theorem band {α : ℝ} (hα : Irrational α) :
    (MeasurableSet E ∧ Prod.map (R α) (R α) ⁻¹' E = E ∧
      (∀ x : ℝ, Prod.mk (x : S) ⁻¹' E = (fun t : ℝ => (t : S)) '' Ioo (x - 1 / 4) (x + 1 / 4)) ∧
      (∀ x : S, volume (Prod.mk x ⁻¹' E) = ENNReal.ofReal (1 / 2)) ∧
      (volume : Measure (S × S)) E = ENNReal.ofReal (1 / 2) ∧
      ¬ ZeroOne (Prod.map (R α) (R α)) (volume : Measure (S × S))) ∧
    ((∀ (g : S → ℂ) (x : ℝ), ∫ y, E.indicator (fun _ => (1 : ℂ)) ((x : S), y) * g y =
        ∫ y in (x - 1 / 4)..(x + 1 / 4), g y) ∧
      (∀ g : S → ℂ, MemLp g 2 volume → Continuous (K g)) ∧
      (∀ (n : ℤ) (x : S), K (AddCircle.fourier n) x = κ n * AddCircle.fourier n x) ∧
      κ 0 = 1 / 2 ∧ (∀ n : ℤ, n ≠ 0 → κ n = Real.sin (π * n / 2) / (π * n)) ∧
      κ 1 = 1 / π ∧ κ (-1) = 1 / π ∧ κ 2 = 0 ∧ κ (-2) = 0 ∧
      (∀ n : ℤ, n ≠ 0 → n ≠ 1 → n ≠ -1 → |κ n| ≤ 1 / (3 * π)) ∧
      ∀ g : S → ℂ, MemLp g 2 volume →
        ((K g =ᵐ[volume] fun x => (1 / π : ℂ) * g x) ↔
          ∃ a b : ℂ, g =ᵐ[volume] fun x => a * AddCircle.fourier 1 x + b * AddCircle.fourier (-1) x) ∧
        ((K g =ᵐ[volume] fun x => (1 / π : ℂ) * g x) ↔
          ∃ a b : ℂ, g =ᵐ[volume] fun x => a * C x + b * D x)) ∧
    ((∀ x : ℝ, C x = Real.cos (2 * π * x) ∧ D x = Real.sin (2 * π * x)) ∧
      (∀ x : S, C (R α x) = Real.cos (2 * π * α) * C x - Real.sin (2 * π * α) * D x ∧
        D (R α x) = Real.sin (2 * π * α) * C x + Real.cos (2 * π * α) * D x) ∧
      (∀ k : ℤ, 2 * π * α ≠ k * π) ∧
      (∀ (a b : ℝ) (l : ℂ), (∀ᵐ x : S, ((a * C (R α x) + b * D (R α x) : ℝ) : ℂ) =
        l * (a * C x + b * D x : ℝ)) → a = 0 ∧ b = 0) ∧
      ∀ x : S, (AddCircle.fourier 1 (R α x) : ℂ) = Complex.exp (2 * π * Complex.I * α) * AddCircle.fourier 1 x ∧
        (AddCircle.fourier (-1) (R α x) : ℂ) = Complex.exp (-(2 * π * Complex.I * α)) * AddCircle.fourier (-1) x) ∧
    ((∀ i : ℕ, volume.real ((R α)^[i] ⁻¹' A ∩ A) = 1 / 2 - |i * α - round (i * α)|) ∧
      (∫ t in (0 : ℝ)..1, |t - round t|) = 1 / 4 ∧
      (∫ t in (0 : ℝ)..1, |1 / 4 - (|t - round t|)|) = 1 / 8 ∧
      Tendsto (fun N : ℕ => (∑ i ∈ Finset.range N, volume.real ((R α)^[i] ⁻¹' A ∩ A)) / N) atTop
        (𝓝 (1 / 4)) ∧
      Tendsto (fun N : ℕ => (∑ i ∈ Finset.range N, |volume.real ((R α)^[i] ⁻¹' A ∩ A) - 1 / 4|) / N)
        atTop (𝓝 (1 / 8))) := by
  have int {g : S → ℂ} (hg : MemLp g 2 volume) : Integrable g volume := hg.integrable one_le_two
  have space (g : S → ℂ) (hg : MemLp g 2 volume) :
      (K g =ᵐ[volume] fun x => (1 / π : ℂ) * g x) ↔
        ∃ a b : ℂ, g =ᵐ[volume] fun x => a * AddCircle.fourier 1 x + b * AddCircle.fourier (-1) x := by
    refine ⟨fun h => ⟨_, _, eigen (int hg) h⟩, ?_⟩
    rintro ⟨a, b, h⟩
    filter_upwards [h] with x hx
    rw [K_congr h, K_plane, hx]
  refine ⟨⟨measurableSet_E, E_invariant α, section_arc, section_length, area,
      Divide.not_zeroOne measurableSet_E ⟨E_invariant α, area⟩⟩,
    ⟨K_coe, fun g hg => continuous_K (int hg), K_e, ite_eq_left rfl, fun n hn => ite_eq_right hn, κ_one,
      by rw [κ_neg, κ_one], κ_two, by rw [κ_neg, κ_two], fun n => κ_small,
      fun g hg => ⟨space g hg, (space g hg).trans (same_plane g)⟩⟩,
    ⟨fun x => ⟨C_coe x, D_coe x⟩, fun x => ⟨C_turn α x, D_turn α x⟩, angle hα,
      fun a b l => no_multiple hα, e_turn α⟩,
    ⟨fun i => ?_, ?_, ?_, overlaps_mean hα, overlaps_dev hα⟩⟩
  · rw [overlap_iterate, UnitAddCircle.norm_eq]
  · simpa only [UnitAddCircle.norm_eq] using integral_norm
  · simpa only [UnitAddCircle.norm_eq] using integral_dev

end Arche.Lessons.Next.N14Ergodic.Band
