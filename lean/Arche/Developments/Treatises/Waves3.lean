import Arche.Lessons.FourierSeries.Isoperimetric

/-!
Certificates for the treatise "Waves", third part: {isoperimetric}, {uncertainty} and Plancherel's theorem.
-/

open MeasureTheory Filter Topology Set ComplexConjugate
open scoped Real SchwartzMap FourierTransform
noncomputable section
namespace Arche.Developments.Treatises.Waves

/-! ### The roundest shape -/

/-- A closed curve of the length `l`, walked at the speed 1: `z` is the place and `z'` the velocity. -/
structure Cord (l : ℝ) (z z' : ℝ → ℂ) : Prop where
  smooth : ∀ t, HasDerivAt z (z' t) t
  cont : Continuous z'
  closed : Function.Periodic z l
  speed : ∀ t, ‖z' t‖ = 1

/-- "Half of what `z` and `z'` span, added up along the way": the area, counted to the left. -/
def area (l : ℝ) (z z' : ℝ → ℂ) : ℝ := 1/2 * ∫ t in (0:ℝ)..l, (conj (z t) * z' t).im

/-- The share of the wave `e^{2πint/l}` in the curve. For `l = 2π` this is `e^{int}`. -/
def cshare (l : ℝ) (z : ℝ → ℂ) (n : ℤ) : ℂ :=
  1/l * ∫ t in (0:ℝ)..l, z t * Complex.exp (-(2 * π * n * t / l) * Complex.I)

section
open Arche.Lessons.FourierSeries.Smooth Arche.Lessons.FourierSeries.Wirtinger
variable {l : ℝ} {z z' : ℝ → ℂ}

lemma Cord.closed' (h : Cord l z z') : Function.Periodic z' l := by
  intro t
  have a := (h.smooth (t+l)).comp_add_const t l
  rw [show (fun x => z (x+l)) = z from funext h.closed] at a
  exact a.unique (h.smooth t)

/-- The curve on the circle of the length 1. -/
def on (l : ℝ) (z : ℝ → ℂ) (c : Continuous z) (p : Function.Periodic z l) (k : ℂ) : F where
  toFun := Function.Periodic.lift (f := fun x => k * z (l*x)) (c := 1) (fun x => by
    simp only [mul_add, mul_one, p (l*x)])
  continuous_toFun := continuous_quot_lift _ (by fun_prop)

lemma on_coe (c : Continuous z) (p : Function.Periodic z l) (k : ℂ) (x : ℝ) :
    on l z c p k (x : T) = k * z (l*x) := rfl

lemma Cord.c (h : Cord l z z') : Continuous z := continuous_iff_continuousAt.mpr fun t => (h.smooth t).continuousAt

lemma Cord.D (h : Cord l z z') : D (on l z h.c h.closed 1) (on l z' h.cont h.closed' l) := by
  intro x
  have a : HasDerivAt (fun x : ℝ => l * x) l x := by simpa using (hasDerivAt_id x).const_mul l
  have b := (h.smooth (l*x)).scomp x a
  simp only [on_coe, one_mul]
  exact b.congr_deriv (by simp)

lemma stretch (hl : 0 < l) (g : ℝ → ℂ) : (∫ x in (0:ℝ)..1, g (l*x)) = 1/l * ∫ t in (0:ℝ)..l, g t := by
  rw [intervalIntegral.integral_comp_mul_left _ hl.ne', mul_zero, mul_one, Complex.real_smul]
  push_cast; rw [one_div]

lemma on_share (hl : 0 < l) (c : Continuous z) (p : Function.Periodic z l) (k : ℂ) (n : ℤ) :
    a (on l z c p k) n = k * cshare l z n := by
  rw [a, AddCircle.fourierCoeff_eq_intervalIntegral _ _ 0]
  simp only [one_div, inv_one, one_smul, zero_add, smul_eq_mul]
  rw [cshare, mul_left_comm, ← intervalIntegral.integral_const_mul,
    ← stretch hl (fun t => k * (z t * Complex.exp (-(2 * π * n * t / l) * Complex.I)))]
  refine intervalIntegral.integral_congr fun x _ => ?_
  have l0 : (l:ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  simp only [on_coe, AddCircle.fourier_coe_apply]
  rw [mul_comm, mul_assoc]
  congr 3
  push_cast; field_simp

lemma circle_integral (g : T → ℝ) : (∫ x, g x ∂μ) = ∫ x in (0:ℝ)..1, g x := by
  have := AddCircle.integral_haarAddCircle (T := 1) (f := g)
  rw [this, ← AddCircle.intervalIntegral_preimage 1 0 g]; simp

lemma on_area (hl : 0 < l) (h : Cord l z z') :
    Arche.Lessons.FourierSeries.Isoperimetric.area (on l z h.c h.closed 1) (on l z' h.cont h.closed' l) =
      area l z z' := by
  rw [Arche.Lessons.FourierSeries.Isoperimetric.area, area, circle_integral]
  congr 1
  simp only [on_coe]
  have : (∫ x in (0:ℝ)..1, l * (conj (z (l*x)) * z' (l*x)).im) = ∫ t in (0:ℝ)..l, (conj (z t) * z' t).im := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left (fun t => (conj (z t) * z' t).im) hl.ne', mul_zero, mul_one,
      smul_eq_mul, mul_inv_cancel_left₀ hl.ne']
  rw [← this]
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only [one_mul]
  rw [mul_assoc, Complex.im_ofReal_mul, mul_comm (z' _)]

/-- "Every closed curve is drawn by circles carried on circles": the sum of the waves is the curve. -/
lemma Cord.sum (hl : 0 < l) (h : Cord l z z') (t : ℝ) :
    HasSum (fun n : ℤ => cshare l z n * Complex.exp (2 * π * n * t / l * Complex.I)) (z t) := by
  have s := hasSum_apply (absolute h.D).2 ((t/l : ℝ) : T)
  simp only [on_share hl, on_coe, one_mul, smul_apply, smul_eq_mul, e, AddCircle.fourier_coe_apply] at s
  rw [show l * (t/l) = t by field_simp] at s
  convert s using 3 with n
  push_cast; ring_nf

lemma Cord.energy (hl : 0 < l) (h : Cord l z z') :
    HasSum (fun n : ℤ => (n:ℝ)^2 * ‖cshare l z n‖^2) (l^2 / (4 * π^2)) := by
  have w := (weighted h.D).mul_left (1/(4*π^2))
  have : Arche.Lessons.FourierSeries.Wirtinger.energy (on l z' h.cont h.closed' l) = l^2 := by
    simp only [Arche.Lessons.FourierSeries.Wirtinger.energy, circle_integral (fun x => ‖on l z' h.cont h.closed' l x‖^2), on_coe,
      norm_mul, h.speed]
    simp
  rw [this] at w
  convert w using 1
  · funext n
    rw [on_share hl, one_mul]
    have := Real.pi_ne_zero
    field_simp
  · ring

lemma Cord.areas (hl : 0 < l) (h : Cord l z z') :
    HasSum (fun n : ℤ => π * (n:ℝ) * ‖cshare l z n‖^2) (area l z z') := by
  have := Arche.Lessons.FourierSeries.Isoperimetric.areaSeries h.D
  simpa only [on_area hl h, on_share hl, one_mul] using this

lemma Cord.best (hl : 0 < l) (h : Cord l z z') : area l z z' ≤ l^2 / (4*π) ∧
    (area l z z' = l^2 / (4*π) ↔ ∃ c r : ℂ, ‖r‖ = l/(2*π) ∧
      ∀ t, z t = c + r * Complex.exp (2 * π * t / l * Complex.I)) := by
  have p := Real.pi_pos
  have iso := Arche.Lessons.FourierSeries.Isoperimetric.isoperimetric (l := l) h.D (fun x => by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [on_coe, norm_mul, h.speed, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hl])
  rw [on_area hl h] at iso
  refine ⟨by rw [le_div_iff₀ (by positivity)]; linarith [iso.1], ?_⟩
  rw [eq_div_iff (by positivity), mul_comm, iso.2 hl]
  refine exists_congr fun c => exists_congr fun r => ?_
  rw [and_comm]
  refine and_congr_right fun _ => ⟨fun he t => ?_, fun he => ?_⟩
  · have := congrArg (fun f : F => f ((t/l : ℝ) : T)) he
    simp only [on_coe, one_mul, add_apply, smul_apply, smul_eq_mul, e, AddCircle.fourier_coe_apply] at this
    rw [show l * (t/l) = t by field_simp] at this
    rw [this]; push_cast; simp; ring_nf; simp
  · ext x
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
    change on l z h.c h.closed 1 (x : T) = (c • e 0 + r • e 1) (x : T)
    simp only [on_coe, one_mul, add_apply, smul_apply, smul_eq_mul, e, AddCircle.fourier_coe_apply, he]
    have l0 : (l:ℂ) ≠ 0 := by exact_mod_cast hl.ne'
    push_cast; simp; field_simp; simp
end

/-- {isoperimetric} The steps of the proof and the theorem, for a cord of the length `2π`: the curve is
the sum of its waves; `∑ n²|c_n|² = 1`; `A = π ∑ n|c_n|²`; `n² ≥ n` for every whole number, with equality
only for 0 and 1; `A ≤ π`; and equality holds for the circles `c₀ + c₁e^{it}` and for nothing else.
Last, "a cord of length `ℓ` encloses at most `ℓ²/4π`", again with equality only for circles. -/
theorem isoperimetric :
    (∀ z z' : ℝ → ℂ, Cord (2*π) z z' →
      (∀ t : ℝ, HasSum (fun n : ℤ => cshare (2*π) z n * Complex.exp (n * t * Complex.I)) (z t)) ∧
      HasSum (fun n : ℤ => (n:ℝ)^2 * ‖cshare (2*π) z n‖^2) 1 ∧
      HasSum (fun n : ℤ => π * (n:ℝ) * ‖cshare (2*π) z n‖^2) (area (2*π) z z') ∧
      area (2*π) z z' ≤ π ∧
      (area (2*π) z z' = π ↔ ∃ c₀ c₁ : ℂ, ‖c₁‖ = 1 ∧ ∀ t : ℝ, z t = c₀ + c₁ * Complex.exp (t * Complex.I))) ∧
    (∀ n : ℤ, n ≤ n^2 ∧ (n^2 = n ↔ n = 0 ∨ n = 1)) ∧
    ∀ (l : ℝ) (z z' : ℝ → ℂ), 0 < l → Cord l z z' → area l z z' ≤ l^2 / (4*π) ∧
      (area l z z' = l^2 / (4*π) ↔ ∃ c r : ℂ, ‖r‖ = l/(2*π) ∧
        ∀ t : ℝ, z t = c + r * Complex.exp (2 * π * t / l * Complex.I)) := by
  have p := Real.pi_pos
  have p0 : (π:ℂ) ≠ 0 := by exact_mod_cast p.ne'
  have l0 : 0 < 2*π := by positivity
  refine ⟨fun z z' h => ⟨fun t => ?_, ?_, h.areas l0, ?_⟩, fun n => ⟨Int.le_self_sq n, ?_⟩,
    fun l z z' hl h => h.best hl⟩
  · convert h.sum l0 t using 4 with n
    push_cast; field_simp
  · have := h.energy l0
    rwa [show (2*π)^2/(4*π^2) = 1 by field_simp; norm_num] at this
  · have := h.best l0
    rw [show (2*π)^2/(4*π) = π by field_simp; norm_num, show 2*π/(2*π) = 1 by field_simp] at this
    refine ⟨this.1, this.2.trans ?_⟩
    have e (t : ℝ) : (2 * π * t / ((2*π : ℝ) : ℂ) : ℂ) = t := by push_cast; field_simp
    simp only [e]
  · rw [show n^2 = n ↔ n * (n-1) = 0 by constructor <;> intro h <;> linarith [sq n, mul_sub n n 1], mul_eq_zero, sub_eq_zero]

/-! ### Short, or pure -/

/-- `V = ∫ x² |f(x)|² dx`. -/
def width (f : ℝ → ℂ) : ℝ := ∫ x, x^2 * ‖f x‖^2

/-- The width about the point `b`. -/
def widthAt (b : ℝ) (f : ℝ → ℂ) : ℝ := ∫ x, (x-b)^2 * ‖f x‖^2

/-- Multiplication by `x`. -/
def X : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) := SchwartzMap.smulLeftCLM ℂ (fun x : ℝ => x)

lemma X_apply (f : 𝓢(ℝ, ℂ)) (x : ℝ) : X f x = x * f x := by
  rw [X, SchwartzMap.smulLeftCLM_apply_apply (by fun_prop)]; simp

lemma sq_int (f : 𝓢(ℝ, ℂ)) : Integrable (fun x => ‖f x‖^2) :=
  (memLp_two_iff_integrable_sq_norm f.continuous.aestronglyMeasurable).mp (f.memLp 2 (by norm_num) volume)

/-- The derivative, with the frequency `b` taken out. -/
def E (b : ℝ) (f : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) := SchwartzMap.derivCLM ℂ ℂ f - (2 * π * Complex.I * b : ℂ) • f

lemma E_apply (b : ℝ) (f : 𝓢(ℝ, ℂ)) (x : ℝ) : E b f x = deriv f x - 2 * π * Complex.I * b * f x := by
  simp [E]

/-- "To differentiate is to multiply the share of `ξ` by `2πiξ`." -/
lemma share_deriv (f : 𝓢(ℝ, ℂ)) (ξ : ℝ) : 𝓕 (SchwartzMap.derivCLM ℂ ℂ f) ξ = 2 * π * Complex.I * ξ * 𝓕 f ξ := by
  have h := congrFun (Real.fourier_deriv f.integrable f.differentiable (SchwartzMap.derivCLM ℂ ℂ f).integrable) ξ
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe,
    show ⇑(SchwartzMap.derivCLM ℂ ℂ f) = deriv f from funext fun x => SchwartzMap.derivCLM_apply ℂ f x, h, smul_eq_mul]

lemma energy (b : ℝ) (f : 𝓢(ℝ, ℂ)) : (∫ x, ‖E b f x‖^2) = 4 * π^2 * widthAt b (𝓕 f : 𝓢(ℝ, ℂ)) := by
  rw [← SchwartzMap.integral_norm_sq_fourier, widthAt, ← integral_const_mul]
  congr 1; funext ξ
  have : 𝓕 (E b f) ξ = 2 * π * Complex.I * (ξ - b : ℝ) * 𝓕 f ξ := by
    rw [E, FourierTransform.fourier_sub, FourierTransform.fourier_smul, sub_apply, smul_apply, share_deriv, smul_eq_mul]
    push_cast; ring
  rw [this]
  simp only [norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_ofNat, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- Integration by parts. -/
lemma parts (b : ℝ) (f : 𝓢(ℝ, ℂ)) : (∫ x, 2 * (conj (X f x) * E b f x).re) = -∫ x, ‖f x‖^2 := by
  let g : 𝓢(ℝ, ℂ) := SchwartzMap.derivCLM ℂ ℂ f
  have i1 : Integrable (fun x => 2 * (conj (X f x) * E b f x).re) := by
    have : Integrable (fun x => conj (X f x) * E b f x) := by
      refine MemLp.integrable_mul (p := 2) (q := 2) ?_ ((E b f).memLp 2 (by norm_num) volume)
      exact ((X f).memLp 2 (by norm_num) volume).star
    exact this.re.const_mul 2
  have d (x : ℝ) : HasDerivAt (fun x => x * ‖f x‖^2) (‖f x‖^2 + 2 * (conj (X f x) * E b f x).re) x := by
    have h := (hasDerivAt_id x).mul ((f.differentiable x).hasDerivAt.norm_sq)
    refine h.congr_deriv ?_
    rw [E_apply, X_apply, Complex.inner]
    simp only [id, one_mul, map_mul, Complex.conj_ofReal, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.re_ofNat, Complex.im_ofNat]
    ring
  have i2 : Integrable (fun x => x * ‖f x‖^2) := by
    have : Integrable (fun x => conj (f x) * X f x) :=
      MemLp.integrable_mul (p := 2) (q := 2) (f.memLp 2 (by norm_num) volume).star ((X f).memLp 2 (by norm_num) volume)
    refine this.re.congr (Eventually.of_forall fun x => ?_)
    simp only [X_apply]
    rw [show conj (f x) * (x * f x) = x * (f x * conj (f x)) by ring, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_mul]
    rfl
  have h := integral_eq_zero_of_hasDerivAt_of_integrable d ((sq_int f).add i1) i2
  rw [integral_add (sq_int f) i1] at h
  linarith

/-- The square `|f' - 2πib f + s x f|²` added up. -/
lemma square (b : ℝ) (f : 𝓢(ℝ, ℂ)) (s : ℝ) : (∫ x, ‖E b f x + s * X f x‖^2) =
    4 * π^2 * widthAt b (𝓕 f : 𝓢(ℝ, ℂ)) - s * (∫ x, ‖f x‖^2) + s^2 * width f := by
  have e (x : ℝ) : ‖E b f x + s * X f x‖^2 =
      ‖E b f x‖^2 + s * (2 * (conj (X f x) * E b f x).re) + s^2 * ‖X f x‖^2 := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
    ring
  have i1 : Integrable (fun x => 2 * (conj (X f x) * E b f x).re) := by
    have : Integrable (fun x => conj (X f x) * E b f x) :=
      MemLp.integrable_mul (p := 2) (q := 2) ((X f).memLp 2 (by norm_num) volume).star ((E b f).memLp 2 (by norm_num) volume)
    exact this.re.const_mul 2
  have i2 : Integrable (fun x => ‖E b f x‖^2 + s * (2 * (conj (X f x) * E b f x).re)) :=
    (sq_int _).add (i1.const_mul s)
  simp only [e]
  rw [integral_add i2 ((sq_int _).const_mul _), integral_add (sq_int _) (i1.const_mul s), integral_const_mul s, integral_const_mul (s^2), parts, energy]
  have : (∫ x, ‖X f x‖^2) = width f := by
    unfold width; congr 1; funext x
    rw [X_apply, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [this]; ring

lemma heisenberg (b : ℝ) (f : 𝓢(ℝ, ℂ)) (one : (∫ x, ‖f x‖^2) = 1) :
    1 / (4*π) ≤ √(width f) * √(widthAt b (𝓕 f : 𝓢(ℝ, ℂ))) ∧
    (√(width f) * √(widthAt b (𝓕 f : 𝓢(ℝ, ℂ))) = 1 / (4*π) ↔
      ∃ (A : ℂ) (c : ℝ), 0 < c ∧ ∀ x : ℝ, f x = A * Complex.exp (2 * π * b * x * Complex.I - c * x^2)) := by
  have p := Real.pi_pos
  set V := width f with hV
  set W := widthAt b (𝓕 f : 𝓢(ℝ, ℂ)) with hW
  have V0' : 0 ≤ V := integral_nonneg fun x => by positivity
  have W0 : 0 ≤ W := integral_nonneg fun x => by positivity
  have sq (s : ℝ) := square b f s
  simp only [one, ← hV, ← hW, mul_one] at sq
  have pos (s : ℝ) : 0 ≤ 4 * π^2 * W - s + s^2 * V := by
    rw [← sq]; exact integral_nonneg fun x => by positivity
  have V0 : 0 < V := by
    refine V0'.lt_of_ne fun h => ?_
    have := pos (4 * π^2 * W + 1)
    rw [← h] at this; linarith
  have eq1 : 4 * π^2 * W - 1/(2*V) + (1/(2*V))^2 * V = (16 * π^2 * (V*W) - 1) / (4*V) := by field_simp; ring
  have key : 1 ≤ 16 * π^2 * (V*W) := by
    have := pos (1/(2*V))
    rw [eq1, le_div_iff₀ (by positivity)] at this; linarith
  have rt : √V * √W = √(V*W) := (Real.sqrt_mul V0' W).symm
  have r2 : 1/(4*π) = √((1/(4*π))^2) := (Real.sqrt_sq (by positivity)).symm
  constructor
  · rw [rt, r2]
    refine Real.sqrt_le_sqrt ?_
    rw [div_pow, one_pow, div_le_iff₀ (by positivity)]; linarith
  have iff1 : √V * √W = 1/(4*π) ↔ 16 * π^2 * (V*W) = 1 := by
    rw [rt, r2, Real.sqrt_inj (by positivity) (by positivity), div_pow, one_pow, eq_div_iff (by positivity)]
    constructor <;> intro h <;> linarith
  rw [iff1]
  constructor
  · intro h
    have z : (∫ x, ‖E b f x + (1/(2*V) : ℝ) * X f x‖^2) = 0 := by rw [sq, eq1, h]; simp
    let H : 𝓢(ℝ, ℂ) := E b f + ((1/(2*V) : ℝ) : ℂ) • X f
    have Hx (x : ℝ) : H x = E b f x + (1/(2*V) : ℝ) * X f x := by simp [H]
    simp only [← Hx] at z
    have ae := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) (sq_int H)).mp z
    have all : (fun x => ‖H x‖^2) = 0 := Continuous.ae_eq_iff_eq volume (by fun_prop) continuous_const |>.mp ae
    have ode (x : ℝ) : deriv f x = 2 * π * Complex.I * b * f x - (1/(2*V) : ℝ) * (x * f x) := by
      have h0 := congrFun all x
      simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, pow_eq_zero_iff, norm_eq_zero] at h0
      rw [Hx, E_apply, X_apply] at h0
      linear_combination h0
    refine ⟨f 0, 1/(4*V), by positivity, fun x => ?_⟩
    let φ (x : ℝ) : ℂ := 2 * π * b * x * Complex.I - (1/(4*V) : ℝ) * x^2
    have dφ (x : ℝ) : HasDerivAt φ (2 * π * b * Complex.I - (1/(4*V) : ℝ) * (2*x)) x := by
      have o : HasDerivAt (fun x : ℝ => (x:ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
      refine (((o.const_mul (2*π*b : ℂ)).mul_const Complex.I).sub ((o.pow 2).const_mul _)).congr_deriv ?_
      simp
    have dc (x : ℝ) : HasDerivAt (fun x => f x * Complex.exp (-φ x)) 0 x := by
      refine ((f.differentiable x).hasDerivAt.mul (dφ x).neg.cexp).congr_deriv ?_
      rw [ode]; push_cast
      have : (V:ℂ) ≠ 0 := by exact_mod_cast V0.ne'
      field_simp; ring
    have c := is_const_of_deriv_eq_zero (fun x => (dc x).differentiableAt) (fun x => (dc x).deriv) x 0
    have φ0 : φ 0 = 0 := by simp [φ]
    simp only [φ0, neg_zero, Complex.exp_zero, mul_one] at c
    rw [← c, mul_assoc, ← Complex.exp_add]
    simp [φ]
  · rintro ⟨A, c, hc, hf⟩
    have ode (x : ℝ) : E b f x + (2*c : ℝ) * X f x = 0 := by
      have o : HasDerivAt (fun x : ℝ => (x:ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
      have d := (((((o.const_mul (2*π*b : ℂ)).mul_const Complex.I).sub ((o.pow 2).const_mul (c:ℂ))).cexp).const_mul A)
      have g : (f : ℝ → ℂ) = fun y : ℝ => A * Complex.exp (2 * π * b * y * Complex.I - c * y^2) := funext hf
      have : deriv f x = A * (Complex.exp (2 * π * b * x * Complex.I - c * x^2) *
          (2 * π * b * Complex.I - c * (2 * x))) := by
        rw [g]; exact (d.congr_deriv (by simp)).deriv
      rw [E_apply, X_apply, this, hf]
      simp; ring
    have z := sq (2*c)
    simp only [ode] at z
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero] at z
    have a := pos (1/(2*V))
    -- the quadratic is zero at `2c` and nowhere negative, so `2c` is its lowest point
    have b' : 4 * c * V = 1 := by
      by_contra hn
      have := pos (2*c - (4*c*V - 1) / (2*V))
      have e : 4 * π^2 * W - (2*c - (4*c*V - 1) / (2*V)) + (2*c - (4*c*V - 1) / (2*V))^2 * V =
        (4 * π^2 * W - 2*c + (2*c)^2 * V) - (4*c*V - 1)^2 / (4*V) := by field_simp; ring
      rw [e, ← z] at this
      have : 0 < (4*c*V - 1)^2 / (4*V) := by have : 4*c*V - 1 ≠ 0 := sub_ne_zero.mpr hn; positivity
      linarith
    linear_combination (-4*V)*z - (4*c*V-1)*b'

/-- {uncertainty} For `f` smooth and falling off fast (Schwartz's class) with `∫|f|² = 1`:
`√V √W ≥ 1/(4π)`, and "equality gives the multiples of a bell `e^{-cx²}` and nothing else". It is not
used that `f` and `f̂` are centred at 0. Then the same with the second width measured about any
frequency `b`; equality now holds exactly for the bells moved to the frequency `b`. -/
theorem uncertainty (f : 𝓢(ℝ, ℂ)) (one : (∫ x, ‖f x‖^2) = 1) :
    (1 / (4*π) ≤ √(∫ x, x^2 * ‖f x‖^2) * √(∫ ξ, ξ^2 * ‖𝓕 f ξ‖^2) ∧
      (√(∫ x, x^2 * ‖f x‖^2) * √(∫ ξ, ξ^2 * ‖𝓕 f ξ‖^2) = 1 / (4*π) ↔
        ∃ (A : ℂ) (c : ℝ), 0 < c ∧ ∀ x : ℝ, f x = A * Complex.exp (-c * x^2))) ∧
    ∀ b : ℝ, 1 / (4*π) ≤ √(∫ x, x^2 * ‖f x‖^2) * √(∫ ξ, (ξ-b)^2 * ‖𝓕 f ξ‖^2) ∧
      (√(∫ x, x^2 * ‖f x‖^2) * √(∫ ξ, (ξ-b)^2 * ‖𝓕 f ξ‖^2) = 1 / (4*π) ↔
        ∃ (A : ℂ) (c : ℝ), 0 < c ∧ ∀ x : ℝ, f x = A * Complex.exp (2 * π * b * x * Complex.I - c * x^2)) := by
  refine ⟨?_, fun b => heisenberg b f one⟩
  have := heisenberg 0 f one
  simpa [width, widthAt] using this

/-- The formula of the text for `f̂`, and the trust note "That Pythagoras holds on the whole line too is
Plancherel's theorem": first for smooth functions that fall off fast, then for every function whose
square has an integral, with Mathlib's transform on `L²`. -/
theorem plancherel :
    (∀ (f : 𝓢(ℝ, ℂ)) (ξ : ℝ), 𝓕 f ξ = ∫ x : ℝ, f x * Complex.exp (-(2 * π * x * ξ) * Complex.I)) ∧
    (∀ f : 𝓢(ℝ, ℂ), (∫ ξ, ‖𝓕 f ξ‖^2) = ∫ x, ‖f x‖^2) ∧
    ∀ f : Lp ℂ 2 (volume : Measure ℝ), ‖𝓕 f‖ = ‖f‖ := by
  refine ⟨fun f ξ => ?_, fun f => SchwartzMap.integral_norm_sq_fourier f, fun f => MeasureTheory.Lp.norm_fourier_eq f⟩
  rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
  congr 1; funext x
  rw [smul_eq_mul, mul_comm]; congr 2; push_cast; ring

/-- "Waves, which a shift merely multiplies by a number, as it does the `e^{2πixξ}`." -/
theorem shifted (ξ a : ℝ) : ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ x : ℝ,
    Complex.exp (2 * π * Complex.I * (x + a : ℝ) * ξ) = c * Complex.exp (2 * π * Complex.I * x * ξ) := by
  refine ⟨Complex.exp (2 * π * Complex.I * a * ξ), ?_, fun x => ?_⟩
  · rw [show (2 * π * Complex.I * a * ξ : ℂ) = ((2 * π * a * ξ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  · rw [← Complex.exp_add]; congr 1; push_cast; ring

end Arche.Developments.Treatises.Waves
