import Arche.Developments.SquareEveryPoint.Claim2
import Arche.Lessons.Next.CxPlane.TwoParts
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.Angle
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Geometry.Euclidean.Angle.Oriented.Basic

set_option autoImplicit false

/-!
Certificates for the drills of
`library/drills/dev.ana.complex.cauchy-riemann.square-every-point.yaml`.

`parts a b` is the map `h ↦ ah + b·conj h` of the plane. A function has a complex derivative at a point
if it is `DifferentiableAt ℂ` there, and it is differentiable as a map of the plane if it is
`DifferentiableAt ℝ`.
-/

namespace Arche.Drills.Items.SquareEveryPoint

open Complex ComplexConjugate
open Arche.Developments.SquareEveryPoint.Claim2 (parts parts_apply ext_one_I second_arrow conj_step
  norm_sq_step)

attribute [local instance] Complex.finrank_real_complex_fact

/-! ### One arrow with, one against -/

/-- Drill `dev.ana.complex.cauchy-riemann.square-every-point/shear`. For real `p, q, r, s` the map
`A(x + iy) = (x + 2y) + iy` is `h ↦ (p + iq)h + (r + is)·conj h` exactly if `p = 1`, `q = -1`, `r = 0`
and `s = 1`. The values at `1` and `i` are `1` and `2 + i`; the two conditions of the explanation, and
their only solution `a = 1 - i`, `b = i`. -/
theorem shear (A : ℂ → ℂ) (hA : ∀ x y : ℝ, A (x + y * I) = (x + 2 * y : ℝ) + y * I) :
    (∀ p q r s : ℝ, (∀ h, A h = (p + q * I) * h + (r + s * I) * conj h) ↔
      p = 1 ∧ q = -1 ∧ r = 0 ∧ s = 1) ∧
    (A 1 = 1 ∧ A I = 2 + I) ∧
    ∀ a b : ℂ, ((a + b = 1 ∧ I * (a - b) = 2 + I) ↔ a = 1 - I ∧ b = I) ∧
      (I * (a - b) = 2 + I ↔ a - b = 1 - 2 * I) := by
  have h₁ : A 1 = 1 := by simpa using hA 1 0
  have h₂ : A I = 2 + I := by simpa using hA 0 1
  refine ⟨fun p q r s => ⟨fun h => ?_, ?_⟩, ⟨h₁, h₂⟩, fun a b => ?_⟩
  · have e₁ := h 1
    have e₂ := h I
    rw [h₁, Complex.ext_iff] at e₁
    rw [h₂, Complex.ext_iff] at e₂
    simp at e₁ e₂
    obtain ⟨e₁, e₃⟩ := e₁
    obtain ⟨e₂, e₄⟩ := e₂
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨rfl, rfl, rfl, rfl⟩ h
    have e := hA h.re h.im
    rw [re_add_im] at e
    rw [e]
    apply Complex.ext
    · simp
      ring
    · simp
  · have k : I * (a - b) = 2 + I ↔ a - b = 1 - 2 * I :=
      ⟨fun h => by linear_combination -I * h + (a - b - 1) * I_sq,
        fun h => by linear_combination I * h - 2 * I_sq⟩
    refine ⟨?_, k⟩
    rw [k]
    constructor
    · rintro ⟨e₁, e₂⟩
      exact ⟨by linear_combination (e₁ + e₂) / 2, by linear_combination (e₁ - e₂) / 2⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨by ring, by ring⟩

/-- Drill `dev.ana.complex.cauchy-riemann.square-every-point/half-axes`. On the circle `|h| = 1` the
greatest value of `|3ih + 4·conj h|` is `7` and the least is `1`, and the image is an ellipse with the
half axes `7` and `1`, turned by a number `c` with `|c| = 1`. The two arrows have the lengths `3` and
`4`. For `h = e^{it}` they are `3i` turned by `t` and `4` turned by `-t`. For one `h` both point in the
direction of the same `w`, for another one in the directions of `w` and `-w`. -/
theorem half_axes :
    (IsGreatest ((fun h : ℂ => ‖3 * I * h + 4 * conj h‖) '' Metric.sphere 0 1) 7 ∧
      IsLeast ((fun h : ℂ => ‖3 * I * h + 4 * conj h‖) '' Metric.sphere 0 1) 1) ∧
    (∃ c : ℂ, ‖c‖ = 1 ∧ (fun h : ℂ => 3 * I * h + 4 * conj h) '' Metric.sphere 0 1 =
      Set.range fun s : ℝ => c * (7 * Real.cos s + I * (-1 * Real.sin s))) ∧
    (∀ h : ℂ, ‖h‖ = 1 → ‖3 * I * h‖ = 3 ∧ ‖4 * conj h‖ = 4) ∧
    (∀ t : ℝ, conj (exp (t * I)) = exp ((-t : ℝ) * I)) ∧
    (∃ h w : ℂ, ‖h‖ = 1 ∧ ‖w‖ = 1 ∧ 3 * I * h = 3 * w ∧ 4 * conj h = 4 * w ∧
      ‖3 * I * h + 4 * conj h‖ = 7) ∧
    ∃ h w : ℂ, ‖h‖ = 1 ∧ ‖w‖ = 1 ∧ 3 * I * h = 3 * w ∧ 4 * conj h = -(4 * w) ∧
      ‖3 * I * h + 4 * conj h‖ = 1 := by
  have n₃ : ‖(3 * I : ℂ)‖ = 3 := by simp
  have n₄ : ‖(4 : ℂ)‖ = 4 := by simp
  have hc : ∀ t : ℝ, conj (exp (t * I)) = exp ((-t : ℝ) * I) := by
    intro t
    rw [← exp_conj, map_mul, conj_ofReal, conj_I]
    push_cast
    ring_nf
  have hq : exp ((Real.pi / 2 : ℝ) * I) = I := by
    push_cast
    exact exp_pi_div_two_mul_I
  have turn : ∀ t : ℝ, I * exp (t * I) = exp ((Real.pi / 2 + t : ℝ) * I) := by
    intro t
    rw [ofReal_add, add_mul, exp_add, hq]
  obtain ⟨-, h⟩ := Arche.Lessons.Next.CxPlane.TwoParts.twoParts
    (parts (3 * I) 4 : ℂ →L[ℝ] ℂ).toLinearMap
  obtain ⟨-, ⟨c, hc₁, hc₂⟩, h₁, h₂⟩ := h (3 * I) 4 fun w => parts_apply _ _ w
  simp only [ContinuousLinearMap.coe_coe, parts_apply, n₃, n₄] at hc₂ h₁ h₂
  norm_num at h₁ h₂
  refine ⟨⟨h₁, h₂⟩, ⟨c, hc₁, ?_⟩, fun w hw => ⟨?_, ?_⟩, hc,
    ⟨exp ((-(Real.pi / 4) : ℝ) * I), exp ((Real.pi / 4 : ℝ) * I), norm_exp_ofReal_mul_I _,
      norm_exp_ofReal_mul_I _, ?_⟩,
    ⟨exp ((Real.pi / 4 : ℝ) * I), exp ((Real.pi / 2 + Real.pi / 4 : ℝ) * I),
      norm_exp_ofReal_mul_I _, norm_exp_ofReal_mul_I _, ?_⟩⟩
  · convert hc₂ using 4
    push_cast
    ring
  · rw [norm_mul, n₃, hw, mul_one]
  · rw [norm_mul, n₄, norm_conj, hw, mul_one]
  · have e₁ : 3 * I * exp ((-(Real.pi / 4) : ℝ) * I) = 3 * exp ((Real.pi / 4 : ℝ) * I) := by
      rw [mul_assoc, turn]
      congr 4
      ring
    have e₂ : 4 * conj (exp ((-(Real.pi / 4) : ℝ) * I)) = 4 * exp ((Real.pi / 4 : ℝ) * I) := by
      rw [hc, neg_neg]
    refine ⟨e₁, e₂, ?_⟩
    rw [e₁, e₂, ← add_mul, norm_mul, norm_exp_ofReal_mul_I]
    norm_num
  · have e₁ : 3 * I * exp ((Real.pi / 4 : ℝ) * I) =
        3 * exp ((Real.pi / 2 + Real.pi / 4 : ℝ) * I) := by
      rw [mul_assoc, turn]
    have e₂ : 4 * conj (exp ((Real.pi / 4 : ℝ) * I)) =
        -(4 * exp ((Real.pi / 2 + Real.pi / 4 : ℝ) * I)) := by
      have : (Real.pi / 2 + Real.pi / 4 : ℝ) = Real.pi + -(Real.pi / 4) := by ring
      rw [hc, this, ofReal_add, add_mul, exp_add, exp_pi_mul_I]
      ring
    refine ⟨e₁, e₂, ?_⟩
    rw [e₁, e₂, ← sub_eq_add_neg, ← sub_mul, norm_mul, norm_exp_ofReal_mul_I]
    norm_num

/-- The map is `h ↦ ch` with one complex number `c`. -/
def IsMul (A : ℂ → ℂ) : Prop := ∃ c : ℂ, ∀ h, A h = c * h

/-- The reflection of the plane in the line through `0` and `u`. -/
noncomputable def refl (u : ℂ) : ℂ → ℂ := fun h => (Submodule.span ℝ {u}).reflection h

/-- It is `h ↦ b·conj h` with `b = u / conj u`. -/
theorem refl_eq {u : ℂ} (hu : u ≠ 0) (h : ℂ) : refl u h = u / conj u * conj h := by
  have hc : conj u ≠ 0 := (map_ne_zero _).2 hu
  have e₁ : ((inner ℝ u h : ℝ) : ℂ) = (conj u * h + u * conj h) / 2 := by
    rw [Complex.inner, re_eq_add_conj, map_mul, conj_conj, mul_comm h, mul_comm (conj h)]
  have e₂ : ((‖u‖ ^ 2 : ℝ) : ℂ) = u * conj u := by
    rw [mul_conj, normSq_eq_norm_sq]
  rw [refl, Submodule.reflection_singleton_apply, real_smul]
  simp only [RCLike.ofReal_real_eq_id, id, ofReal_div, two_smul]
  rw [e₁, e₂]
  field_simp
  ring

/-- Drill `dev.ana.complex.cauchy-riemann.square-every-point/only-one-factor`. The real axis is the line
through `1`, the imaginary axis the line through `i`, and the line `y = x` the line through `1 + i`.
Options 0, 1 and 4 are of the form `h ↦ ch`; options 2 and 3 are not. Then the reasons: the factors
`-1`, `i` and `0`; every reflection in a line through `0` is `b·conj h` with `|b| = 1` and is not of
the form `ch`; two such maps after each other give `b·conj d·h`, a turn; `x + iy ↦ x` is
`½h + ½·conj h`. For the notes: what options 2 and 3 do with `1` and `i`. -/
theorem only_one_factor :
    (IsMul (fun h => refl I (refl 1 h)) ∧ IsMul (fun h => refl (1 + I) (refl 1 h)) ∧
      ¬IsMul (refl (1 + I)) ∧ ¬IsMul (fun h => (h.re : ℂ)) ∧ IsMul fun _ => 0) ∧
    (∀ x y : ℝ, refl 1 (x + y * I) = x - y * I ∧ refl I (x + y * I) = -x + y * I ∧
      refl (1 + I) (x + y * I) = y + x * I) ∧
    ((∀ h, refl I (refl 1 h) = -h) ∧ (∀ h, refl (1 + I) (refl 1 h) = I * h) ∧
      ∀ h : ℂ, (0 : ℂ) = 0 * h) ∧
    (∀ u : ℂ, u ≠ 0 → (∃ b : ℂ, ‖b‖ = 1 ∧ ∀ h, refl u h = b * conj h) ∧ ¬IsMul (refl u)) ∧
    (∀ b d h : ℂ, b * conj (d * conj h) = b * conj d * h) ∧
    (∀ b d : ℂ, ‖b‖ = 1 → ‖d‖ = 1 → ‖b * conj d‖ = 1) ∧
    (∀ h : ℂ, (h.re : ℂ) = 1 / 2 * h + 1 / 2 * conj h) ∧
    (refl (1 + I) 1 = I ∧ refl (1 + I) I = 1 ∧ ((1 : ℂ).re : ℂ) = 1 ∧ (I.re : ℂ) = 0) := by
  have n : (1 + I : ℂ) ≠ 0 := fun h => by simpa using congrArg re h
  have r₁ : ∀ h, refl 1 h = conj h := fun h => by simp [refl_eq one_ne_zero]
  have r₂ : ∀ h, refl I h = -conj h := fun h => by
    rw [refl_eq I_ne_zero, conj_I, div_neg, div_self I_ne_zero, neg_one_mul]
  have r₃ : ∀ h, refl (1 + I) h = I * conj h := fun h => by
    have n' : (1 - I : ℂ) ≠ 0 := fun h => by simpa using congrArg re h
    rw [refl_eq n, map_add, map_one, conj_I, ← sub_eq_add_neg]
    congr 1
    rw [div_eq_iff n']
    linear_combination I_sq
  have not_mul : ∀ {A : ℂ → ℂ}, A I ≠ A 1 * I → ¬IsMul A := by
    rintro A h ⟨c, hc⟩
    exact h (by rw [hc, hc, mul_one])
  have refl_not : ∀ u : ℂ, u ≠ 0 → ¬IsMul (refl u) := by
    intro u hu
    refine not_mul fun h => ?_
    rw [refl_eq hu, refl_eq hu, conj_I, map_one, mul_one, mul_neg] at h
    have b : u / conj u * I ≠ 0 :=
      mul_ne_zero (div_ne_zero hu ((map_ne_zero _).2 hu)) I_ne_zero
    exact b (self_eq_neg.1 h.symm)
  have e₀ : ∀ h, refl I (refl 1 h) = -h := fun h => by rw [r₁, r₂, conj_conj]
  have e₁ : ∀ h, refl (1 + I) (refl 1 h) = I * h := fun h => by rw [r₁, r₃, conj_conj]
  refine ⟨⟨⟨-1, fun h => ?_⟩, ⟨I, e₁⟩, refl_not _ n, not_mul (by simp [I_ne_zero.symm]), 0, fun h => ?_⟩,
    fun x y => ⟨?_, ?_, ?_⟩, ⟨e₀, e₁, fun h => (zero_mul h).symm⟩,
    fun u hu => ⟨⟨u / conj u, ?_, refl_eq hu⟩, refl_not u hu⟩, fun b d h => ?_,
    fun b d hb hd => ?_, fun h => ?_, ?_, ?_, by simp, by simp⟩
  · simp only [e₀, neg_one_mul]
  · rw [zero_mul]
  · rw [r₁]; simp [sub_eq_add_neg]
  · rw [r₂]; simp [add_comm]
  · rw [r₃]
    simp only [map_add, map_mul, conj_ofReal, conj_I]
    linear_combination -(y : ℂ) * I_sq
  · rw [norm_div, norm_conj, div_self (norm_ne_zero_iff.2 hu)]
  · rw [map_mul, conj_conj, mul_assoc]
  · rw [norm_mul, norm_conj, hb, hd, mul_one]
  · rw [re_eq_add_conj]; ring
  · rw [r₃, map_one, mul_one]
  · rw [r₃, conj_I, mul_neg, I_mul_I, neg_neg]

/-! ### Upwards and to the right -/

/-- The function `x + iy ↦ x² + iy²`. -/
noncomputable def squares (z : ℂ) : ℂ := (z.re : ℂ) ^ 2 + I * (z.im : ℂ) ^ 2

/-- A step `h` becomes nearly `(x + y)h + (x - y)·conj h`. -/
theorem squares_step (z : ℂ) : HasFDerivAt squares (parts (z.re + z.im) (z.re - z.im)) z := by
  have a : HasFDerivAt (fun w : ℂ => (w.re : ℂ)) (ofRealCLM.comp reCLM) z :=
    (ofRealCLM.comp reCLM).hasFDerivAt
  have b : HasFDerivAt (fun w : ℂ => (w.im : ℂ)) (ofRealCLM.comp imCLM) z :=
    (ofRealCLM.comp imCLM).hasFDerivAt
  have a₂ := (hasDerivAt_pow 2 (z.re : ℂ)).complexToReal_fderiv.comp z a
  have b₂ := ((hasDerivAt_pow 2 (z.im : ℂ)).const_mul I).complexToReal_fderiv.comp z b
  refine (a₂.add b₂).congr_fderiv ?_
  apply ext_one_I
  · simp
    ring
  · simp
    ring_nf

/-- Drill `dev.ana.complex.cauchy-riemann.square-every-point/on-a-line`. The set of the points at which
`x² + iy²` has a complex derivative is that of the points with `x = y` (option 2); so it is not empty,
not `{0}` and not the whole plane. For the notes: there is a derivative at `0`, and none at `1`. The
partial derivatives are `2x` and `2iy` and continuous, the function is differentiable as a map of the
plane, `2iy = i·2x` holds exactly if `x = y`, and on no open set that is not empty the function is
holomorphic. -/
theorem on_a_line :
    ({z | DifferentiableAt ℂ squares z} ≠ ∅ ∧ {z | DifferentiableAt ℂ squares z} ≠ {0} ∧
      {z | DifferentiableAt ℂ squares z} = {z | z.re = z.im} ∧
      {z | DifferentiableAt ℂ squares z} ≠ Set.univ) ∧
    (DifferentiableAt ℂ squares 0 ∧ ¬DifferentiableAt ℂ squares 1) ∧
    (∀ z : ℂ, HasDerivAt (fun t : ℝ => squares (z + t)) (2 * z.re) 0 ∧
      HasDerivAt (fun t : ℝ => squares (z + t * I)) (2 * I * z.im) 0) ∧
    ((Continuous fun z : ℂ => 2 * (z.re : ℂ)) ∧ Continuous fun z : ℂ => 2 * I * (z.im : ℂ)) ∧
    Differentiable ℝ squares ∧
    (∀ z : ℂ, 2 * I * (z.im : ℂ) = I * (2 * z.re) ↔ z.re = z.im) ∧
    ∀ U : Set ℂ, IsOpen U → U.Nonempty → ¬DifferentiableOn ℂ squares U := by
  have key : ∀ z, DifferentiableAt ℂ squares z ↔ z.re = z.im := by
    intro z
    rw [(second_arrow (squares_step z)).1, sub_eq_zero, ofReal_inj]
  have h₀ : DifferentiableAt ℂ squares 0 := (key 0).2 rfl
  have h₁ : ¬DifferentiableAt ℂ squares 1 := fun h => by simpa using (key 1).1 h
  refine ⟨⟨?_, ?_, Set.ext key, ?_⟩, ⟨h₀, h₁⟩, fun z => ⟨?_, ?_⟩, ⟨by fun_prop, by fun_prop⟩,
    fun z => (squares_step z).differentiableAt, fun z => ?_, ?_⟩
  · exact Set.Nonempty.ne_empty ⟨0, h₀⟩
  · intro h
    have m : (1 + I : ℂ) ∈ {z | DifferentiableAt ℂ squares z} := (key _).2 (by simp)
    rw [h] at m
    simpa using congrArg re m
  · intro h
    exact h₁ (h ▸ Set.mem_univ (1 : ℂ) : (1 : ℂ) ∈ {z | DifferentiableAt ℂ squares z})
  · have e : HasDerivAt (fun t : ℝ => z + (t : ℂ)) 1 0 :=
      ((hasDerivAt_id' (0 : ℂ)).const_add z).comp_ofReal
    refine ((squares_step z).comp_hasDerivAt_of_eq 0 e (by simp)).congr_deriv ?_
    simp
    ring
  · have e : HasDerivAt (fun t : ℝ => z + (t : ℂ) * I) I 0 := by
      simpa using (((hasDerivAt_id' (0 : ℂ)).mul_const I).const_add z).comp_ofReal
    refine ((squares_step z).comp_hasDerivAt_of_eq 0 e (by simp)).congr_deriv ?_
    simp
    ring
  · rw [show 2 * I * (z.im : ℂ) = I * (2 * z.im) by ring, mul_right_inj' I_ne_zero,
      mul_right_inj' two_ne_zero, ofReal_inj, eq_comm]
  · rintro U hU ⟨z, hz⟩ hd
    -- a small step to the right leaves the line, if `z` is on it
    have on : ∀ w ∈ U, w.re = w.im := fun w hw => (key w).1 (hd.differentiableAt (hU.mem_nhds hw))
    have c : Filter.Tendsto (fun t : ℝ => z + (t : ℂ)) (nhdsWithin 0 {0}ᶜ) (nhds z) := by
      have : Continuous fun t : ℝ => z + (t : ℂ) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨t, ht, ht₀⟩ := ((c.eventually (hU.mem_nhds hz)).and self_mem_nhdsWithin).exists
    have e₁ := on z hz
    have e₂ := on _ ht
    simp only [add_re, ofReal_re, add_im, ofReal_im, add_zero] at e₂
    exact ht₀ (by simpa [e₁] using e₂)

/-- Drill `dev.ana.complex.cauchy-riemann.square-every-point/which-holomorphic`. For every `g` that is
holomorphic on the plane and not constant, options 0, 2 and 3 are holomorphic on the plane. Options 1
and 4 are not for `g(z) = z`, which is such a function. Then the reasons: the first is `z² + 3iz`; the
derivative of `conj g(conj z)` is `conj g'(conj z)`; with a single reflection a step `h` becomes nearly
`conj g'(z)·conj h`; `conj z` has a derivative at no point, and `z·conj z` at `0` only. -/
theorem which_holomorphic :
    ((∀ g : ℂ → ℂ, Differentiable ℂ g → (¬∃ c, ∀ z, g z = c) →
        Differentiable ℂ fun z : ℂ => ((z.re ^ 2 - z.im ^ 2 - 3 * z.im : ℝ) : ℂ) +
          I * ((2 * z.re * z.im + 3 * z.re : ℝ) : ℂ)) ∧
      (¬∀ g : ℂ → ℂ, Differentiable ℂ g → (¬∃ c, ∀ z, g z = c) →
        Differentiable ℂ fun z => conj (g z)) ∧
      (∀ g : ℂ → ℂ, Differentiable ℂ g → (¬∃ c, ∀ z, g z = c) →
        Differentiable ℂ fun z => conj (g (conj z))) ∧
      (∀ g : ℂ → ℂ, Differentiable ℂ g → (¬∃ c, ∀ z, g z = c) →
        Differentiable ℂ fun z => g (g z)) ∧
      ¬∀ g : ℂ → ℂ, Differentiable ℂ g → (¬∃ c, ∀ z, g z = c) →
        Differentiable ℂ fun z => z * g (conj z)) ∧
    (∀ z : ℂ, ((z.re ^ 2 - z.im ^ 2 - 3 * z.im : ℝ) : ℂ) +
      I * ((2 * z.re * z.im + 3 * z.re : ℝ) : ℂ) = z ^ 2 + 3 * I * z) ∧
    (∀ g : ℂ → ℂ, Differentiable ℂ g → ∀ z,
      HasDerivAt (fun z => conj (g (conj z))) (conj (deriv g (conj z))) z ∧
      HasFDerivAt (fun z => conj (g z)) (parts 0 (conj (deriv g z))) z) ∧
    (∀ z : ℂ, ¬DifferentiableAt ℂ (fun w : ℂ => conj w) z) ∧
    ∀ z : ℂ, DifferentiableAt ℂ (fun w : ℂ => w * conj w) z ↔ z = 0 := by
  have first : ∀ z : ℂ, ((z.re ^ 2 - z.im ^ 2 - 3 * z.im : ℝ) : ℂ) +
      I * ((2 * z.re * z.im + 3 * z.re : ℝ) : ℂ) = z ^ 2 + 3 * I * z := by
    intro z
    conv_rhs => rw [← re_add_im z]
    push_cast
    linear_combination (-(z.im : ℂ) ^ 2 - 3 * z.im) * I_sq
  have id₁ : ¬∃ c : ℂ, ∀ z : ℂ, z = c := by
    rintro ⟨c, h⟩
    exact zero_ne_one ((h 0).trans (h 1).symm)
  have no : ∀ z : ℂ, ¬DifferentiableAt ℂ (fun w : ℂ => conj w) z := fun z h =>
    one_ne_zero ((second_arrow (conj_step z)).1.1 h)
  have zero : ∀ z : ℂ, DifferentiableAt ℂ (fun w : ℂ => w * conj w) z ↔ z = 0 := by
    intro z
    rw [← (second_arrow (norm_sq_step z)).1]
    have e : (fun w : ℂ => ((‖w‖ ^ 2 : ℝ) : ℂ)) = fun w => w * conj w := by
      funext w
      rw [mul_conj, normSq_eq_norm_sq]
    rw [e]
  have twice : ∀ g : ℂ → ℂ, Differentiable ℂ g → ∀ z,
      HasDerivAt (fun z => conj (g (conj z))) (conj (deriv g (conj z))) z := by
    intro g hg z
    have := (hg (conj z)).hasDerivAt.conj_conj
    rwa [conj_conj] at this
  refine ⟨⟨fun g _ _ => ?_, fun h => no 0 (h id differentiable_id id₁ 0),
    fun g hg _ z => (twice g hg z).differentiableAt, fun g hg _ => hg.comp hg, fun h => ?_⟩, first,
    fun g hg z => ⟨twice g hg z, ?_⟩, no, zero⟩
  · simp only [first]
    fun_prop
  · exact one_ne_zero ((zero 1).1 (h id differentiable_id id₁ 1))
  · refine ((conj_step (g z)).comp z (hg z).hasDerivAt.complexToReal_fderiv).congr_fderiv ?_
    apply ext_one_I <;> simp

/-- Drill `dev.ana.complex.cauchy-riemann.square-every-point/real-values`, for every open disc with
centre `c` and radius `r > 0`. Option 1 holds for every holomorphic function with real values on the
disc. Options 0, 2 and 3 fail: the constant `1` is such a function and is not `0`, and for no such `f`
is `f'(z) ≠ 0` at a point. The reasons: the partial derivatives are real, `∂ᵧf = i·∂ₓf`, and both are
`0`; every real constant is such a function. -/
theorem real_values (c : ℂ) (r : ℝ) (hr : 0 < r) :
    let D := Metric.ball c r
    let Such : (ℂ → ℂ) → Prop := fun f => DifferentiableOn ℂ f D ∧ ∀ z ∈ D, (f z).im = 0
    ((¬∀ f, Such f → ∀ z ∈ D, f z = 0) ∧ (∀ f, Such f → ∃ w, ∀ z ∈ D, f z = w) ∧
      (∀ f, Such f → ¬∃ z ∈ D, (deriv f z).im = 0 ∧ deriv f z ≠ 0) ∧ ∃ f, Such f) ∧
    (∀ f, Such f → ∀ z ∈ D, ∃ p q : ℂ, HasDerivAt (fun t : ℝ => f (z + t)) p 0 ∧
      HasDerivAt (fun t : ℝ => f (z + t * I)) q 0 ∧ p.im = 0 ∧ q.im = 0 ∧ q = I * p ∧
      p = 0 ∧ q = 0) ∧
    ∀ a : ℝ, Such fun _ => (a : ℂ) := by
  intro D Such
  have const : ∀ a : ℝ, Such fun _ => (a : ℂ) :=
    fun a => ⟨differentiableOn_const _, fun z _ => ofReal_im a⟩
  have hD : IsOpen D := Metric.isOpen_ball
  -- the calculation at one point
  have key : ∀ f, Such f → ∀ z ∈ D, HasDerivAt (fun t : ℝ => f (z + t)) (deriv f z) 0 ∧
      HasDerivAt (fun t : ℝ => f (z + t * I)) (I * deriv f z) 0 ∧ (deriv f z).im = 0 ∧
      (I * deriv f z).im = 0 := by
    rintro f ⟨hf, hv⟩ z hz
    have hd := (hf.differentiableAt (hD.mem_nhds hz)).hasDerivAt
    have hd' : HasDerivAt f (deriv f z) (z + ((0 : ℝ) : ℂ)) := by simpa using hd
    have hd'' : HasDerivAt f (deriv f z) (z + ((0 : ℝ) : ℂ) * I) := by simpa using hd
    have e₁ : HasDerivAt (fun t : ℝ => f (z + t)) (deriv f z) 0 :=
      (hd'.comp (0 : ℝ) ((hasDerivAt_id' ((0 : ℝ) : ℂ)).const_add z).comp_ofReal).congr_deriv
        (mul_one _)
    have e₂ : HasDerivAt (fun t : ℝ => f (z + t * I)) (I * deriv f z) 0 :=
      (hd''.comp (0 : ℝ) (((hasDerivAt_id' ((0 : ℝ) : ℂ)).mul_const I).const_add
        z).comp_ofReal).congr_deriv (by ring)
    -- a function of one real variable whose values are real near `0` has a real derivative
    have real : ∀ (γ : ℝ → ℂ) (p : ℂ), Continuous γ → γ 0 = z →
        HasDerivAt (fun t => f (γ t)) p 0 → p.im = 0 := by
      intro γ p hγ h₀ hp
      have h₁ : HasDerivAt (fun t => (f (γ t)).im) p.im 0 :=
        imCLM.hasFDerivAt.comp_hasDerivAt 0 hp
      have near : (fun t => (f (γ t)).im) =ᶠ[nhds 0] fun _ => 0 := by
        filter_upwards [hγ.continuousAt.preimage_mem_nhds (h₀ ▸ hD.mem_nhds hz)] with t ht
          using hv _ ht
      exact h₁.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq near)
    exact ⟨e₁, e₂, real _ _ (by fun_prop) (by simp) e₁, real _ _ (by fun_prop) (by simp) e₂⟩
  have zero : ∀ f, Such f → ∀ z ∈ D, deriv f z = 0 := by
    intro f hf z hz
    obtain ⟨-, -, h₁, h₂⟩ := key f hf z hz
    exact Complex.ext (by simpa using h₂) h₁
  refine ⟨⟨fun h => ?_, fun f hf => ?_, ?_, _, const 0⟩, fun f hf z hz => ?_, const⟩
  · simpa using h _ (const 1) c (Metric.mem_ball_self hr)
  · exact hD.exists_is_const_of_deriv_eq_zero (convex_ball c r).isPreconnected hf.1 (zero f hf)
  · rintro f hf ⟨z, hz, -, h⟩
    exact h (zero f hf z hz)
  · obtain ⟨e₁, e₂, h₁, h₂⟩ := key f hf z hz
    exact ⟨_, _, e₁, e₂, h₁, h₂, rfl, zero f hf z hz, by rw [zero f hf z hz, mul_zero]⟩

/-! ### Angles and series -/

/-- If `|arg w|` is a third of an angle up to `180°`, then `arg(w³) = 3·arg w`. -/
theorem arg_cube {w : ℂ} (hw : w ≠ 0) (h : |arg w| < Real.pi / 3) : arg (w ^ 3) = 3 * arg w := by
  have e : w ^ 3 = ((‖w‖ ^ 3 : ℝ) : ℂ) *
      (cos ((3 * arg w : ℝ) : ℂ) + sin ((3 * arg w : ℝ) : ℂ) * I) := by
    conv_lhs => rw [← norm_mul_cos_add_sin_mul_I w, mul_pow, cos_add_sin_mul_I_pow]
    push_cast
    rfl
  rw [e]
  have := abs_lt.1 h
  exact arg_mul_cos_add_sin_mul_I (pow_pos (norm_pos_iff.2 hw) 3)
    ⟨by linarith [this.1], by linarith [this.2]⟩

/-- Drill `dev.ana.complex.cauchy-riemann.square-every-point/cube-angles`. Two rays from `p` with the
directions `u` and `v` are the points `p + tu` and `p + tv` with `t ≥ 0`; the angle between them is
`40°`, that is `40π/180`. For `p = 0` the images are the rays from `0` with the directions `u³` and
`v³`, and their angle is `120°`. For `p = 1` the images begin at `1` with the velocities `3u` and `3v`,
not `0`, and their angle is `40°`. The reasons: `(re^{iθ})³ = r³e^{3iθ}`; the angle from one ray to
another, counted with its sense and modulo a full turn, is multiplied by `3` at `0`, for any two rays;
the derivative of `z³` at `1` is `3`. -/
theorem cube_angles :
    (∀ u v : ℂ, u ≠ 0 → v ≠ 0 → InnerProductGeometry.angle u v = 40 * Real.pi / 180 →
      (((fun z : ℂ => z ^ 3) '' {z | ∃ t : ℝ, 0 ≤ t ∧ z = 0 + t * u} =
            {z | ∃ t : ℝ, 0 ≤ t ∧ z = 0 ^ 3 + t * u ^ 3} ∧
          (fun z : ℂ => z ^ 3) '' {z | ∃ t : ℝ, 0 ≤ t ∧ z = 0 + t * v} =
            {z | ∃ t : ℝ, 0 ≤ t ∧ z = 0 ^ 3 + t * v ^ 3}) ∧
        InnerProductGeometry.angle (u ^ 3) (v ^ 3) = 120 * Real.pi / 180) ∧
      (HasDerivWithinAt (fun t : ℝ => (1 + t * u) ^ 3) (3 * u) (Set.Ici 0) 0 ∧
        HasDerivWithinAt (fun t : ℝ => (1 + t * v) ^ 3) (3 * v) (Set.Ici 0) 0 ∧
        3 * u ≠ 0 ∧ 3 * v ≠ 0 ∧
        InnerProductGeometry.angle (3 * u) (3 * v) = 40 * Real.pi / 180)) ∧
    (∀ r θ : ℝ, (r * exp (θ * I)) ^ 3 = (r : ℂ) ^ 3 * exp (3 * θ * I)) ∧
    (∀ u v : ℂ, u ≠ 0 → v ≠ 0 → Complex.orientation.oangle (u ^ 3) (v ^ 3) =
      (3 : ℕ) • Complex.orientation.oangle u v) ∧
    HasDerivAt (fun z : ℂ => z ^ 3) 3 1 := by
  have image : ∀ u : ℂ, (fun z : ℂ => z ^ 3) '' {z | ∃ t : ℝ, 0 ≤ t ∧ z = 0 + t * u} =
      {z | ∃ t : ℝ, 0 ≤ t ∧ z = 0 ^ 3 + t * u ^ 3} := by
    intro u
    ext w
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨t ^ 3, by positivity, by push_cast; ring⟩
    · rintro ⟨t, ht, rfl⟩
      refine ⟨_, ⟨t ^ (1 / 3 : ℝ), by positivity, rfl⟩, ?_⟩
      have e : (t ^ (1 / 3 : ℝ)) ^ 3 = t := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul ht]
        norm_num
      simp only [zero_add, mul_pow, ← ofReal_pow, e]
      ring
  have velocity : ∀ u : ℂ,
      HasDerivWithinAt (fun t : ℝ => (1 + t * u) ^ 3) (3 * u) (Set.Ici 0) 0 := by
    intro u
    have h : HasDerivAt (fun w : ℂ => (1 + w * u) ^ 3) (3 * u) ((0 : ℝ) : ℂ) := by
      convert (((hasDerivAt_id' ((0 : ℝ) : ℂ)).mul_const u).const_add 1).fun_pow 3 using 1
      simp
    exact h.comp_ofReal.hasDerivWithinAt
  refine ⟨fun u v hu hv h => ⟨⟨⟨image u, image v⟩, ?_⟩, velocity u, velocity v,
    mul_ne_zero three_ne_zero hu, mul_ne_zero three_ne_zero hv, ?_⟩, fun r θ => ?_,
    fun u v hu hv => ?_, ?_⟩
  · rw [angle_eq_abs_arg hu hv] at h
    rw [angle_eq_abs_arg (pow_ne_zero 3 hu) (pow_ne_zero 3 hv), ← div_pow,
      arg_cube (div_ne_zero hu hv) (by rw [h]; linarith [Real.pi_pos]), abs_mul, h,
      abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    ring
  · rw [angle_eq_abs_arg (mul_ne_zero three_ne_zero hu) (mul_ne_zero three_ne_zero hv),
      mul_div_mul_left _ _ three_ne_zero, ← angle_eq_abs_arg hu hv, h]
  · rw [mul_pow, ← exp_natCast_mul]
    push_cast
    ring_nf
  · rw [Complex.oangle, Complex.oangle, map_pow, ← mul_pow, arg_pow_coe_angle]
  · simpa using hasDerivAt_pow 3 (1 : ℂ)

/-- Drill `dev.ana.complex.cauchy-riemann.square-every-point/velocity-of-the-image`. If a path `γ` is at
`i` at the time `t` with the velocity `1 + i`, then the path of the squares is at `-1` at this time,
and its velocity is `p + iq` with real `p`, `q` exactly if `p = -2` and `q = 2`. The derivative of `z²`
at `i` is `2i`, and `2i(1 + i) = -2 + 2i`; this is not the square of `1 + i`. -/
theorem velocity_of_the_image :
    (∀ (γ : ℝ → ℂ) (t : ℝ), γ t = I → HasDerivAt γ (1 + I) t → γ t ^ 2 = -1 ∧
      ∀ p q : ℝ, HasDerivAt (fun s => γ s ^ 2) (p + q * I) t ↔ p = -2 ∧ q = 2) ∧
    HasDerivAt (fun z : ℂ => z ^ 2) (2 * I) I ∧ 2 * I * (1 + I) = -2 + 2 * I ∧
    (1 + I) ^ 2 ≠ -2 + 2 * I := by
  have e : 2 * I * (1 + I) = -2 + 2 * I := by linear_combination 2 * I_sq
  have d : HasDerivAt (fun z : ℂ => z ^ 2) (2 * I) I := by simpa using hasDerivAt_pow 2 I
  refine ⟨fun γ t h₀ hγ => ⟨by rw [h₀, I_sq], fun p q => ?_⟩, d, e, fun h => ?_⟩
  · have h : HasDerivAt (fun s => γ s ^ 2) (-2 + 2 * I) t := by
      rw [← e]
      exact HasDerivAt.comp_of_eq t d hγ h₀.symm
    constructor
    · intro h'
      have := h'.unique h
      rw [Complex.ext_iff] at this
      simpa using this
    · rintro ⟨rfl, rfl⟩
      simpa using h
  · have := congrArg re h
    simp [pow_two] at this

/-- Drill `dev.ana.complex.cauchy-riemann.square-every-point/sum-of-slopes`. The series
`z + z²/2 + z³/3 + ⋯` converges for `|z| < 1`. For every function `f` that is its sum there,
`f'(0) = 1`, `f'(½) = 2` and `f''(½) = 4`. In the disc `f'(z)` is the sum `1 + z + z² + ⋯`, which is
`1/(1 - z)`, and `f''(z) = 1/(1 - z)²`. -/
theorem sum_of_slopes :
    (∀ z : ℂ, ‖z‖ < 1 → Summable fun k : ℕ => z ^ (k + 1) / ((k + 1 : ℕ) : ℂ)) ∧
    ∀ f : ℂ → ℂ, (∀ z : ℂ, ‖z‖ < 1 → HasSum (fun k : ℕ => z ^ (k + 1) / ((k + 1 : ℕ) : ℂ)) (f z)) →
      (deriv f 0 = 1 ∧ deriv f (1 / 2) = 2 ∧ deriv (deriv f) (1 / 2) = 4) ∧
      ∀ z : ℂ, ‖z‖ < 1 → HasDerivAt f (1 / (1 - z)) z ∧
        HasSum (fun k : ℕ => z ^ k) (1 / (1 - z)) ∧
        HasDerivAt (deriv f) (1 / (1 - z) ^ 2) z := by
  have series : ∀ z : ℂ, ‖z‖ < 1 →
      HasSum (fun k : ℕ => z ^ (k + 1) / ((k + 1 : ℕ) : ℂ)) (-log (1 - z)) := by
    intro z hz
    simpa using (hasSum_nat_add_iff' 1).2 (hasSum_taylorSeries_neg_log hz)
  refine ⟨fun z hz => (series z hz).summable, fun f hf => ?_⟩
  have near : ∀ z : ℂ, ‖z‖ < 1 → ∀ᶠ w in nhds z, ‖w‖ < 1 := fun z hz =>
    continuous_norm.continuousAt.eventually_lt continuousAt_const hz
  have ne : ∀ z : ℂ, ‖z‖ < 1 → 1 - z ≠ 0 := by
    intro z hz h
    rw [← sub_eq_zero.1 h, norm_one] at hz
    exact lt_irrefl _ hz
  have d₁ : ∀ z : ℂ, ‖z‖ < 1 → HasDerivAt f (1 / (1 - z)) z := by
    intro z hz
    have s : 1 - z ∈ slitPlane := by
      left
      have := (re_le_norm z).trans_lt hz
      rw [sub_re, one_re]
      linarith
    have h : HasDerivAt (fun w => -log (1 - w)) (1 / (1 - z)) z := by
      convert (((hasDerivAt_id' z).const_sub 1).clog s).neg using 1
      ring
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [near z hz] with w hw using (hf w hw).unique (series w hw)
  have d₂ : ∀ z : ℂ, ‖z‖ < 1 → HasDerivAt (deriv f) (1 / (1 - z) ^ 2) z := by
    intro z hz
    have h : HasDerivAt (fun w : ℂ => 1 / (1 - w)) (1 / (1 - z) ^ 2) z := by
      convert ((hasDerivAt_id' z).const_sub 1).fun_inv (ne z hz) using 1
      · simp only [one_div]
      · rw [neg_neg]
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [near z hz] with w hw using (d₁ w hw).deriv
  have half : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  refine ⟨⟨?_, ?_, ?_⟩, fun z hz => ⟨d₁ z hz, ?_, d₂ z hz⟩⟩
  · rw [(d₁ 0 (by simp)).deriv]; norm_num
  · rw [(d₁ _ half).deriv]; norm_num
  · rw [(d₂ _ half).deriv]; norm_num
  · rw [one_div]
    exact hasSum_geometric_of_norm_lt_one hz

end Arche.Drills.Items.SquareEveryPoint
