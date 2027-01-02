import Arche.Lessons.Next.CxWaves.SignChanges
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic

set_option autoImplicit false

/-! The road with a given radius of curvature `ϱ(θ)` at the direction `θ`, and its first properties.
The plane is `ℂ` with the real scalar product. -/

open Real MeasureTheory Set
noncomputable section
namespace Arche.Lessons.Next.N10Roads.SharedB

/-- The direction `T(θ) = (cos θ, sin θ)`. -/
def T (θ : ℝ) : ℂ := ⟨cos θ, sin θ⟩

/-- The normal `N(θ) = (-sin θ, cos θ)`. -/
def N (θ : ℝ) : ℂ := ⟨-sin θ, cos θ⟩

/-- The scalar product of the plane. -/
def dot (z w : ℂ) : ℝ := z.re * w.re + z.im * w.im

/-- The road `γ(θ) = ∫₀^θ ϱ(t) (cos t, sin t) dt`. -/
def road (ϱ : ℝ → ℝ) (θ : ℝ) : ℂ := ∫ t in (0 : ℝ)..θ, ϱ t • T t

/-- The direction of a curve, as a unit vector. -/
def direction (c : ℝ → ℂ) (t : ℝ) : ℂ := (‖deriv c t‖)⁻¹ • deriv c t

/-- The signed curvature of a regular curve: the component to the left of the derivative of its
direction, divided by the speed. -/
def curvature (c : ℝ → ℂ) (t : ℝ) : ℝ :=
  dot (deriv (direction c) t) (Complex.I * direction c t) / ‖deriv c t‖

/-- The length of a curve between two parameters. -/
def length (c : ℝ → ℂ) (a b : ℝ) : ℝ := ∫ t in a..b, ‖deriv c t‖

theorem T_eq (θ : ℝ) : T θ = (cos θ : ℂ) + (sin θ : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [T, -Complex.ofReal_cos, -Complex.ofReal_sin]

theorem N_eq (θ : ℝ) : N θ = Complex.I * T θ := by apply Complex.ext <;> simp [T, N]

theorem norm_T (θ : ℝ) : ‖T θ‖ = 1 := by
  rw [Complex.norm_def, Complex.normSq_apply, T, sqrt_eq_one]
  linarith [sin_sq_add_cos_sq θ]

theorem hasDerivAt_T (θ : ℝ) : HasDerivAt T (N θ) θ := by
  have h := ((hasDerivAt_cos θ).ofReal_comp).add
    (((hasDerivAt_sin θ).ofReal_comp).mul_const Complex.I)
  have e : T = (fun y : ℝ => ((cos y : ℝ) : ℂ)) + fun y : ℝ => ((sin y : ℝ) : ℂ) * Complex.I :=
    funext T_eq
  rw [e]
  refine h.congr_deriv ?_
  apply Complex.ext <;> simp [N, -Complex.ofReal_cos, -Complex.ofReal_sin]

theorem continuous_T : Continuous T :=
  continuous_iff_continuousAt.2 fun θ => (hasDerivAt_T θ).continuousAt

theorem T_two_pi (θ : ℝ) : T (θ + 2 * π) = T θ := by simp [T]
theorem T_pi (θ : ℝ) : T (θ + π) = -T θ := by apply Complex.ext <;> simp [T]
theorem N_pi (θ : ℝ) : N (θ + π) = -N θ := by apply Complex.ext <;> simp [N]

variable {ϱ : ℝ → ℝ}

/-- `γ' = ϱ T`. -/
theorem hasDerivAt_road (c : Continuous ϱ) (θ : ℝ) : HasDerivAt (road ϱ) (ϱ θ • T θ) θ :=
  intervalIntegral.integral_hasDerivAt_right ((c.smul continuous_T).intervalIntegrable _ _)
    ((c.smul continuous_T).stronglyMeasurableAtFilter _ _) (c.smul continuous_T).continuousAt

theorem hasDerivAt_re {c : ℝ → ℂ} {v : ℂ} {t : ℝ} (h : HasDerivAt c v t) :
    HasDerivAt (fun x => (c x).re) v.re t := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h

theorem hasDerivAt_im {c : ℝ → ℂ} {v : ℂ} {t : ℝ} (h : HasDerivAt c v t) :
    HasDerivAt (fun x => (c x).im) v.im t := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h

/-- The product rule for the scalar product. -/
theorem hasDerivAt_dot {c d : ℝ → ℂ} {v w : ℂ} {t : ℝ} (h : HasDerivAt c v t)
    (k : HasDerivAt d w t) :
    HasDerivAt (fun x => dot (c x) (d x)) (dot v (d t) + dot (c t) w) t := by
  refine (((hasDerivAt_re h).mul (hasDerivAt_re k)).add
    ((hasDerivAt_im h).mul (hasDerivAt_im k))).congr_deriv ?_
  simp only [dot]
  ring

/-- If the direction of a curve has the angle `φ`, the curvature is the quotient of the derivative
of the angle and the speed. -/
theorem curvature_eq {c : ℝ → ℂ} {φ : ℝ → ℝ} {ω t : ℝ}
    (h : ∀ x, direction c x = T (φ x)) (hφ : HasDerivAt φ ω t) :
    curvature c t = ω / ‖deriv c t‖ := by
  have e : direction c = T ∘ φ := funext h
  have d : deriv (direction c) t = ω • N (φ t) := by
    rw [e]
    exact ((hasDerivAt_T (φ t)).scomp t hφ).deriv
  rw [curvature, d, h, ← N_eq]
  congr 1
  simp only [dot, N, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  linear_combination ω * sin_sq_add_cos_sq (φ t)

/-- The two integrals are the coordinates of the end of the road. -/
theorem road_re_im (c : Continuous ϱ) (θ : ℝ) :
    (road ϱ θ).re = (∫ t in (0 : ℝ)..θ, ϱ t * cos t) ∧
      (road ϱ θ).im = ∫ t in (0 : ℝ)..θ, ϱ t * sin t := by
  have i := (c.smul continuous_T).intervalIntegrable (μ := volume) 0 θ
  constructor
  · have := Complex.reCLM.intervalIntegral_comp_comm i
    simpa [road, T] using this.symm
  · have := Complex.imCLM.intervalIntegral_comp_comm i
    simpa [road, T] using this.symm

theorem continuous_dot {X : Type} [TopologicalSpace X] {c d : X → ℂ} (hc : Continuous c)
    (hd : Continuous d) : Continuous fun x => dot (c x) (d x) :=
  ((Complex.continuous_re.comp hc).mul (Complex.continuous_re.comp hd)).add
    ((Complex.continuous_im.comp hc).mul (Complex.continuous_im.comp hd))

theorem road_zero : road ϱ 0 = 0 := by simp [road]

theorem scale (h : ℝ → ℝ) (z : (∫ t in (0 : ℝ)..2 * π, h t) = 0) :
    (∫ x in (0 : ℝ)..1, h (2 * π * x)) = 0 := by
  rw [intervalIntegral.integral_comp_mul_left h two_pi_pos.ne', mul_zero, mul_one, z, smul_zero]

open Next.CxWaves.SignChanges in
/-- `ana.waves.sign-changes` for `x ↦ g(2πx)`: if `g` has the period `2π` and is perpendicular to
`cos kθ` and `sin kθ` for `k ≤ n`, it has alternating signs at `2n + 2` points of a period. -/
theorem changes {g : ℝ → ℝ} (cg : Continuous g) (per : Function.Periodic g (2 * π))
    (ne : ∃ x, g x ≠ 0) (n : ℕ) (h : ∀ k ≤ n, (∫ t in (0 : ℝ)..2 * π, g t * cos (k * t)) = 0 ∧
      (∫ t in (0 : ℝ)..2 * π, g t * sin (k * t)) = 0) :
    ∃ θ : ℕ → ℝ, (∀ i < 2 * n + 2, g (θ i) ≠ 0) ∧
      (∀ i, i + 1 < 2 * n + 2 → θ i < θ (i + 1) ∧ g (θ i) * g (θ (i + 1)) < 0) ∧
      θ (2 * n + 1) < θ 0 + 2 * π := by
  have hπ := two_pi_pos
  let f : ℝ → ℝ := fun x => g (2 * π * x)
  have cf : Continuous f := by fun_prop
  have waves (m : ℤ) (hm : |m| ≤ n) : fhat f m = 0 := by
    have hk : m.natAbs ≤ n := by
      rw [Int.abs_eq_natAbs] at hm
      exact_mod_cast hm
    have mm : (m : ℝ) = m.natAbs ∨ (m : ℝ) = -m.natAbs := by
      rcases Int.natAbs_eq m with k | k
      · exact Or.inl (by simpa using congrArg (Int.cast : ℤ → ℝ) k)
      · exact Or.inr (by simpa using congrArg (Int.cast : ℤ → ℝ) k)
    obtain ⟨hc, hs⟩ := h _ hk
    have zc : (∫ t in (0 : ℝ)..2 * π, g t * cos (m * t)) = 0 := by
      rcases mm with k | k
      · rw [k]
        exact hc
      · rw [k]
        simp only [neg_mul, cos_neg, hc]
    have zs : (∫ t in (0 : ℝ)..2 * π, g t * sin (m * t)) = 0 := by
      rcases mm with k | k
      · rw [k]
        exact hs
      · rw [k]
        simp only [neg_mul, sin_neg, mul_neg, intervalIntegral.integral_neg, hs, neg_zero]
    have i₁ : (∫ x in (0 : ℝ)..1, f x * cos (m * (2 * π * x))) = 0 := scale _ zc
    have i₂ : (∫ x in (0 : ℝ)..1, f x * sin (m * (2 * π * x))) = 0 := scale _ zs
    have pt (x : ℝ) : (f x : ℂ) * Complex.exp (-(2 * π * m * x * Complex.I)) =
        ((f x * cos (m * (2 * π * x)) : ℝ) : ℂ) -
          ((f x * sin (m * (2 * π * x)) : ℝ) : ℂ) * Complex.I := by
      have a : -(2 * π * m * x * Complex.I) = ((-(m * (2 * π * x)) : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [a, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, cos_neg, sin_neg]
      push_cast
      ring
    simp only [fhat, pt]
    rw [intervalIntegral.integral_sub, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal, i₁, i₂]
    · simp
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
  have pf : Function.Periodic f 1 := fun x => by
    simp only [f, mul_add, mul_one]
    exact per _
  obtain ⟨y, hy⟩ := ne
  obtain ⟨x, a, b, c⟩ := ((sign_changes n).1 f cf pf
    ⟨y / (2 * π), by simpa only [f, mul_div_cancel₀ y hπ.ne'] using hy⟩ waves).1
  refine ⟨fun i => 2 * π * x i, a, fun i hi => ⟨mul_lt_mul_of_pos_left (b i hi).1 hπ, (b i hi).2⟩,
    ?_⟩
  have := mul_lt_mul_of_pos_left c hπ
  rw [mul_add, mul_one] at this
  exact this

end Arche.Lessons.Next.N10Roads.SharedB
