import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Geometry.Euclidean.Angle.Oriented.Basic
import Mathlib.Tactic

set_option autoImplicit false

/-!
Certificate for the claim `m3` of `dev.ana.complex.cauchy-riemann.square-every-point`, stated in the
section "Angles".

A path is a map `ℝ → ℂ`, and its velocity at a time is its derivative there. The angle from one arrow
to another, with its sense, is Mathlib's `Complex.orientation.oangle`, an angle modulo a full turn that
is counted positive to the left.
-/

namespace Arche.Developments.SquareEveryPoint.Claim3

open Complex

attribute [local instance] Complex.finrank_real_complex_fact

/-- The ray of direction `e^{iθ}` from `0`: the points `r·e^{iθ}` with real `r ≥ 0`. -/
def ray (θ : ℝ) : Set ℂ := {w | ∃ r : ℝ, 0 ≤ r ∧ w = r * exp (θ * I)}

/-- A multiplication by a number that is not `0` keeps the angle between two arrows and its sense. -/
theorem oangle_mul (c p q : ℂ) (hc : c ≠ 0) :
    Complex.orientation.oangle (c * p) (c * q) = Complex.orientation.oangle p q := by
  have e : (starRingEnd ℂ) (c * p) * (c * q) =
      ((normSq c : ℝ) : ℂ) * ((starRingEnd ℂ) p * q) := by
    rw [map_mul, normSq_eq_conj_mul_self]
    ring
  rw [Complex.oangle, Complex.oangle, e, arg_ofReal_mul (normSq_pos.2 hc)]

/-- The square of a point of a ray. -/
theorem square (r θ : ℝ) :
    ((r : ℂ) * exp (θ * I)) ^ 2 = ((r ^ 2 : ℝ) : ℂ) * exp ((2 * θ : ℝ) * I) := by
  rw [mul_pow, ← exp_natCast_mul]
  push_cast
  ring_nf

/-- The claim `m3`. -/
theorem certificate :
    -- two paths `γ`, `δ` that are at `z` at the times `s`, `t` with the velocities `p`, `q`
    (∀ (f : ℂ → ℂ) (z d : ℂ), HasDerivAt f d z →
      ∀ (γ δ : ℝ → ℂ) (s t : ℝ) (p q : ℂ), γ s = z → δ t = z →
        HasDerivAt γ p s → HasDerivAt δ q t → p ≠ 0 → q ≠ 0 →
        -- the images are at `f(z)` and have the velocities `f'(z)p` and `f'(z)q`
        (f (γ s) = f z ∧ f (δ t) = f z ∧ HasDerivAt (fun x => f (γ x)) (d * p) s ∧
          HasDerivAt (fun x => f (δ x)) (d * q) t) ∧
        (d ≠ 0 → d * p ≠ 0 ∧ d * q ≠ 0 ∧ d * q / (d * p) = q / p ∧
          Complex.orientation.oangle (d * p) (d * q) = Complex.orientation.oangle p q)) ∧
    -- `z²` on the rays from `0`
    (∀ θ : ℝ, (fun z : ℂ => z ^ 2) '' ray θ = ray (2 * θ)) ∧
    -- `z²` on the two axes
    (fun z : ℂ => z ^ 2) '' {z | z.im = 0} = {w | ∃ x : ℝ, 0 ≤ x ∧ w = (x : ℂ)} ∧
    (fun z : ℂ => z ^ 2) '' {z | z.re = 0} = {w | ∃ x : ℝ, x ≤ 0 ∧ w = (x : ℂ)} := by
  refine ⟨?_, fun θ => ?_, ?_, ?_⟩
  · intro f z d hf γ δ s t p q hs ht hγ hδ hp hq
    refine ⟨⟨by rw [hs], by rw [ht], ?_, ?_⟩, fun hd => ⟨mul_ne_zero hd hp, mul_ne_zero hd hq,
      mul_div_mul_left q p hd, oangle_mul d p q hd⟩⟩
    · exact HasDerivAt.comp_of_eq s hf hγ hs.symm
    · exact HasDerivAt.comp_of_eq t hf hδ ht.symm
  · ext w
    constructor
    · rintro ⟨_, ⟨r, _, rfl⟩, rfl⟩
      exact ⟨r ^ 2, sq_nonneg r, square r θ⟩
    · rintro ⟨r, hr, rfl⟩
      refine ⟨_, ⟨√r, Real.sqrt_nonneg r, rfl⟩, ?_⟩
      simp only [square, Real.sq_sqrt hr]
  · ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨z.re ^ 2, sq_nonneg _, ?_⟩
      have e : z = z.re := Complex.ext rfl (by simpa using hz)
      simp only
      rw [e, ofReal_re]
      push_cast
      rfl
    · rintro ⟨x, hx, rfl⟩
      refine ⟨(√x : ℝ), ofReal_im _, ?_⟩
      simp only [← ofReal_pow, Real.sq_sqrt hx]
  · ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨-z.im ^ 2, neg_nonpos.2 (sq_nonneg _), ?_⟩
      have e : z = z.im * I := Complex.ext (by simpa using hz) (by simp)
      have e₂ : z ^ 2 = (z.im * I) ^ 2 := congrArg (· ^ 2) e
      simp only [e₂, mul_pow, I_sq]
      push_cast
      ring
    · rintro ⟨x, hx, rfl⟩
      refine ⟨(√(-x) : ℝ) * I, by simp, ?_⟩
      simp only [mul_pow, I_sq, ← ofReal_pow, Real.sq_sqrt (neg_nonneg.2 hx)]
      push_cast
      ring

end Arche.Developments.SquareEveryPoint.Claim3
