import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Period doubling

`f x μ` is the map `f_μ` at the point `x`. It is taken `C⁴` on all of `ℝ²` (the atom asks this
near `(0,0)` only). Partial derivatives are derivatives of the one-variable sections.
-/

open Set Filter Topology

noncomputable section

namespace Arche.Lessons.DynamicsTwo.PeriodDoubling

/-- The derivative of a `C¹` function of two variables in the direction `(1, 0)` is the
derivative of the section in `x`. -/
lemma partial_x {P : ℝ × ℝ → ℝ} (hP : ContDiff ℝ 1 P) (x μ : ℝ) :
    HasDerivAt (fun y => P (y, μ)) (fderiv ℝ P (x, μ) (1, 0)) x := by
  have h1 : HasDerivAt (fun y : ℝ => (y, μ)) ((1 : ℝ), (0 : ℝ)) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x μ)
  exact (hP.differentiable one_ne_zero (x, μ)).hasFDerivAt.comp_hasDerivAt x h1

lemma partial_μ {P : ℝ × ℝ → ℝ} (hP : ContDiff ℝ 1 P) (x μ : ℝ) :
    HasDerivAt (fun ν => P (x, ν)) (fderiv ℝ P (x, μ) (0, 1)) μ := by
  have h1 : HasDerivAt (fun ν : ℝ => (x, ν)) ((0 : ℝ), (1 : ℝ)) μ :=
    (hasDerivAt_const μ x).prodMk (hasDerivAt_id μ)
  exact (hP.differentiable one_ne_zero (x, μ)).hasFDerivAt.comp_hasDerivAt μ h1

/-- The integral `∫₀¹ ∂P/∂x (t x, μ) dt`. -/
def quot (P : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := ∫ t in (0 : ℝ)..1, fderiv ℝ P (t * p.1, p.2) (1, 0)

/-- Dividing by `x`: if `P(0, μ) = 0` and `P` is `Cⁿ⁺¹`, then `P(x, μ) = x Q(x, μ)` with
`Q(x, μ) = ∫₀¹ ∂P/∂x (t x, μ) dt`, which is `Cⁿ` (the derivative under the integral sign is
Mathlib's `ContDiff.parametric_intervalIntegral`), and `Q(0, μ) = ∂P/∂x (0, μ)`. -/
lemma divide {P : ℝ × ℝ → ℝ} {n : ℕ} (hP : ContDiff ℝ (n + 1) P) (h0 : ∀ μ, P (0, μ) = 0) :
    ContDiff ℝ n (quot P) ∧ (∀ p, P p = p.1 * quot P p) ∧
      ∀ μ, quot P (0, μ) = fderiv ℝ P (0, μ) (1, 0) := by
  have hd : ContDiff ℝ n (fderiv ℝ P) := hP.fderiv_right le_rfl
  have hP1 : ContDiff ℝ 1 P := hP.of_le (by exact_mod_cast Nat.le_add_left 1 n)
  refine ⟨?_, fun p => ?_, fun μ => ?_⟩
  · have hint : ContDiff ℝ (n : ℕ∞) fun q : (ℝ × ℝ) × ℝ => fderiv ℝ P (q.2 * q.1.1, q.1.2) (1, 0) := by
      have : ContDiff ℝ (n : ℕ∞) fun q : (ℝ × ℝ) × ℝ => (q.2 * q.1.1, q.1.2) := by fun_prop
      exact (hd.comp this).clm_apply contDiff_const
    exact hint.parametric_intervalIntegral
  · obtain ⟨x, μ⟩ := p
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t => P (t * x, μ))
        (x * fderiv ℝ P (t * x, μ) (1, 0)) t := by
      intro t _
      have h1 : HasDerivAt (fun t : ℝ => (t * x, μ)) (x, (0 : ℝ)) t := by
        have h := ((hasDerivAt_id t).mul_const x).prodMk (hasDerivAt_const t μ)
        simp only [id, one_mul] at h
        exact h
      have := (hP1.differentiable one_ne_zero (t * x, μ)).hasFDerivAt.comp_hasDerivAt t h1
      have e : ((x, (0 : ℝ)) : ℝ × ℝ) = x • ((1 : ℝ), (0 : ℝ)) := by simp
      rw [e, map_smul, smul_eq_mul] at this
      exact this
    have hcont : Continuous fun t : ℝ => x * fderiv ℝ P (t * x, μ) (1, 0) := by
      have : Continuous fun t : ℝ => fderiv ℝ P (t * x, μ) := hd.continuous.comp (by fun_prop)
      exact continuous_const.mul (this.clm_apply continuous_const)
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)
    simp only [one_mul, zero_mul, h0, sub_zero, intervalIntegral.integral_const_mul] at this
    rw [← this]
    rfl
  · simp [quot]

section Map

variable (f : ℝ → ℝ → ℝ)

/-- `g(x, μ) - x`, with `g(x, μ) = f_μ(f_μ(x))`. -/
def P1 (p : ℝ × ℝ) : ℝ := f (f p.1 p.2) p.2 - p.1

/-- `f(x, μ) - x`. -/
def P2 (p : ℝ × ℝ) : ℝ := f p.1 p.2 - p.1

/-- The function `h` with `g(x, μ) - x = x h(x, μ)`. -/
def hh : ℝ × ℝ → ℝ := quot (P1 f)

/-- The function `k` with `f(x, μ) - x = x k(x, μ)`. -/
def kk : ℝ × ℝ → ℝ := quot (P2 f)

/-- The section `φ(x) = f(x, 0)`. -/
def φ (x : ℝ) : ℝ := f x 0

variable {f} (hf : ContDiff ℝ 4 (fun p : ℝ × ℝ => f p.1 p.2))
include hf

lemma P1_smooth : ContDiff ℝ 4 (P1 f) := by
  have : ContDiff ℝ 4 fun p : ℝ × ℝ => (f p.1 p.2, p.2) := hf.prodMk contDiff_snd
  exact (hf.comp this).sub contDiff_fst

lemma P2_smooth : ContDiff ℝ 4 (P2 f) := hf.sub contDiff_fst

lemma hasDerivAt_sec (x μ : ℝ) :
    HasDerivAt (fun y => f y μ) (deriv (fun y => f y μ) x) x :=
  ((partial_x (hf.of_le (by norm_num)) x μ).differentiableAt).hasDerivAt

lemma φ_smooth : ContDiff ℝ 4 (φ f) := hf.comp (contDiff_id.prodMk contDiff_const)

/-- Step 1: `∂g/∂x(0, μ) = (∂f/∂x(0, μ))²`, read for `P1 = g - x`. -/
lemma P1_x (h1 : ∀ μ, f 0 μ = 0) (μ : ℝ) :
    fderiv ℝ (P1 f) (0, μ) (1, 0) = deriv (fun y => f y μ) 0 ^ 2 - 1 := by
  have e1 := partial_x ((P1_smooth hf).of_le (by norm_num)) 0 μ
  have e2 : HasDerivAt (fun y => P1 f (y, μ))
      (deriv (fun y => f y μ) (f 0 μ) * deriv (fun y => f y μ) 0 - 1) 0 := by
    have := ((hasDerivAt_sec hf (f 0 μ) μ).comp 0 (hasDerivAt_sec hf 0 μ)).sub (hasDerivAt_id 0)
    exact this
  rw [e1.unique e2, h1]; ring

/-- Step 2, `h(0, μ) = (∂f/∂x(0, μ))² - 1`. -/
lemma hh_zero (h1 : ∀ μ, f 0 μ = 0) (μ : ℝ) :
    hh f (0, μ) = deriv (fun y => f y μ) 0 ^ 2 - 1 := by
  rw [hh, (divide (n := 3) (P1_smooth hf) (fun μ => by simp [P1, h1])).2.2, P1_x hf h1]

lemma hh_smooth (h1 : ∀ μ, f 0 μ = 0) : ContDiff ℝ 3 (hh f) :=
  (divide (n := 3) (P1_smooth hf) (fun μ => by simp [P1, h1])).1

lemma hh_eq (h1 : ∀ μ, f 0 μ = 0) (p : ℝ × ℝ) : P1 f p = p.1 * hh f p :=
  (divide (n := 3) (P1_smooth hf) (fun μ => by simp [P1, h1])).2.1 p

lemma kk_smooth (h1 : ∀ μ, f 0 μ = 0) : ContDiff ℝ 3 (kk f) :=
  (divide (n := 3) (P2_smooth hf) (fun μ => by simp [P2, h1])).1

lemma kk_eq (h1 : ∀ μ, f 0 μ = 0) (p : ℝ × ℝ) : P2 f p = p.1 * kk f p :=
  (divide (n := 3) (P2_smooth hf) (fun μ => by simp [P2, h1])).2.1 p

/-- Step 5: `k(0, 0) = ∂f/∂x(0, 0) - 1`. -/
lemma kk_zero (h1 : ∀ μ, f 0 μ = 0) : kk f (0, 0) = deriv (fun y => f y 0) 0 - 1 := by
  rw [kk, (divide (n := 3) (P2_smooth hf) (fun μ => by simp [P2, h1])).2.2]
  have e1 := partial_x ((P2_smooth hf).of_le (by norm_num)) 0 0
  have e2 : HasDerivAt (fun y => P2 f (y, 0)) (deriv (fun y => f y 0) 0 - 1) 0 :=
    (hasDerivAt_sec hf 0 0).sub (hasDerivAt_id 0)
  exact e1.unique e2

/-- Step 2: `∂h/∂μ(0, 0) = 2 · ∂f/∂x(0,0) · a`. -/
lemma hh_μ (h1 : ∀ μ, f 0 μ = 0) :
    fderiv ℝ (hh f) (0, 0) (0, 1) =
      2 * deriv (fun y => f y 0) 0 * deriv (fun μ => deriv (fun x => f x μ) 0) 0 := by
  have e1 := partial_μ ((hh_smooth hf h1).of_le (by norm_num)) 0 0
  -- `μ ↦ ∂f/∂x(0, μ)` is differentiable: it is `μ ↦ Df(0, μ)(1, 0)`.
  have hfx : ∀ μ, deriv (fun x => f x μ) 0 = fderiv ℝ (fun p : ℝ × ℝ => f p.1 p.2) (0, μ) (1, 0) :=
    fun μ => (hasDerivAt_sec hf 0 μ).unique (partial_x (hf.of_le (by norm_num)) 0 μ)
  have hdiff : DifferentiableAt ℝ (fun μ => deriv (fun x => f x μ) 0) 0 := by
    simp_rw [hfx]
    have hd : ContDiff ℝ 3 (fderiv ℝ fun p : ℝ × ℝ => f p.1 p.2) := hf.fderiv_right (by norm_num)
    have : ContDiff ℝ 3 fun μ : ℝ => fderiv ℝ (fun p : ℝ × ℝ => f p.1 p.2) (0, μ) (1, 0) :=
      (hd.comp (contDiff_const.prodMk contDiff_id)).clm_apply contDiff_const
    exact this.differentiable (by norm_num) 0
  have e2 : HasDerivAt (fun μ => hh f (0, μ))
      (2 * deriv (fun y => f y 0) 0 * deriv (fun μ => deriv (fun x => f x μ) 0) 0) 0 := by
    have := (hdiff.hasDerivAt.pow 2).sub_const 1
    simp only [hh_zero hf h1]
    convert this using 1
    norm_num
  exact e1.unique e2

/-- Step 1 at `μ = 0`: the derivatives of order `1, 2, 3` of `G(x) = g(x, 0) = φ(φ(x))` at `0`
are `1`, `0` and `-2φ'''(0) - 3φ''(0)²`, by the chain rule from `φ(0) = 0` and `φ'(0) = -1`. -/
lemma jets (h1 : ∀ μ, f 0 μ = 0) (h2 : deriv (φ f) 0 = -1) :
    let G : ℝ → ℝ := fun x => φ f (φ f x)
    deriv G 0 = 1 ∧ deriv (deriv G) 0 = 0 ∧
      deriv (deriv (deriv G)) 0 = -2 * iteratedDeriv 3 (φ f) 0 -
        3 * iteratedDeriv 2 (φ f) 0 ^ 2 := by
  intro G
  have hφ := φ_smooth hf
  set φ1 := deriv (φ f)
  set φ2 := deriv φ1
  set φ3 := deriv φ2
  have d0 : Differentiable ℝ (φ f) := hφ.differentiable (by norm_num)
  have d1 : Differentiable ℝ φ1 :=
    (ContDiff.iterate_deriv' 3 1 (hφ.of_le (by norm_num))).differentiable (by norm_num)
  have d2 : Differentiable ℝ φ2 :=
    (ContDiff.iterate_deriv' 2 2 (hφ.of_le (by norm_num))).differentiable (by norm_num)
  have d3 : Differentiable ℝ φ3 :=
    (ContDiff.iterate_deriv' 1 3 (hφ.of_le (by norm_num))).differentiable (by norm_num)
  have p0 : φ f 0 = 0 := h1 0
  have G1 : ∀ x, HasDerivAt G (φ1 (φ f x) * φ1 x) x := fun x =>
    (d0 (φ f x)).hasDerivAt.comp x (d0 x).hasDerivAt
  have eG1 : deriv G = fun x => φ1 (φ f x) * φ1 x := funext fun x => (G1 x).deriv
  have G2 : ∀ x, HasDerivAt (fun x => φ1 (φ f x) * φ1 x)
      (φ2 (φ f x) * φ1 x * φ1 x + φ1 (φ f x) * φ2 x) x := fun x =>
    ((d1 (φ f x)).hasDerivAt.comp x (d0 x).hasDerivAt).mul (d1 x).hasDerivAt
  have eG2 : deriv (deriv G) = fun x => φ2 (φ f x) * φ1 x * φ1 x + φ1 (φ f x) * φ2 x := by
    rw [eG1]; exact funext fun x => (G2 x).deriv
  have G3 : HasDerivAt (fun x => φ2 (φ f x) * φ1 x * φ1 x + φ1 (φ f x) * φ2 x)
      ((φ3 (φ f 0) * φ1 0 * φ1 0 + φ2 (φ f 0) * φ2 0) * φ1 0 + φ2 (φ f 0) * φ1 0 * φ2 0 +
        (φ2 (φ f 0) * φ1 0 * φ2 0 + φ1 (φ f 0) * φ3 0)) 0 := by
    have a1 := (d2 (φ f 0)).hasDerivAt.comp 0 (d0 0).hasDerivAt
    have a2 := (d1 0).hasDerivAt
    have a3 := (d1 (φ f 0)).hasDerivAt.comp 0 (d0 0).hasDerivAt
    have a4 := (d2 0).hasDerivAt
    exact ((a1.mul a2).mul a2).add (a3.mul a4)
  have i2 : iteratedDeriv 2 (φ f) 0 = φ2 0 := by
    simp [iteratedDeriv_succ, φ2, φ1]
  have i3 : iteratedDeriv 3 (φ f) 0 = φ3 0 := by
    simp [iteratedDeriv_succ, φ3, φ2, φ1]
  refine ⟨?_, ?_, ?_⟩
  · rw [eG1]; simp only [p0]; rw [show φ1 0 = -1 from h2]; norm_num
  · rw [eG2]; simp only [p0]; rw [show φ1 0 = -1 from h2]; ring
  · rw [eG2, G3.deriv, i2, i3, p0, show φ1 0 = -1 from h2]; ring

/-- Step 4, the derivatives of `H(x) = h(x, 0)`: from `x H(x) = G(x) - x`, differentiated three
times, `H(0) = 0`, `H'(0) = 0` and `H''(0) = G'''(0) / 3`. -/
lemma Hjets (h1 : ∀ μ, f 0 μ = 0) (h2 : deriv (φ f) 0 = -1) :
    let H : ℝ → ℝ := fun x => hh f (x, 0)
    H 0 = 0 ∧ deriv H 0 = 0 ∧
      deriv (deriv H) 0 = (-2 * iteratedDeriv 3 (φ f) 0 - 3 * iteratedDeriv 2 (φ f) 0 ^ 2) / 3 := by
  intro H
  obtain ⟨j1, j2, j3⟩ := jets hf h1 h2
  set G : ℝ → ℝ := fun x => φ f (φ f x)
  have hφ := φ_smooth hf
  have hH : ContDiff ℝ 3 H := (hh_smooth hf h1).comp (contDiff_id.prodMk contDiff_const)
  have hG : ContDiff ℝ 4 G := hφ.comp hφ
  have dH0 : Differentiable ℝ H := hH.differentiable (by norm_num)
  have dH1 : Differentiable ℝ (deriv H) :=
    (ContDiff.iterate_deriv' 2 1 (hH.of_le (by norm_num))).differentiable (by norm_num)
  have dH2 : Differentiable ℝ (deriv (deriv H)) :=
    (ContDiff.iterate_deriv' 1 2 (hH.of_le (by norm_num))).differentiable (by norm_num)
  have dG0 : Differentiable ℝ G := hG.differentiable (by norm_num)
  have dG1 : Differentiable ℝ (deriv G) :=
    (ContDiff.iterate_deriv' 3 1 (hG.of_le (by norm_num))).differentiable (by norm_num)
  have dG2 : Differentiable ℝ (deriv (deriv G)) :=
    (ContDiff.iterate_deriv' 2 2 (hG.of_le (by norm_num))).differentiable (by norm_num)
  -- `x H(x) = G(x) - x`.
  have E0 : (fun x => x * H x) = fun x => G x - x := by
    funext x
    have := hh_eq hf h1 (x, 0)
    simp only [P1] at this
    rw [← this]; rfl
  have E1 : (fun x => H x + x * deriv H x) = fun x => deriv G x - 1 := by
    funext x
    have a : HasDerivAt (fun y => y * H y) (1 * H x + x * deriv H x) x :=
      (hasDerivAt_id' x).mul (dH0 x).hasDerivAt
    have b : HasDerivAt (fun y => G y - y) (deriv G x - 1) x :=
      (dG0 x).hasDerivAt.sub (hasDerivAt_id' x)
    rw [E0, one_mul] at a
    exact a.unique b
  have E2 : (fun x => deriv H x + (deriv H x + x * deriv (deriv H) x)) =
      fun x => deriv (deriv G) x := by
    funext x
    have a : HasDerivAt (fun y => H y + y * deriv H y)
        (deriv H x + (1 * deriv H x + x * deriv (deriv H) x)) x :=
      (dH0 x).hasDerivAt.add ((hasDerivAt_id' x).mul (dH1 x).hasDerivAt)
    have b : HasDerivAt (fun y => deriv G y - 1) (deriv (deriv G) x) x :=
      (dG1 x).hasDerivAt.sub_const (1 : ℝ)
    rw [E1, one_mul] at a
    exact a.unique b
  have E3 : deriv (deriv H) 0 + (deriv (deriv H) 0 +
      (deriv (deriv H) 0 + 0 * deriv (deriv (deriv H)) 0)) = deriv (deriv (deriv G)) 0 := by
    have a : HasDerivAt (fun y => deriv H y + (deriv H y + y * deriv (deriv H) y))
        (deriv (deriv H) 0 + (deriv (deriv H) 0 +
          (1 * deriv (deriv H) 0 + 0 * deriv (deriv (deriv H)) 0))) 0 :=
      (dH1 0).hasDerivAt.add ((dH1 0).hasDerivAt.add ((hasDerivAt_id' 0).mul (dH2 0).hasDerivAt))
    rw [E2, one_mul] at a
    exact a.unique (dG2 0).hasDerivAt
  have e1 := congrFun E1 0
  have e2 := congrFun E2 0
  simp only [zero_mul, add_zero, j1, j2] at e1 e2 E3
  refine ⟨by linarith, by linarith, ?_⟩
  rw [← j3, ← E3]; ring

end Map

/-- top.dynamics.period-doubling.proof. Let `f` be `C⁴` with `f(0, μ) = 0`,
`∂f/∂x(0,0) = -1`, `a = ∂²f/∂μ∂x(0,0) ≠ 0` and `c = A² + B ≠ 0`. Then there are `r, s > 0` and a
`C²` function `m : (-r, r) → (-s, s)` with `m(0) = 0`, `m'(0) = 0`, `m''(0) = -2c/a` such that
(a) for `0 < |x| < r`, `|μ| < s`: `f_μ(f_μ(x)) = x ↔ μ = m(x)`, and then `f_μ(x) ≠ x`;
(b) for small `μ ≠ 0` of the sign of `-c/a` there are exactly two such `x`, one positive and one
negative, exchanged by `f_μ`, and none for `μ` of the other sign. -/
theorem certificate (f : ℝ → ℝ → ℝ) (hf : ContDiff ℝ 4 (fun p : ℝ × ℝ => f p.1 p.2))
    (h1 : ∀ μ, f 0 μ = 0) (h2 : deriv (fun x => f x 0) 0 = -1)
    (h3 : deriv (fun μ => deriv (fun x => f x μ) 0) 0 ≠ 0)
    (h4 : (iteratedDeriv 2 (fun x => f x 0) 0 / 2) ^ 2 + iteratedDeriv 3 (fun x => f x 0) 0 / 6 ≠ 0) :
    let a := deriv (fun μ => deriv (fun x => f x μ) 0) 0
    let c := (iteratedDeriv 2 (fun x => f x 0) 0 / 2) ^ 2 + iteratedDeriv 3 (fun x => f x 0) 0 / 6
    ∃ r > 0, ∃ s > 0, ∃ m : ℝ → ℝ, MapsTo m (Ioo (-r) r) (Ioo (-s) s) ∧
      ContDiffOn ℝ 2 m (Ioo (-r) r) ∧ m 0 = 0 ∧ deriv m 0 = 0 ∧ deriv (deriv m) 0 = -2 * c / a ∧
      (∀ x μ, |x| < r → x ≠ 0 → |μ| < s →
        (f (f x μ) μ = x ↔ μ = m x) ∧ (f (f x μ) μ = x → f x μ ≠ x)) ∧
      ∃ s₀ > 0, ∀ μ, μ ≠ 0 → |μ| < s₀ →
        (0 < μ * (-c / a) → ∃ x₁ x₂, 0 < x₁ ∧ x₁ < r ∧ -r < x₂ ∧ x₂ < 0 ∧
          f (f x₁ μ) μ = x₁ ∧ f (f x₂ μ) μ = x₂ ∧ f x₁ μ = x₂ ∧ f x₂ μ = x₁ ∧
          ∀ x, |x| < r → x ≠ 0 → f (f x μ) μ = x → x = x₁ ∨ x = x₂) ∧
        (μ * (-c / a) < 0 → ∀ x, |x| < r → x ≠ 0 → f (f x μ) μ ≠ x) := by
  intro a c
  have h2' : deriv (φ f) 0 = -1 := h2
  obtain ⟨H0, H1, H2⟩ := Hjets hf h1 h2'
  set H : ℝ → ℝ := fun x => hh f (x, 0) with hH
  have hc : deriv (deriv H) 0 = -4 * c := by
    have eφ : φ f = fun x => f x 0 := rfl
    rw [H2, eφ]; simp only [c]; ring
  have hsm := hh_smooth hf h1
  have hh00 : hh f (0, 0) = 0 := H0
  -- Step 2: `∂h/∂μ(0,0) = -2a ≠ 0`.
  have hμ0 : fderiv ℝ (hh f) (0, 0) (0, 1) = -2 * a := by
    rw [hh_μ hf h1, h2]; ring
  have ha : a ≠ 0 := h3
  have hμne : -2 * a ≠ 0 := by simpa using ha
  -- Step 3: the implicit function.
  have hcd : ContDiffAt ℝ 2 (hh f) ((0 : ℝ), (0 : ℝ)) := (hsm.of_le (by norm_num)).contDiffAt
  have hinv : (fderiv ℝ (hh f) ((0 : ℝ), (0 : ℝ)) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (-2 * a) hμne), ?_⟩
    apply ContinuousLinearMap.ext_ring
    simp [hμ0]
  have hpn : (2 : WithTop ℕ∞) ≠ 0 := by norm_num
  obtain ⟨m, hm0, hiff, happ, hmC⟩ : ∃ m : ℝ → ℝ, m 0 = 0 ∧
      (∀ᶠ v in 𝓝 ((0 : ℝ), (0 : ℝ)), hh f v = hh f (0, 0) ↔ m v.1 = v.2) ∧
      (∀ᶠ x in 𝓝 (0 : ℝ), hh f (x, m x) = hh f (0, 0)) ∧ ContDiffAt ℝ 2 m 0 :=
    ⟨_, hcd.implicitFunction_apply_self hpn hinv,
      hcd.eventually_apply_eq_iff_implicitFunction hpn hinv,
      hcd.eventually_apply_implicitFunction hpn hinv, hcd.contDiffAt_implicitFunction hpn hinv⟩
  simp only [hh00] at hiff happ
  -- The box where `h = 0` is the graph of `m`.
  obtain ⟨ε, hε, hbox⟩ := Metric.eventually_nhds_iff.1 hiff
  have box : ∀ x μ, |x| < ε → |μ| < ε → (hh f (x, μ) = 0 ↔ μ = m x) := by
    intro x μ hx hμ
    have := @hbox (x, μ) (by simp [Prod.dist_eq, hx, hμ])
    rw [this]; exact eq_comm
  -- Step 5: `k < -1` near `(0,0)`.
  have hk00 : kk f (0, 0) = -2 := by rw [kk_zero hf h1, h2]; norm_num
  obtain ⟨δk, hδk, hkbox⟩ := Metric.eventually_nhds_iff.1
    ((kk_smooth hf h1).continuous.continuousAt.eventually (gt_mem_nhds (show kk f (0,0) < -1 by
      rw [hk00]; norm_num)))
  set s := min ε δk with hs
  have hs0 : 0 < s := lt_min hε hδk
  -- `m` is `C²` near `0` and continuous at `0`.
  obtain ⟨u, hu, hmu⟩ := hmC.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨δ1, hδ1, hball1⟩ := Metric.mem_nhds_iff.1 hu
  obtain ⟨δ2, hδ2, hm2⟩ := Metric.eventually_nhds_iff.1
    (hmC.continuousAt.eventually (Metric.ball_mem_nhds (m 0) hs0))
  -- Step 4: differentiate `h(x, m(x)) = 0`.
  have hdm : ∀ x ∈ Metric.ball (0 : ℝ) δ1, HasDerivAt m (deriv m x) x := fun x hx =>
    ((hmu.differentiableOn (by norm_num)) x (hball1 hx)).differentiableAt
      (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hx) hball1) |>.hasDerivAt
  set hx : ℝ × ℝ → ℝ := fun p => fderiv ℝ (hh f) p (1, 0)
  set hμ : ℝ × ℝ → ℝ := fun p => fderiv ℝ (hh f) p (0, 1)
  have hd1 : ContDiff ℝ 2 (fderiv ℝ (hh f)) := hsm.fderiv_right (by norm_num)
  have hxC : ContDiff ℝ 2 hx := hd1.clm_apply contDiff_const
  have hμC : ContDiff ℝ 2 hμ := hd1.clm_apply contDiff_const
  have chain : ∀ x ∈ Metric.ball (0 : ℝ) δ1,
      HasDerivAt (fun y => hh f (y, m y)) (hx (x, m x) + hμ (x, m x) * deriv m x) x := by
    intro x hxb
    have hc : HasDerivAt (fun y => (y, m y)) ((1 : ℝ), deriv m x) x :=
      (hasDerivAt_id x).prodMk (hdm x hxb)
    have := ((hsm.differentiable (by norm_num)) (x, m x)).hasFDerivAt.comp_hasDerivAt x hc
    have e : ((1 : ℝ), deriv m x) = ((1 : ℝ), (0 : ℝ)) + deriv m x • ((0 : ℝ), (1 : ℝ)) := by simp
    rw [e, map_add, map_smul, smul_eq_mul, mul_comm] at this
    exact this
  have hzero : ∀ᶠ y in 𝓝 (0 : ℝ), hx (y, m y) + hμ (y, m y) * deriv m y = 0 := by
    filter_upwards [happ.eventually_nhds, Metric.ball_mem_nhds (0 : ℝ) hδ1] with y hy hyb
    exact (chain y hyb).unique ((hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq hy)
  -- `∂h/∂x(x, 0) = H'(x)`.
  have hxH : ∀ x, hx (x, 0) = deriv H x := fun x =>
    (partial_x (hsm.of_le (by norm_num)) x 0).unique
      (((hsm.comp (contDiff_id.prodMk contDiff_const)).differentiable (by norm_num) x).hasDerivAt)
  have hx00 : hx (0, 0) = 0 := by rw [hxH]; exact H1
  have hμ00 : hμ (0, 0) = -2 * a := hμ0
  have hm'0 : deriv m 0 = 0 := by
    have := hzero.self_of_nhds
    rw [hm0, hx00, hμ00, zero_add] at this
    exact (mul_eq_zero.1 this).resolve_left hμne
  -- The second derivative.
  have hdm' : HasDerivAt (deriv m) (deriv (deriv m) 0) 0 := by
    have h1' : ContDiffAt ℝ 1 (fderiv ℝ m) 0 := hmC.fderiv_right (by norm_num)
    have : ContDiffAt ℝ 1 (deriv m) 0 := by
      have := h1'.clm_apply (contDiffAt_const (c := (1 : ℝ)))
      simpa [fderiv_apply_one_eq_deriv] using this
    exact (this.differentiableAt (by norm_num)).hasDerivAt
  have hm''0 : deriv (deriv m) 0 = -2 * c / a := by
    have hc0 : HasDerivAt (fun y => (y, m y)) ((1 : ℝ), (0 : ℝ)) 0 := by
      have := (hasDerivAt_id (0 : ℝ)).prodMk (hdm 0 (Metric.mem_ball_self hδ1))
      rwa [hm'0] at this
    have A1 := ((hxC.differentiable (by norm_num)) (0, m 0)).hasFDerivAt.comp_hasDerivAt 0 hc0
    have A2 := ((hμC.differentiable (by norm_num)) (0, m 0)).hasFDerivAt.comp_hasDerivAt 0 hc0
    have A := A1.add (A2.mul hdm')
    have Z : HasDerivAt (fun y => hx (y, m y) + hμ (y, m y) * deriv m y) 0 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hzero
    have E := A.unique Z
    simp only [Function.comp_apply, hm0, hm'0, mul_zero, zero_add] at E
    -- `∂²h/∂x²(0,0) = H''(0) = -4c`.
    have hxx : fderiv ℝ hx (0, 0) (1, 0) = deriv (deriv H) 0 := by
      have e1 := partial_x (hxC.of_le (by norm_num)) 0 0
      have e2 : (fun y => hx (y, 0)) = deriv H := funext hxH
      rw [e2] at e1
      exact e1.unique (((ContDiff.iterate_deriv' 2 1 ((hsm.comp (contDiff_id.prodMk
        contDiff_const)).of_le (by norm_num))).differentiable (by norm_num) 0).hasDerivAt)
    rw [hxx, hc, hμ00] at E
    field_simp
    linarith
  -- Step 6, the sign of `m'`: `m'(x)/x → m''(0)`.
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = deriv (deriv m) 0 := ⟨_, rfl⟩
  have hσ0 : σ ≠ 0 := by
    rw [hσ, hm''0]; exact div_ne_zero (by simpa using h4) ha
  have hslope := hasDerivAt_iff_tendsto_slope.1 hdm'
  rw [← hσ] at hslope
  have hev : ∀ᶠ x in 𝓝[≠] (0 : ℝ), 0 < deriv m x / x * σ := by
    have : Tendsto (fun x => slope (deriv m) 0 x * σ) (𝓝[≠] 0) (𝓝 (σ * σ)) :=
      hslope.mul_const σ
    filter_upwards [this.eventually (lt_mem_nhds (mul_self_pos.2 hσ0))] with x hx
    simpa [slope_def_field, hm'0] using hx
  obtain ⟨δm, hδm, hmsign⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hev)
  set r := min (min ε δk) (min δ1 (min δ2 δm)) with hr
  have hr0 : 0 < r := lt_min (lt_min hε hδk) (lt_min hδ1 (lt_min hδ2 hδm))
  have hrε : r ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
  have hrk : r ≤ δk := (min_le_left _ _).trans (min_le_right _ _)
  have hr1 : r ≤ δ1 := (min_le_right _ _).trans (min_le_left _ _)
  have hr2 : r ≤ δ2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrm : r ≤ δm := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hsε : s ≤ ε := min_le_left _ _
  have hsk : s ≤ δk := min_le_right _ _
  have hIoo : ∀ x, x ∈ Ioo (-r) r ↔ |x| < r := fun x => by
    rw [mem_Ioo, abs_lt]
  have hball : ∀ {x δ : ℝ}, |x| < δ → x ∈ Metric.ball (0 : ℝ) δ := fun h => by
    simpa [Metric.mem_ball, Real.dist_eq] using h
  -- Step 5: no fixed points but zero.
  have nofix : ∀ x μ, |x| < r → x ≠ 0 → |μ| < s → f x μ ≠ x := by
    intro x μ hxr hx0 hμs e
    have hk := @hkbox (x, μ) (by
      simp only [Prod.dist_eq, Real.dist_eq, sub_zero]
      exact max_lt (hxr.trans_le hrk) (hμs.trans_le hsk))
    have := kk_eq hf h1 (x, μ)
    simp only [P2, e, sub_self] at this
    rcases mul_eq_zero.1 this.symm with h | h
    · exact hx0 h
    · rw [h] at hk; norm_num at hk
  -- Part (a).
  have partA : ∀ x μ, |x| < r → x ≠ 0 → |μ| < s →
      (f (f x μ) μ = x ↔ μ = m x) ∧ (f (f x μ) μ = x → f x μ ≠ x) := by
    intro x μ hxr hx0 hμs
    refine ⟨?_, fun _ => nofix x μ hxr hx0 hμs⟩
    have e := hh_eq hf h1 (x, μ)
    simp only [P1] at e
    rw [← box x μ (hxr.trans_le hrε) (hμs.trans_le hsε), ← sub_eq_zero, e]
    exact ⟨fun h => (mul_eq_zero.1 h).resolve_left hx0, fun h => by rw [h, mul_zero]⟩
  have mapsTo : MapsTo m (Ioo (-r) r) (Ioo (-s) s) := by
    intro x hx
    have := @hm2 x (hball (((hIoo x).1 hx).trans_le hr2))
    simpa [hm0, Metric.mem_ball, Real.dist_eq, abs_lt] using this
  have hcont : ContinuousOn m (Ioo (-r) r) := fun x hx =>
    ((hdm x (hball (((hIoo x).1 hx).trans_le hr1))).continuousAt).continuousWithinAt
  -- `ψ = σ m` rises on `[0, r)`, falls on `(-r, 0]`, and is positive away from `0`.
  set ψ : ℝ → ℝ := fun x => m x * σ with hψ
  have hψd : ∀ x, |x| < r → deriv ψ x = deriv m x * σ := fun x hx =>
    ((hdm x (hball (hx.trans_le hr1))).mul_const σ).deriv
  have hψc : ContinuousOn ψ (Ioo (-r) r) := hcont.mul continuousOn_const
  have hpos : ∀ x, |x| < r → x ≠ 0 → 0 < deriv m x / x * σ := fun x hx hx0 =>
    @hmsign x (by simpa [Real.dist_eq] using hx.trans_le hrm) hx0
  have mono : StrictMonoOn ψ (Ico 0 r) := by
    refine strictMonoOn_of_deriv_pos (convex_Ico 0 r) (hψc.mono fun x hx => ⟨by linarith [hx.1], hx.2⟩) ?_
    intro x hx
    rw [interior_Ico] at hx
    have hxr : |x| < r := by rw [abs_lt]; constructor <;> linarith [hx.1, hx.2]
    rw [hψd x hxr]
    have := hpos x hxr hx.1.ne'
    rw [div_mul_eq_mul_div, lt_div_iff₀ hx.1, zero_mul] at this
    exact this
  have anti : StrictAntiOn ψ (Ioc (-r) 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc (-r) 0) (hψc.mono fun x hx => ⟨hx.1, by linarith [hx.2]⟩) ?_
    intro x hx
    rw [interior_Ioc] at hx
    have hxr : |x| < r := by rw [abs_lt]; constructor <;> linarith [hx.1, hx.2]
    rw [hψd x hxr]
    have := hpos x hxr hx.2.ne
    rw [div_mul_eq_mul_div, lt_div_iff_of_neg hx.2, zero_mul] at this
    exact this
  have hψ0 : ψ 0 = 0 := by simp [ψ, hm0]
  have ψpos : ∀ x, |x| < r → x ≠ 0 → 0 < ψ x := by
    intro x hxr hx0
    rcases lt_or_gt_of_ne hx0 with h | h
    · have := anti ⟨by linarith [(abs_lt.1 hxr).1], h.le⟩ ⟨by linarith, le_rfl⟩ h
      rwa [hψ0] at this
    · have := mono ⟨le_rfl, hr0⟩ ⟨h.le, (abs_lt.1 hxr).2⟩ h
      rwa [hψ0] at this
  have hsign : ∀ μ, μ * (-c / a) = μ * σ / 2 := fun μ => by
    rw [hσ, hm''0]; ring
  refine ⟨r, hr0, s, hs0, m, mapsTo, hmu.mono fun x hx => hball1 (hball (((hIoo x).1 hx).trans_le hr1)),
    hm0, hm'0, hm''0, partA, ?_⟩
  -- Part (b).
  obtain ⟨δf, hδf, hfbox⟩ := Metric.eventually_nhds_iff.1
    (hf.continuous.continuousAt.eventually (Metric.ball_mem_nhds (f ((0 : ℝ), (0 : ℝ)).1
      ((0 : ℝ), (0 : ℝ)).2) hr0))
  set ρ := min (r / 2) δf with hρ
  have hρ0 : 0 < ρ := lt_min (by linarith) hδf
  have hρr : ρ < r := (min_le_left _ _).trans_lt (by linarith)
  have hρf : ρ ≤ δf := min_le_right _ _
  have hρ2 : |ρ / 2| < r := by rw [abs_of_pos (by linarith)]; linarith
  have hρ2' : |-(ρ / 2)| < r := by rw [abs_neg]; exact hρ2
  have tp := ψpos (ρ / 2) hρ2 (by linarith)
  have tm := ψpos (-(ρ / 2)) hρ2' (by linarith)
  set s₀ := min s (min δf (min (ψ (ρ / 2) / |σ|) (ψ (-(ρ / 2)) / |σ|))) with hs₀
  have hσa : 0 < |σ| := abs_pos.2 hσ0
  have hs₀0 : 0 < s₀ := lt_min hs0 (lt_min hδf (lt_min (div_pos tp hσa) (div_pos tm hσa)))
  refine ⟨s₀, hs₀0, fun μ hμ0 hμs₀ => ?_⟩
  have hμs : |μ| < s := hμs₀.trans_le (min_le_left _ _)
  have hμf : |μ| < δf := hμs₀.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hμp : |μ| * |σ| < ψ (ρ / 2) := by
    have := hμs₀.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    rwa [lt_div_iff₀ hσa] at this
  have hμm : |μ| * |σ| < ψ (-(ρ / 2)) := by
    have := hμs₀.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    rwa [lt_div_iff₀ hσa] at this
  -- The solutions are the zeros of `ψ - μσ`.
  have solve : ∀ x, |x| < r → x ≠ 0 → (f (f x μ) μ = x ↔ ψ x = μ * σ) := by
    intro x hxr hx0
    rw [(partA x μ hxr hx0 hμs).1]
    simp only [ψ]
    constructor
    · rintro rfl; rfl
    · intro h; exact (mul_right_cancel₀ hσ0 h).symm
  refine ⟨fun hsg => ?_, fun hsg => ?_⟩
  · have hμσ : 0 < μ * σ := by rw [hsign] at hsg; linarith
    have habs : μ * σ = |μ| * |σ| := by rw [← abs_mul, abs_of_pos hμσ]
    -- Existence on each side, by the intermediate value theorem.
    obtain ⟨x₁, hx₁, hψx₁⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ ρ / 2 by linarith)
      (hψc.mono fun x hx => (hIoo x).2 (by
        rw [abs_lt]; constructor <;> linarith [hx.1, hx.2]))
          (show μ * σ ∈ Icc (ψ 0) (ψ (ρ / 2)) from ⟨by rw [hψ0]; exact hμσ.le,
            by rw [habs]; exact hμp.le⟩)
    obtain ⟨x₂, hx₂, hψx₂⟩ := intermediate_value_Icc' (show -(ρ / 2) ≤ 0 by linarith)
      (hψc.mono fun x hx => (hIoo x).2 (by
        rw [abs_lt]; constructor <;> linarith [hx.1, hx.2]))
          (show μ * σ ∈ Icc (ψ 0) (ψ (-(ρ / 2))) from ⟨by rw [hψ0]; exact hμσ.le,
            by rw [habs]; exact hμm.le⟩)
    have hx₁0 : x₁ ≠ 0 := by rintro rfl; rw [hψ0] at hψx₁; linarith
    have hx₂0 : x₂ ≠ 0 := by rintro rfl; rw [hψ0] at hψx₂; linarith
    have hx₁p : 0 < x₁ := lt_of_le_of_ne hx₁.1 (Ne.symm hx₁0)
    have hx₂n : x₂ < 0 := lt_of_le_of_ne hx₂.2 hx₂0
    have hx₁r : |x₁| < r := by rw [abs_of_pos hx₁p]; linarith [hx₁.2]
    have hx₂r : |x₂| < r := by rw [abs_of_neg hx₂n]; linarith [hx₂.1]
    have per₁ : f (f x₁ μ) μ = x₁ := (solve x₁ hx₁r hx₁0).2 hψx₁
    have per₂ : f (f x₂ μ) μ = x₂ := (solve x₂ hx₂r hx₂0).2 hψx₂
    -- Uniqueness on each side, by monotonicity.
    have uniq : ∀ x, |x| < r → x ≠ 0 → f (f x μ) μ = x → x = x₁ ∨ x = x₂ := by
      intro x hxr hx0 hper
      have hψx := (solve x hxr hx0).1 hper
      rcases lt_or_gt_of_ne hx0 with h | h
      · right
        exact anti.injOn ⟨by linarith [(abs_lt.1 hxr).1], h.le⟩
          ⟨by linarith [(abs_lt.1 hx₂r).1], hx₂n.le⟩ (hψx.trans hψx₂.symm)
      · left
        exact mono.injOn ⟨h.le, (abs_lt.1 hxr).2⟩ ⟨hx₁p.le, (abs_lt.1 hx₁r).2⟩
          (hψx.trans hψx₁.symm)
    -- `y = f_μ(x₁)` is another solution near `0`, hence `x₂`.
    have hy : |f x₁ μ| < r := by
      have := @hfbox (x₁, μ) (by
        simp only [Prod.dist_eq, Real.dist_eq, sub_zero]
        refine max_lt ?_ hμf
        rw [abs_of_pos hx₁p]; linarith [hx₁.2, hρf])
      simpa [Metric.mem_ball, Real.dist_eq, h1] using this
    have hy0 : f x₁ μ ≠ 0 := by
      intro e; rw [e, h1] at per₁; exact hx₁0 per₁.symm
    have hyper : f (f (f x₁ μ) μ) μ = f x₁ μ := by rw [per₁]
    have hyx₁ : f x₁ μ ≠ x₁ := nofix x₁ μ hx₁r hx₁0 hμs
    have hyx₂ : f x₁ μ = x₂ := (uniq _ hy hy0 hyper).resolve_left hyx₁
    refine ⟨x₁, x₂, hx₁p, (abs_lt.1 hx₁r).2, (abs_lt.1 hx₂r).1, hx₂n, per₁, per₂, hyx₂, ?_, uniq⟩
    rw [← hyx₂, per₁]
  · have hμσ : μ * σ < 0 := by rw [hsign] at hsg; linarith
    intro x hxr hx0 hper
    have := (solve x hxr hx0).1 hper
    have := ψpos x hxr hx0
    linarith

end Arche.Lessons.DynamicsTwo.PeriodDoubling

end
