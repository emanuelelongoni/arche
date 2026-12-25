import Arche.Lessons.First.W5Operators.PointValue
import Arche.Lessons.First.W5Operators.PolynomialSlope

set_option autoImplicit false

namespace Arche.Developments.HairsBreadth.Claim3

/-!
Certificate for the claim `m3` of `dev.ana.operators.bounded.hairs-breadth`: the table of the three
instruments in the section "It depends on what you call near".

The space of the continuous functions on `[0,1]`, its two lengths `maxNorm` and `meanNorm` and the
functional `mean` (the integral) are those of `ana.operators.eg-point-value`. The largest height of
a polynomial and its slope at `1` are those of `ana.operators.false-all-continuous`.
-/

open Set Polynomial
open Arche.Lessons.First.W5Near.NormMetric (IsNorm)
open Arche.Lessons.First.W5Operators.Continuous
open Arche.Lessons.First.W5Operators.PointValue
open Arche.Lessons.First.W5Operators.PolynomialSlope (slope slope_pow)

/-- The height at the right end, `f(1)`. -/
def height : Space →ₗ[ℝ] ℝ where
  toFun f := f ⟨1, right_mem_Icc.2 zero_le_one⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A polynomial as a continuous function on `[0,1]`. -/
noncomputable def curve : ℝ[X] →ₗ[ℝ] Space where
  toFun p := ⟨fun x => p.eval (x : ℝ), by fun_prop⟩
  map_add' p q := by ext x; simp
  map_smul' t p := by ext x; simp

/-- The largest height of a polynomial over `[0,1]`. -/
noncomputable abbrev polyMax : ℝ[X] → ℝ := Arche.Lessons.First.W5Operators.PolynomialSlope.maxNorm

/-- The area between a polynomial and the axis over `[0,1]`. -/
noncomputable def polyArea (p : ℝ[X]) : ℝ := ∫ x in (0 : ℝ)..1, |p.eval x|

/-- It is the length `meanNorm` of the curve. -/
theorem polyArea_eq (p : ℝ[X]) : polyArea p = meanNorm (curve p) := by
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le zero_le_one] at hx
  simp only [ext_apply _ hx]
  rfl

theorem polyArea_isNorm : IsNorm ℝ polyArea := by
  refine ⟨fun p => ?_, fun p h => ?_, fun t p => ?_, fun p q => ?_⟩
  · rw [polyArea_eq]; exact meanNorm_isNorm.nonneg _
  · rw [polyArea_eq] at h
    have h0 := meanNorm_isNorm.eq_zero _ h
    refine p.eq_zero_of_infinite_isRoot ((Icc_infinite zero_lt_one).mono fun x hx => ?_)
    exact DFunLike.congr_fun h0 (⟨x, hx⟩ : Icc (0 : ℝ) 1)
  · rw [polyArea_eq, polyArea_eq, map_smul, meanNorm_isNorm.smul]
  · rw [polyArea_eq, polyArea_eq, polyArea_eq, map_add]
    exact meanNorm_isNorm.add_le _ _

theorem polyArea_pow (n : ℕ) : polyArea (X ^ n) = 1 / ((n : ℝ) + 1) := by
  have : polyArea (X ^ n) = ∫ x in (0 : ℝ)..1, x ^ n := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le zero_le_one] at hx
    simp [abs_of_nonneg hx.1]
  rw [this, integral_pow]
  simp

/-- The claim `m3`. `Serves N N' T C` says that `C ≥ 0` is a factor for `T`, `Bounded` that there is
one, and `opNorm` is the least one. -/
theorem certificate :
    -- both lengths are norms, and the first is the largest height
    (IsNorm ℝ maxNorm ∧ IsNorm ℝ meanNorm ∧
      (∀ f : Space, IsGreatest (range fun x => |f x|) (maxNorm f)) ∧
      (∀ f : Space, meanNorm f = ∫ x in (0 : ℝ)..1, |ext f x|) ∧
      ∀ f : Space, mean f = ∫ x in (0 : ℝ)..1, ext f x) ∧
    -- length: largest height. The height at the end and the area have the norm 1
    ((Serves maxNorm (fun y => |y|) height 1 ∧ opNorm maxNorm (fun y => |y|) height = 1) ∧
      Serves maxNorm (fun y => |y|) mean 1 ∧ opNorm maxNorm (fun y => |y|) mean = 1) ∧
    -- length: area. The area has the norm 1, the height at the end has no factor, by `xⁿ`
    ((Serves meanNorm (fun y => |y|) mean 1 ∧ opNorm meanNorm (fun y => |y|) mean = 1) ∧
      (∀ n : ℕ, height (curve (X ^ n)) = 1 ∧ meanNorm (curve (X ^ n)) = 1 / ((n : ℝ) + 1)) ∧
      ¬ ∃ C : ℝ, ∀ f : Space, |height f| ≤ C * meanNorm f) ∧
    -- the slope at the end, on the polynomials: no factor for either length
    ((∀ p, slope p = (derivative p).eval 1) ∧ IsNorm ℝ polyMax ∧ IsNorm ℝ polyArea ∧
      (∀ p, IsGreatest ((fun x => |p.eval x|) '' Icc 0 1) (polyMax p)) ∧
      (¬ ∃ C : ℝ, ∀ p, |slope p| ≤ C * polyMax p) ∧
      ¬ ∃ C : ℝ, ∀ p, |slope p| ≤ C * polyArea p) := by
  obtain ⟨-, i1, n1, n1'⟩ := at_one
  have serve : Serves maxNorm (fun y => |y|) height 1 :=
    ⟨zero_le_one, fun f => by rw [one_mul]; exact le_maxNorm f _⟩
  have h1 : height 1 = 1 := rfl
  have hp : ∀ n : ℕ, height (curve (X ^ n)) = 1 := fun n => by
    change (X ^ n : ℝ[X]).eval 1 = 1
    simp
  have hm : ∀ n : ℕ, meanNorm (curve (X ^ n)) = 1 / ((n : ℝ) + 1) := fun n => by
    rw [← polyArea_eq, polyArea_pow]
  refine ⟨⟨maxNorm_isNorm, meanNorm_isNorm, maxNorm_isGreatest, fun _ => rfl, fun _ => rfl⟩,
    ⟨⟨serve, opNorm_eq maxNorm_isNorm serve n1.le (by simp [h1])⟩, serve_max.2,
      opNorm_eq maxNorm_isNorm serve_max.2 n1.le (by simp [i1])⟩,
    ⟨⟨serve_mean, opNorm_eq meanNorm_isNorm serve_mean n1'.le (by simp [i1])⟩,
      fun n => ⟨hp n, hm n⟩, ?_⟩,
    fun _ => rfl, Arche.Lessons.First.W5Operators.PolynomialSlope.maxNorm_isNorm, polyArea_isNorm,
    Arche.Lessons.First.W5Operators.PolynomialSlope.maxNorm_isGreatest, ?_, ?_⟩
  · rintro ⟨C, hC⟩
    obtain ⟨n, hn⟩ := exists_nat_gt C
    have := hC (curve (X ^ n))
    rw [hp, hm, abs_one, mul_one_div, le_div_iff₀ (by positivity)] at this
    linarith
  · rintro ⟨C, hC⟩
    obtain ⟨n, hn⟩ := exists_nat_gt C
    have := hC (X ^ n)
    have one : polyMax (X ^ n) = 1 := Arche.Lessons.First.W5Operators.PolynomialSlope.maxNorm_pow n
    rw [slope_pow, one, Nat.abs_cast] at this
    linarith
  · rintro ⟨C, hC⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (max C 1)
    have hC1 := (le_max_left _ _).trans_lt hn
    have h1 := (le_max_right _ _).trans_lt hn
    have := hC (X ^ n)
    rw [slope_pow, polyArea_pow, Nat.abs_cast, mul_one_div, le_div_iff₀ (by positivity)] at this
    nlinarith

end Arche.Developments.HairsBreadth.Claim3
