import Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Rims
import Arche.Lessons.GeoCauchy.Shared
import Arche.Lessons.Linear.SolidModels

/-! Exact arithmetic for the five sets. A pair of integers denotes a+bφ.
The strict comparison test uses the interval (3/2,2). Only true positive tests
will be needed. No approximation enters the supporting planes or lengths. -/

noncomputable section
namespace Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Golden

open Set Function Module
open scoped Real RealInnerProductSpace EuclideanGeometry
open Arche.Lessons.Polytopes
open Arche.Lessons.Polytopes.Shared Faces Football Sections Shared2 TwoDescriptions
open Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1 Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Geometry FacetList Regular


local notation "φ" => Real.goldenRatio
abbrev Pair := ℤ × ℤ
abbrev Triple := Pair × Pair × Pair

def value (x : Pair) : ℝ := x.1 + x.2 * φ
def plus (x y : Pair) : Pair := (x.1 + y.1, x.2 + y.2)
def minus (x y : Pair) : Pair := (x.1 - y.1, x.2 - y.2)
def times (x y : Pair) : Pair :=
  (x.1 * y.1 + x.2 * y.2, x.1 * y.2 + x.2 * y.1 + x.2 * y.2)
def positive (x : Pair) : Bool := decide (0 < 2*x.1 + 3*x.2 ∧ 0 ≤ x.1 + 2*x.2)

def vec (x : Triple) : Space :=
  WithLp.toLp 2 ![value x.1, value x.2.1, value x.2.2]
def product (x y : Triple) : Pair :=
  plus (plus (times x.1 y.1) (times x.2.1 y.2.1)) (times x.2.2 y.2.2)
def square (x y : Triple) : Pair :=
  minus (plus (product x x) (product y y)) (times (2,0) (product x y))

theorem value_plus (x y) : value (plus x y) = value x + value y := by
  simp [value,plus]; ring
theorem value_minus (x y) : value (minus x y) = value x - value y := by
  simp [value,minus]; ring
theorem value_times (x y) : value (times x y) = value x * value y := by
  simp [value,times]
  linear_combination -(x.2 : ℝ) * (y.2 : ℝ) * Real.goldenRatio_sq

theorem positivity_test {x} (h : positive x = true) : 0 < value x := by
  obtain ⟨a,b⟩ := of_decide_eq_true h
  have a' : 0 < 2*(x.1 : ℝ) + 3*x.2 := by exact_mod_cast a
  have b' : 0 ≤ (x.1 : ℝ) + 2*x.2 := by exact_mod_cast b
  have hi := Real.goldenRatio_lt_two
  have lo : 3 < 2 * φ := by nlinarith [Real.goldenRatio_sq,Real.one_lt_goldenRatio]
  unfold value
  linarith [mul_pos (sub_pos.mpr hi) a',mul_nonneg (sub_nonneg.mpr lo.le) b']

theorem inner (x y) : ⟪vec x,vec y⟫ = value (product x y) := by
  rw [Arche.Lessons.GeoCauchy.Shared.inner_eq]
  simp only [product,value_plus,value_times]
  rfl

theorem dist_sq (x y) : dist (vec x) (vec y) ^ 2 = value (square x y) := by
  rw [dist_eq_norm,norm_sub_sq_real, ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, inner,inner,inner]
  simp [square,value_minus,value_plus,value_times,show value (2,0) = 2 by simp [value]]
  ring

theorem triangle (s) : chord 3 s = s ^ 2 := by
  unfold chord corner
  norm_num only [Nat.cast_ofNat]
  rw [show π - 2*π/3 = π/3 by ring,Real.cos_pi_div_three]; ring

theorem square_chord (s) : chord 4 s = 2 * s ^ 2 := by
  unfold chord corner
  norm_num only [Nat.cast_ofNat]
  rw [show π - 2*π/4 = π/2 by ring,Real.cos_pi_div_two]; ring

theorem pentagon (s) : chord 5 s = φ ^ 2 * s ^ 2 := by
  unfold chord corner
  norm_num only [Nat.cast_ofNat]
  rw [Real.cos_pi_sub,show 2*π/5 = 2*(π/5) by ring,Real.cos_two_mul,Real.cos_pi_div_five]
  have e : (1 + Real.sqrt 5) / 4 = φ / 2 := by unfold Real.goldenRatio; ring
  rw [e]; ring

end Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Golden
