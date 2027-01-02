import Arche.Lessons.Astra.AnaTilesCarleson1.Grid

namespace Arche.Lessons.Astra.AnaTilesCarleson1.Decay
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.AnaTilesCarleson1.Shared
open scoped SchwartzMap FourierTransform ComplexConjugate
set_option maxHeartbeats 600000
open Arche.Lessons.Astra.AnaTilesCarleson1
open Arche.Lessons.Astra.AnaTilesCarleson1.Grid


variable {s u v t : Tile} {T U : Finset Tile} {x y : ℝ} {I J : D}
variable {E : Set ℝ} {ξ : ℝ → ℝ} {a : Tile → ℂ} {m σ : ℝ} {φ : Wave}

def base (x : ℝ) := 1 / (1 + |x|)^2
def B := ∫ x, base x
def bell (I : D) (x : ℝ) := 1 / (slow I x)^2

theorem slow_ge (I : D) (x : ℝ) : 1 ≤ slow I x :=
  le_add_of_nonneg_right (div_nonneg (abs_nonneg _) (pos I).le)

theorem slow_pos (I : D) (x : ℝ) : 0 < slow I x := lt_of_lt_of_le one_pos (slow_ge I x)
theorem bell_pos (I : D) (x : ℝ) : 0 < bell I x := by have := slow_pos I x;unfold bell;positivity
theorem bell_le (I : D) (x : ℝ) : bell I x ≤ 1 := by
  unfold bell;exact div_le_self zero_le_one (one_le_pow₀ (slow_ge _ _))
theorem base_pos (x : ℝ) : 0 < base x := by unfold base;positivity
theorem Bnn : 0 ≤ B := integral_nonneg (fun x => (base_pos x).le)

theorem base_int : Integrable base := by
  have c : Continuous (fun x : ℝ => (1 + |x|)^2) := by fun_prop
  have b := c.inv₀ (by intro x;dsimp;positivity)
  have f : Continuous base := by unfold base;simp only [one_div];exact b
  apply integrable_inv_one_add_sq.mono' f.aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_of_nonneg (base_pos _).le,base,one_div]
  exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
    (by nlinarith [abs_nonneg x,sq_abs x])

theorem scaled (x : ℝ) (I : D) : bell I x = base ((x-I.mid)/I.len) := by
  rw [bell,slow,base,abs_div,abs_of_pos (pos _)]

theorem bell_int (I : D) : Integrable (bell I) := by
  simp_rw [show bell I = _ from funext fun x => scaled x I]
  exact (base_int.comp_div (pos I).ne').comp_sub_right _

theorem integral_bell (I : D) : (∫ x, bell I x) = I.len*B := by
  simp_rw [scaled]
  rw [integral_sub_right_eq_self (fun x => base (x/I.len)),Measure.integral_comp_div,
    abs_of_pos (pos I),smul_eq_mul];rfl

theorem weight_pos (I : D) (x : ℝ) : 0 < weight I x :=
  div_pos (div_pos one_pos (pos _)) (pow_pos (slow_pos I x) _)

theorem weight_int (I : D) : Integrable (weight I) := by
  have p := pos I
  apply ((bell_int I).const_mul (1/I.len)).mono'
  · have c : Continuous (weight I) := by
      have s : Continuous (slow I) := by unfold slow;fun_prop
      have b : Continuous (fun x => (slow I x)^10) := s.pow 10
      have bb := b.inv₀ (fun x => pow_ne_zero 10 (slow_pos I x).ne')
      unfold weight;simp only [div_eq_mul_inv];exact continuous_const.mul bb
    exact c.aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_of_nonneg (weight_pos I x).le,weight,bell,← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_left (by positivity) (pow_pos (slow_pos I x) _)
    (pow_le_pow_right₀ (slow_ge I x) (by decide))

theorem integral_dilate {l : ℝ} (h : 0 < l) (x : ℝ) :
    (∫ y, base ((y-x)/l)) = l*B := by
  rw [integral_sub_right_eq_self (fun y => base (y/l)),Measure.integral_comp_div,
    abs_of_pos h,smul_eq_mul];rfl
end
end Arche.Lessons.Astra.AnaTilesCarleson1.Decay

