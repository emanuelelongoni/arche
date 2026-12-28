import Arche.Developments.CoinsAndDebts.Claim8
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Dyadic cells for the whole family of roofs. The distance function s
is the one from Coins and Debts, with its proof of the nearest-integer property. -/

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps2.Shared

open Filter Topology Finset
open Arche.Developments.CoinsAndDebts.Claim8

def term (r : ℝ) (k : ℕ) (x : ℝ) := r ^ k * s (2 ^ k * x)
def roof (r x : ℝ) : ℝ := ∑' k, term r k x

variable {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1)

lemma term_bound (h : 0 ≤ r) (k : ℕ) (x : ℝ) : ‖term r k x‖ ≤ r ^ k := by
  rw [term, Real.norm_of_nonneg (mul_nonneg (pow_nonneg h _) (s_nonneg _))]
  exact mul_le_of_le_one_right (pow_nonneg h _) ((s_le _).trans (by norm_num))

lemma term_lip (h : 0 ≤ r) (k : ℕ) (x y : ℝ) :
    |term r k x - term r k y| ≤ (2*r)^k * |x-y| := by
  have lip (u v : ℝ) : |s u - s v| ≤ |u-v| := by
    exact abs_sub_le_iff.mpr ⟨s_sub_le _ _, by rw [abs_sub_comm u v]; exact s_sub_le _ _⟩
  rw [term, term, ← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg h _)]
  refine (mul_le_mul_of_nonneg_left (lip _ _) (pow_nonneg h _)).trans_eq ?_
  rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < (2:ℝ)^k), mul_pow]
  ring

section
include h0 h1

lemma summable (x : ℝ) : Summable (fun k => term r k x) :=
  (summable_geometric_of_lt_one h0 h1).of_norm_bounded fun k => term_bound h0 k x

lemma continuous : Continuous (roof r) := by
  apply continuous_tsum (u := fun k : ℕ => r ^ k)
  · intro k
    exact continuous_const.mul (s_continuous.comp (continuous_const.mul continuous_id))
  · exact summable_geometric_of_lt_one h0 h1
  · exact term_bound h0

lemma step (x : ℝ) : roof r x = s x + r * roof r (2*x) := by
  rw [roof, (summable h0 h1 x).tsum_eq_zero_add, roof, ← tsum_mul_left]
  congr 1
  · simp [term]
  · apply tsum_congr
    intro k
    simp only [term, pow_succ, mul_assoc]
    ring

end

lemma integer (r : ℝ) (j : ℕ) : roof r j = 0 := by
  have h (k : ℕ) : term r k j = 0 := by
    have eq : (2:ℝ)^k * j = ((2^k * (j:ℤ) : ℤ) : ℝ) := by push_cast; rfl
    rw [term, eq, s_int, mul_zero]
  simp [roof, h]

@[simp] lemma zero (r : ℝ) : roof r 0 = 0 := by simpa using integer r 0
@[simp] lemma one (r : ℝ) : roof r 1 = 0 := by simpa using integer r 1

lemma ridge : roof (1/2) = T := by
  funext x
  apply tsum_congr
  intro k
  rw [term, zigzag, one_div, inv_pow, div_eq_mul_inv, mul_comm]

def node (n j : ℕ) : ℝ := (j:ℝ) / 2^n

lemma even_node (n j : ℕ) : node (n+1) (2*j) = node n j := by
  simp only [node, Nat.cast_mul, Nat.cast_ofNat, pow_succ]
  field_simp

lemma double_node (n j : ℕ) : 2 * node (n+1) j = node n j := by
  simp only [node, pow_succ]
  field_simp

lemma mid_node (n j : ℕ) :
    node (n+1) (2*j+1) = (node n j + node n (j+1)) / 2 := by
  simp only [node, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, pow_succ]
  field_simp
  ring

lemma width (n j : ℕ) : node n (j+1) - node n j = 1 / 2^n := by
  simp [node, ← sub_div]

lemma node_lt (n j : ℕ) : node n j < node n (j+1) := by
  rw [← sub_pos, width]
  positivity

lemma small_zigzag (n j : ℕ) :
    s (node (n+2) (2*j+1)) = (s (node (n+1) j) + s (node (n+1) (j+1))) / 2 := by
  let q := ⌊(j:ℝ) / 2^n⌋
  have e : (j:ℝ) < ((q:ℝ)+1) * 2^n :=
    (div_lt_iff₀ (by positivity)).mp (Int.lt_floor_add_one _)
  have f : (j:ℤ)+1 ≤ (q+1)*2^n := Int.add_one_le_iff.mpr (by exact_mod_cast e)
  have left : (q:ℝ) ≤ 2 * node (n+1) j := by
    rw [double_node]
    exact Int.floor_le _
  have right : 2 * node (n+1) (j+1) ≤ (q:ℝ)+1 := by
    rw [double_node, node, div_le_iff₀ (by positivity)]
    exact_mod_cast f
  have lt := node_lt (n+1) j
  have mid := mid_node (n+1) j
  have l := s_line (j := q) left (by linarith) (z := node (n+2) (2*j+1))
    (by linarith) (by linarith)
  have u := s_line (j := q) left (by linarith) (by linarith) right
  rw [mid] at l ⊢
  linarith

section
include h0 h1

lemma middle (n j : ℕ) :
    roof r (node (n+1) (2*j+1)) =
      (roof r (node n j) + roof r (node n (j+1))) / 2 + r^n / 2 := by
  induction n with
  | zero =>
    have e : node 1 (2*j+1) - ((j:ℤ):ℝ) = 1/2 := by
      simp only [node, pow_one, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
        Nat.cast_one, Int.cast_natCast]
      ring
    rw [step h0 h1, double_node, s_eq (i := (j:ℤ)) (by rw [e]; norm_num), e]
    simp only [node, pow_zero, div_one, integer]
    norm_num
  | succ n ih =>
    rw [step h0 h1, step h0 h1 (node (n+1) j), step h0 h1 (node (n+1) (j+1)),
      double_node, double_node, double_node, small_zigzag, ih, pow_succ]
    ring

end

/-- Slope over the j-th cell, indexed from zero. -/
def slope (r : ℝ) (n j : ℕ) :=
  (2:ℝ)^n * (roof r (node n (j+1)) - roof r (node n j))

@[simp] lemma start (r : ℝ) : slope r 0 0 = 0 := by simp [slope, node]

section
include h0 h1

lemma left (n j : ℕ) : slope r (n+1) (2*j) = slope r n j + (2*r)^n := by
  rw [slope, slope, even_node, middle h0 h1, pow_succ, mul_pow]
  ring

lemma right (n j : ℕ) : slope r (n+1) (2*j+1) = slope r n j - (2*r)^n := by
  rw [slope, slope, show 2*j+1+1 = 2*(j+1) by omega, even_node, middle h0 h1, pow_succ, mul_pow]
  ring

end

end Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps2.Shared
