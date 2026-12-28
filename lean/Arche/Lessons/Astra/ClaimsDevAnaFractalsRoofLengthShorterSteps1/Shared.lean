import Arche.Lessons.Derivatives.Nowhere

/-! Distance to the nearest integer, the convergent roof series and the
finite probability space of independent fair signs. We use 0 for +1 and
1 for −1. The weight of every string of m signs is 1/2^m. -/
namespace Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps1.Shared
noncomputable section
open Finset Filter Topology

open Arche.Lessons.Derivatives.Nowhere (s lip tent T)

def f (r x : ℝ) := ∑' k : ℕ, r^k * s (2^k*x)

lemma ridge (x : ℝ) : f (1/2) x = T x := by
  apply tsum_congr
  intro k
  unfold Arche.Lessons.Derivatives.Nowhere.term
  rw [one_div, inv_pow, div_eq_mul_inv, mul_comm]

lemma up {x : ℝ} (l : 0 ≤ x) (h : x ≤ 1/2) : s x = x := by
  rw [tent x 0 (by simpa) (by push_cast; linarith)]
  push_cast
  rw [min_eq_left (by linarith),sub_zero]

lemma down {x : ℝ} (l : 1/2 ≤ x) (h : x ≤ 1) : s x = 1-x := by
  rw [tent x 0 (by push_cast; linarith) (by simpa)]
  push_cast
  rw [min_eq_right (by linarith),zero_add]

lemma s_add (x : ℝ) (i : ℤ) : s (x+i) = s x := by
  unfold s
  rw [round_add_intCast,Int.cast_add,add_sub_add_right_eq_sub]

variable {r : ℝ} (hr : 0 < r) (h1 : r < 1)

lemma periodic (r x : ℝ) (j : ℤ) : f r (x+j) = f r x := by
  apply tsum_congr
  intro n
  rw [mul_add, show (2:ℝ)^n * j = ((2^n*j : ℤ) : ℝ) by push_cast; rfl, s_add]

@[simp] lemma zero (r : ℝ) : f r 0 = 0 := by simp [f,s]
@[simp] lemma one (r : ℝ) : f r 1 = 0 := by simpa using periodic r 0 1

include hr in
lemma bounds (n : ℕ) (x : ℝ) : 0 ≤ r^n * s (2^n*x) ∧ r^n * s (2^n*x) ≤ r^n * (1/2) :=
  ⟨mul_nonneg (by positivity) (abs_nonneg _),
    mul_le_mul_of_nonneg_left (abs_sub_round _) (by positivity)⟩

include hr h1

lemma converges (x : ℝ) : Summable (fun n : ℕ => r^n * s (2^n*x)) :=
  Summable.of_nonneg_of_le (fun n => (bounds hr n x).1) (fun n => (bounds hr n x).2)
    ((summable_geometric_of_lt_one hr.le h1).mul_right _)

lemma ht (x : ℝ) : f r x ∈ Set.Icc (0:ℝ) (1/(2*(1-r))) := by
  refine ⟨tsum_nonneg (fun n => (bounds hr n x).1),?_⟩
  apply ((converges hr h1 x).tsum_le_tsum (fun n => (bounds hr n x).2)
    ((summable_geometric_of_lt_one hr.le h1).mul_right _)).trans
  rw [tsum_mul_right, tsum_geometric_of_lt_one hr.le h1,one_div,one_div,
    mul_inv_rev]

lemma cont : Continuous (f r) := by
  have hs : Continuous s := by
    refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun x y => ?_)
    simpa [Real.dist_eq] using lip x y
  refine continuous_tsum (f := fun n x => r^n * s (2^n*x))
    (fun n => continuous_const.mul (hs.comp (continuous_const.mul continuous_id)))
    ((summable_geometric_of_lt_one hr.le h1).mul_right (1/2)) ?_
  intro n x
  rw [Real.norm_eq_abs,abs_of_nonneg (bounds hr n x).1]
  exact (bounds hr n x).2

lemma twice (x : ℝ) : f r x = s x + r * f r (2*x) := by
  rw [f,(converges hr h1 x).tsum_eq_zero_add]
  simp only [pow_zero,one_mul,f,← tsum_mul_left]
  congr 1
  apply tsum_congr
  intro n
  rw [pow_succ',pow_succ,mul_assoc,mul_assoc]

lemma half : f r (1/2) = 1/2 := by
  rw [twice hr h1,up (by norm_num) le_rfl]
  norm_num

def cell (n j : ℕ) (t : ℝ) : ℝ := ((j:ℝ)+t)/2^n
def slope (r : ℝ) (n j : ℕ) := (2:ℝ)^n * (f r (cell n j 1)-f r (cell n j 0))
def C (r : ℝ) (n : ℕ) := ∑ j ∈ range (2^n), |f r (cell n j 1)-f r (cell n j 0)|

omit hr h1

lemma child (n j k : ℕ) (t : ℝ) :
    cell (n+1) (2*j+k) t = cell n j ((k+t)/2) := by
  unfold cell
  push_cast
  rw [pow_succ]
  ring

abbrev Coin := Fin 2
abbrev Toss (m : ℕ) := Fin m → Coin
def sign (x : Coin) : ℝ := if x = 0 then 1 else -1
@[simp] lemma plus : sign 0 = 1 := by simp [sign]
@[simp] lemma minus : sign 1 = -1 := by simp [sign]
@[simp] lemma abs_sign (x : Coin) : |sign x| = 1 := by unfold sign; split <;> simp

def total {m : ℕ} (c : ℕ → ℝ) (v : Toss m) := ∑ i : Fin m, sign (v i)*c i.val
def avg {m : ℕ} (X : Toss m → ℝ) : ℝ := (∑ v, X v) / 2^m
def weights (r : ℝ) (i : ℕ) := (2*r)^i
def last (m : ℕ) : Coin × Toss m ≃ Toss (m+1) := Fin.snocEquiv (fun _ => Coin)

variable {m : ℕ}

lemma total_last (c : ℕ → ℝ) (b : Coin) (v : Toss m) :
    total c (last m (b,v)) = total c v + sign b*c m := by
  rw [total,Fin.sum_univ_castSucc]
  simp [last,total]

lemma size (m : ℕ) : Fintype.card (Toss m) = 2^m := by
  simp [Toss,Coin]

lemma avg_last (X : Toss (m+1) → ℝ) :
    avg X = avg (fun v : Toss m => (X (last m (0,v)) + X (last m (1,v)))/2) := by
  rw [avg, ← Equiv.sum_comp (last m), Fintype.sum_prod_type, Fin.sum_univ_two,
    avg, ← Finset.sum_div, Finset.sum_add_distrib, pow_succ]
  ring

lemma avg_const (m : ℕ) (c : ℝ) : avg (fun _ : Toss m => c) = c := by
  simp [avg, mul_div_cancel_left₀]

end
end Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps1.Shared

