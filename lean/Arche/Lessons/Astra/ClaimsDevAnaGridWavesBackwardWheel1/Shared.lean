import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevAnaGridWavesBackwardWheel1
open Real

def S : ℤ := 10^32
lemma sp : (0 : ℝ) < S := by norm_num [S]

structure Ball where
  m : ℤ
  r : ℤ

namespace Ball
def Holds (a : Ball) (x : ℝ) := |x*S - a.m| ≤ (a.r : ℝ)
def add (a b : Ball) : Ball := ⟨a.m+b.m,a.r+b.r⟩
def neg (a : Ball) : Ball := ⟨-a.m,a.r⟩
def mag (a : Ball) : Ball := ⟨|a.m|,a.r⟩
def int (k : ℤ) : Ball := ⟨k*S,0⟩
def piB : Ball := ⟨314159265358979323846500000000000,500000000000⟩
def shrink (a : Ball) (k : ℤ) : Ball := ⟨a.m/k,a.r/k+2⟩
def mul (a b : Ball) : Ball :=
  shrink ⟨a.m*b.m, |a.m| *b.r + a.r*(|b.m|+b.r)⟩ S

variable {a b : Ball} {x y : ℝ}

lemma Holds.add (ha : a.Holds x) (hb : b.Holds y) : (a.add b).Holds (x+y) := by
  simp only [Holds,Ball.add,Int.cast_add]
  rw [show (x+y)*(S:ℝ)-(a.m+b.m) = (x*S-a.m)+(y*S-b.m) by ring]
  exact (abs_add_le ..).trans (add_le_add ha hb)

lemma Holds.neg (ha : a.Holds x) : a.neg.Holds (-x) := by
  simp only [Holds,Ball.neg,Int.cast_neg,neg_mul,neg_sub_neg,abs_sub_comm]
  exact ha

lemma Holds.mag (ha : a.Holds x) : a.mag.Holds |x| := by
  simp only [Holds,Ball.mag,Int.cast_abs]
  rw [← abs_of_pos sp, ← abs_mul]
  exact (abs_abs_sub_abs_le ..).trans ha

lemma int_ok (k : ℤ) : (int k).Holds k := by simp [Holds,int]

lemma pi_ok : piB.Holds π := by
  norm_num [Holds,piB,S,abs_le]
  constructor <;> linarith [pi_gt_d20,pi_lt_d20]

lemma floor_bounds (m k : ℤ) (hk : 0 < k) :
    (((m/k : ℤ) : ℝ)*k ≤ m) ∧ (m : ℝ) < ((m/k : ℤ) + 1 : ℝ)*k := by
  have e := Int.emod_add_mul_ediv m k
  have h1 := Int.emod_nonneg m hk.ne'
  have h2 := Int.emod_lt_of_pos m hk
  constructor
  · exact_mod_cast (show m/k*k ≤ m by nlinarith)
  · exact_mod_cast (show m < (m/k+1)*k by nlinarith)

lemma shrink_ok (a : Ball) (k : ℤ) (hk : 0 < k)
    (h : |x * S * k - a.m| ≤ (a.r : ℝ)) : (a.shrink k).Holds x := by
  obtain ⟨h1,h2⟩ := floor_bounds a.m k hk
  have h3 := (floor_bounds a.r k hk).2
  have p : (0:ℝ) < k := by exact_mod_cast hk
  rw [abs_le] at h
  simp only [Holds,shrink,Int.cast_add,Int.cast_ofNat,abs_le]
  constructor <;> apply le_of_mul_le_mul_right _ p <;> linarith

lemma Holds.div (ha : a.Holds x) {k : ℤ} (hk : 0 < k) : (a.shrink k).Holds (x/k) := by
  apply shrink_ok _ _ hk
  rw [div_mul_eq_mul_div,div_mul_cancel₀ _ (by exact_mod_cast hk.ne')]
  exact ha

lemma Holds.mul (ha : a.Holds x) (hb : b.Holds y) : (a.mul b).Holds (x*y) := by
  apply shrink_ok _ _ (by norm_num [S])
  simp only [Int.cast_mul,Int.cast_add,Int.cast_abs]
  have ar := (abs_nonneg _).trans ha
  have e : |y*S| ≤ |(b.m:ℝ)| + b.r := by
    simpa using (abs_add_le (b.m:ℝ) (y*S-b.m)).trans (add_le_add le_rfl hb)
  rw [show x*y*(S:ℝ)*S-a.m*b.m = a.m*(y*S-b.m)+(x*S-a.m)*(y*S) by ring]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hb (abs_nonneg _))
    (mul_le_mul ha e (abs_nonneg _) ar)

end Ball
end Arche.Lessons.Astra.ClaimsDevAnaGridWavesBackwardWheel1
