import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevLinNumericRepetitionTwoPeople1.Pair
noncomputable section

theorem table (x y : ℕ → ℝ) (init : y 0 = 0)
    (hx : ∀ n, x (n+1) = (9 - y n)/4) (hy : ∀ n, y (n+1) = (5 - x (n+1))/3) :
    (∀ n, y n = 1 - (1/12)^n) ∧ (∀ n, x (n+1) = 2 + 1/4 * (1/12)^n) := by
  have e (n : ℕ) : y n = 1 - (1/12)^n := by
    induction n with
    | zero => simp [init]
    | succ n ih => rw [hy,hx,ih,pow_succ]; ring
  exact ⟨e,fun n => by rw [hx,e]; ring⟩

theorem exchange (d : ℝ) :
    let y := (1.98 - d) / 0.99
    let x := (2-y) / 0.99
    y - 2 = -d/0.99 ∧ x - 0 = d/0.9801 := by
  dsimp
  constructor <;> norm_num <;> ring

def jacobi : ℕ → ℝ × ℝ
  | 0 => (0,0)
  | n+1 => (1.98 - 0.99*(jacobi n).2, 2 - 0.99*(jacobi n).1)
def seidel : ℕ → ℝ × ℝ
  | 0 => (0,0)
  | n+1 =>
    let x := 1.98 - 0.99*(seidel n).2
    (x,2 - 0.99*x)
def err (p : ℝ × ℝ) := max |p.1| |p.2 - 2|

lemma jacobiErr (n : ℕ) : err (jacobi n) = 2 * (0.99:ℝ)^n := by
  induction n with
  | zero => norm_num [err,jacobi]
  | succ n ih =>
    rw [jacobi]
    unfold err at *
    dsimp only
    rw [show 1.98 - 0.99*(jacobi n).2 = -0.99*((jacobi n).2-2) by ring,
      show 2-0.99*(jacobi n).1-2 = -0.99*(jacobi n).1 by ring,
      abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<0.99),max_comm,
      ← mul_max_of_nonneg _ _ (by norm_num : (0:ℝ)≤0.99),ih,pow_succ]
    ring

lemma seidelErr (n : ℕ) : err (seidel (n+1)) = 2 * (0.99:ℝ)^(2*n+1) := by
  have e (k : ℕ) : 2 - (seidel k).2 = 2 * (0.99:ℝ)^(2*k) := by
    induction k with
    | zero => norm_num [seidel]
    | succ k ih =>
      rw [seidel, Nat.mul_succ,pow_add]
      dsimp only
      linear_combination 0.99^2 * ih
  have x : 1.98 - 0.99 * (seidel n).2 = 2 * (0.99:ℝ)^(2*n+1) := by
    rw [pow_succ]
    linear_combination 0.99 * e n
  unfold err
  rw [seidel]
  dsimp only
  rw [x]
  generalize he : 2 * (0.99:ℝ)^(2*n+1) = t
  have h : 0 < t := by rw [←he]; positivity
  rw [abs_of_pos h,abs_of_neg (by linarith : 2-0.99*t-2 < 0),max_eq_left (by linarith)]

set_option exponentiation.threshold 1000 in
lemma boundary :
    2 * (0.99:ℝ)^757 < 0.001 ∧ 0.001 < 2 * (0.99:ℝ)^756 := by
  norm_num

set_option maxRecDepth 8192 in
theorem slow :
    (∀ x y : ℝ, x + 0.99*y = 1.98 ∧ 0.99*x + y = 2 ↔ x = 0 ∧ y = 2) ∧
    ((∀ n < 757, 0.001 < err (jacobi n)) ∧ err (jacobi 757) < 0.001) ∧
    ((∀ n < 379, 0.001 < err (seidel n)) ∧ err (seidel 379) < 0.001) := by
  have early (n : ℕ) (hn : n ≤ 756) : 0.001 < 2*(0.99:ℝ)^n :=
    boundary.2.trans_le (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn) (by norm_num))
  refine ⟨?_,⟨?_,?_⟩,?_,?_⟩
  · intro x y
    constructor
    · rintro ⟨h,k⟩
      constructor <;> linarith
    · rintro ⟨rfl,rfl⟩
      norm_num
  · intro n hn
    rw [jacobiErr]
    exact early n (by omega)
  · rw [jacobiErr]
    exact boundary.1
  · rintro (_|n) h
    · norm_num [seidel,err]
    · rw [seidelErr]
      exact early _ (by omega)
  · rw [seidelErr 378]
    exact boundary.1

end
end Arche.Lessons.Astra.ClaimsDevLinNumericRepetitionTwoPeople1.Pair
