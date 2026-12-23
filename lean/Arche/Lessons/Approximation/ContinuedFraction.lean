import Mathlib
namespace Arche.Lessons.Approximation.ContinuedFraction

noncomputable section
def t (x : ℝ) : ℕ → ℝ
  | 0 => x
  | n+1 => 1 / (t x n - ⌊t x n⌋)

def a (x : ℝ) (n : ℕ) := ⌊t x n⌋

-- Index zero stores the term at -1.
def p (x : ℝ) : ℕ → ℤ
  | 0 => 1
  | 1 => a x 0
  | n+2 => a x (n+1)*p x (n+1)+p x n

def q (x : ℝ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n+2 => a x (n+1)*q x (n+1)+q x n

variable {x : ℝ} (h : Irrational x)
include h

lemma irr (n : ℕ) : Irrational (t x n) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [t, one_div]; exact (ih.sub_intCast _).inv

lemma gap (n : ℕ) : (a x n : ℝ) < t x n :=
  lt_of_le_of_ne (Int.floor_le _) ((irr h n).ne_int _).symm

lemma large (n : ℕ) : 1 < t x (n+1) := by
  change 1 < 1 / (t x n - a x n)
  rw [lt_div_iff₀ (sub_pos.mpr (gap h n))]
  unfold a
  linarith [Int.lt_floor_add_one (t x n)]

lemma pos (n : ℕ) : 0 ≤ q x n ∧ 0 < q x (n+1) := by
  induction n with
  | zero => simp [q]
  | succ n ih =>
    have ha : 1 ≤ a x (n+1) := Int.le_floor.mpr (by push_cast; exact (large h n).le)
    rw [q]
    exact ⟨ih.2.le, add_pos_of_pos_of_nonneg (mul_pos (by omega) ih.2) ih.1⟩

lemma den (n : ℕ) : (q x (n+2) : ℝ) < t x (n+1)*q x (n+1)+q x n := by
  rw [q]
  push_cast
  exact add_lt_add_left (mul_lt_mul_of_pos_right (gap h _) (by exact_mod_cast (pos h n).2)) _

omit h in
lemma det (x : ℝ) (n : ℕ) :
    p x (n+1)*q x n-p x n*q x (n+1) = -(-1)^n := by
  induction n with
  | zero => simp [p,q]
  | succ n ih =>
    rw [p, q, pow_succ]
    linear_combination -ih

lemma value (n : ℕ) : x = (t x (n+1)*p x (n+1)+p x n) /
    (t x (n+1)*q x (n+1)+q x n) := by
  have H (k : ℕ) : x*(t x (k+1)*q x (k+1)+q x k) =
      t x (k+1)*p x (k+1)+p x k := by
    induction k with
    | zero =>
      have g : (⌊x⌋ : ℝ) < x := gap h 0
      simp only [p,q,a,t,Int.cast_one,Int.cast_zero,mul_one,add_zero]
      field_simp
      ring
    | succ k ih =>
      have L := large h (k+1)
      have E : t x (k+1)*t x (k+2) = a x (k+1)*t x (k+2)+1 := by
        have G := gap h (k+1)
        change _ * (1 / (t x (k+1) - a x (k+1))) = _ * (1 / (t x (k+1) - a x (k+1))) + 1
        field_simp
        ring
      rw [p, q]
      push_cast
      linear_combination t x (k+2)*ih + (p x (k+1)-x*q x (k+1))*E
  have Q : (0:ℝ) < q x (n+2) := by exact_mod_cast (pos h (n+1)).2
  exact (eq_div_iff (Q.trans (den h n)).ne').mpr (H n)

/-- nt.approx.convergents.proof. The determinant sign is written as minus (-1)^n. -/
theorem convergents (n : ℕ) :
    p x (n+1)*q x n-p x n*q x (n+1) = -(-1)^n ∧
    IsCoprime (p x (n+1)) (q x (n+1)) ∧
    x = (t x (n+1)*p x (n+1)+p x n)/(t x (n+1)*q x (n+1)+q x n) ∧
    |x - p x (n+1)/(q x (n+1):ℝ)| < 1 / ((q x (n+1):ℝ)*q x (n+2)) ∧
    (Even n → p x (n+1)/(q x (n+1):ℝ) < x) ∧
    (Odd n → x < p x (n+1)/(q x (n+1):ℝ)) := by
  refine ⟨det x n, ?_, value h n, ?_⟩
  · refine ⟨-(-1)^n*q x n, (-1)^n*p x n, ?_⟩
    have S : ((-1:ℤ)^n)^2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    linear_combination -(-1)^n * det x n + S
  have Q : (0:ℝ) < q x (n+1) := by exact_mod_cast (pos h n).2
  have R : (0:ℝ) < q x (n+2) := by exact_mod_cast (pos h (n+1)).2
  have D := R.trans (den h n)
  have E : x - p x (n+1)/(q x (n+1):ℝ) =
      (-1)^n / (q x (n+1)*(t x (n+1)*q x (n+1)+q x n)) := by
    have A := congrArg (Int.cast : ℤ → ℝ) (det x n)
    push_cast at A
    conv => lhs; lhs; rw [value h n]
    field_simp
    linarith
  refine ⟨?_, fun e => sub_pos.mp ?_, fun o => sub_neg.mp ?_⟩
  · rw [E, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (mul_pos Q D)]
    exact one_div_lt_one_div_of_lt (mul_pos Q R) (mul_lt_mul_of_pos_left (den h n) Q)
  · rw [E, e.neg_one_pow]; exact div_pos one_pos (mul_pos Q D)
  · rw [E, o.neg_one_pow]; exact div_neg_of_neg_of_pos (by norm_num) (mul_pos Q D)


omit h
local notation "r" => Real.sqrt 2

lemma digits : a r 0 = 1 ∧ ∀ n, t r (n+1) = r+1 ∧ a r (n+1) = 2 := by
  have S := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have L : 1 < r := by nlinarith [Real.sqrt_nonneg 2]
  have U : r < 2 := by nlinarith
  have A : ⌊r⌋ = 1 := Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
  have B : ⌊r+1⌋ = 2 := Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
  have E : 1/(r-1) = r+1 := by apply (div_eq_iff (by linarith : r-1 ≠ 0)).mpr; nlinarith
  refine ⟨A, fun n => ?_⟩
  have T : t r (n+1) = r+1 := by
    induction n with
    | zero => simpa only [t,A,Int.cast_one] using E
    | succ n ih =>
      rw [t, ih, B]
      push_cast
      rwa [show r+1-2 = r-1 by ring]
  exact ⟨T, by rw [a,T,B]⟩

lemma pattern (n : ℕ) : p r (n+1)^2 - 2*q r (n+1)^2 = -(-1)^n := by
  have H (k : ℕ) : p r k = q r (k+1)-q r k ∧ p r (k+1) = q r (k+1)+q r k := by
    induction k with
    | zero => simp [p,q,digits.1]
    | succ k ih =>
      rw [p, q, (digits.2 k).2, ih.1, ih.2]
      constructor <;> ring
  have d := det r n
  rw [(H n).1, (H n).2] at d
  rw [(H n).2]
  linear_combination d

lemma first (u v : ℤ) (hu : 0 < u) (hv : 0 < v) (b : v ≤ 70)
    (e : u^2-2*v^2 = 1) : (u,v) = (3,2) ∨ (u,v) = (17,12) ∨ (u,v) = (99,70) := by
  let f (i : ℕ) := ([1,1,3,4,5,7,8,9,11,12,14,15,17,18,19,21,22,24,25,26,28,29,31,32,33,35,36,38,39,41,42,43,45,46,48,49,50,52,53,55,56,57,59,60,62,63,65,66,67,69,70,72,73,74,76,77,79,80,82,83,84,86,87,89,90,91,93,94,96,97,99] : List ℕ)[i]?.getD 0
  have table : ∀ i : Fin 71, 0 < i.val →
      ¬ (f i.val ^ 2 < 1+2*i.val^2 ∧ 1+2*i.val^2 < (f i.val+1)^2) →
      i.val = 2 ∨ i.val = 12 ∨ i.val = 70 := by unfold f; decide +kernel
  have E : 1+2*v.toNat^2 = u.toNat^2 := by
    have : 1+2*v^2 = u^2 := by linarith
    zify
    simpa [Int.toNat_of_nonneg hu.le, Int.toNat_of_nonneg hv.le] using this
  have V := table ⟨v.toNat,by omega⟩ (by simp; omega) (by
    simp only [E]
    intro ⟨hl,hr⟩
    have H := lt_of_not_ge (fun h => hl.not_ge (Nat.pow_le_pow_left h 2))
    have K := lt_of_not_ge (fun h => hr.not_ge (Nat.pow_le_pow_left h 2))
    omega)
  change v.toNat = 2 ∨ v.toNat = 12 ∨ v.toNat = 70 at V
  have : v = 2 ∨ v = 12 ∨ v = 70 := by omega
  rcases this with rfl|rfl|rfl <;> simp <;> nlinarith

/-- nt.approx.eg-root-two. Partial quotients, table, error and Pell pattern. -/
theorem rootTwo :
    a r 0 = 1 ∧ (∀ n, t r (n+1) = r+1 ∧ a r (n+1) = 2) ∧
    (List.range 6).map (fun n => (p r (n+1),q r (n+1))) =
      [(1,1),(3,2),(7,5),(17,12),(41,29),(99,70)] ∧
    q r 7 = 169 ∧ (1.4142857:ℝ) < 99/70 ∧ (99:ℝ)/70 < 1.4142858 ∧ |r-99/70| < 1/(70*169) ∧ (1:ℝ)/(70*169) < 0.0001 ∧
    (∀ n, p r (n+1)^2-2*q r (n+1)^2 = -(-1)^n) ∧
    ∀ u v : ℤ, 0 < u → 0 < v → v ≤ 70 → u^2-2*v^2 = 1 →
      (u,v) = (3,2) ∨ (u,v) = (17,12) ∨ (u,v) = (99,70) := by
  have A (n : ℕ) := (digits.2 n).2
  refine ⟨digits.1,digits.2,?_,?_,by norm_num,by norm_num,?_,by norm_num,pattern,first⟩
  · rw [show List.range 6 = [0,1,2,3,4,5] by decide]
    norm_num [p,q,A,digits.1]
  · norm_num [q,A]
  · have E := (convergents irrational_sqrt_two 5).2.2.2.1
    norm_num [p,q,A,digits.1] at E ⊢
    exact E

end
end Arche.Lessons.Approximation.ContinuedFraction
