import Mathlib

namespace Arche.Lessons.Complexity.Strassen

/-- logic.complexity.strassen.proof (a). Expand the seven products in order. -/
theorem seven {A : Type} [Ring A] (a b c d e f g h : A) :
    let m₁ := (a+d)*(e+h)
    let m₂ := (c+d)*e
    let m₃ := a*(f-h)
    let m₄ := d*(g-e)
    let m₅ := (a+b)*h
    let m₆ := (c-a)*(e+f)
    let m₇ := (b-d)*(g+h)
    m₁+m₄-m₅+m₇ = a*e+b*g ∧ m₃+m₅ = a*f+b*h ∧
    m₂+m₄ = c*e+d*g ∧ m₁-m₂+m₃+m₆ = c*f+d*h := by
  dsimp
  refine ⟨?_,?_,?_,?_⟩ <;> noncomm_ring

def cost : ℕ → ℕ
| 0 => 1
| k+1 => 7 * cost k + 18 * 4^k

lemma recurrence (k : ℕ) : cost k + 6*4^k = 7*7^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [cost, pow_succ, pow_succ]
    linarith

lemma padding (n : ℕ) (hn : 0 < n) :
    n ≤ 2 ^ Nat.clog 2 n ∧ 2 ^ Nat.clog 2 n ≤ 2*n := by
  refine ⟨(Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp le_rfl, ?_⟩
  cases h : Nat.clog 2 n with
  | zero => simp; omega
  | succ k =>
    have lt : 2^k < n := Nat.pow_lt_of_lt_clog (by omega : k < Nat.clog 2 n)
    rw [pow_succ]
    omega

open Real
/-- logic.complexity.strassen.proof (b). Padded recurrence with constant 49. -/
theorem operations (n : ℕ) (hn : 0 < n) :
    n ≤ 2 ^ Nat.clog 2 n ∧
    (cost (Nat.clog 2 n) : ℝ) ≤ 49 * (n : ℝ) ^ logb 2 7 := by
  obtain ⟨lo,hi⟩ := padding n hn
  refine ⟨lo,?_⟩
  let k := Nat.clog 2 n
  have b : (cost k : ℝ) ≤ 7*7^k := by
    exact_mod_cast (show cost k ≤ 7*7^k by have h := recurrence k; omega)
  have e : (2 : ℝ) ^ logb 2 7 = 7 := rpow_logb (by norm_num) (by norm_num) (by norm_num)
  have p : 0 ≤ logb 2 7 := by
    unfold logb
    exact div_nonneg (log_nonneg (by norm_num)) (log_nonneg (by norm_num))
  calc
    _ ≤ 7*7^k := b
    _ = 7*((2 : ℝ)^k)^logb 2 7 := by rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2), mul_comm (k:ℝ), Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), e, Real.rpow_natCast]
    _ ≤ 7*(2*(n:ℝ))^logb 2 7 := by
      gcongr
      exact_mod_cast hi
    _ = _ := by rw [Real.mul_rpow (by norm_num) (by positivity), e]; ring


open Matrix
noncomputable section
variable {R : Type} [Ring R]
abbrev Mat (R I : Type) := Matrix I I R

def combine {I : Type} (mul : Mat R I → Mat R I → Mat R I)
    (X Y : Mat R (I ⊕ I)) : Mat R (I ⊕ I) :=
  let a := X.toBlocks₁₁
  let b := X.toBlocks₁₂
  let c := X.toBlocks₂₁
  let d := X.toBlocks₂₂
  let e := Y.toBlocks₁₁
  let f := Y.toBlocks₁₂
  let g := Y.toBlocks₂₁
  let h := Y.toBlocks₂₂
  let p := mul (a+d) (e+h)
  let q := mul (c+d) e
  let r := mul a (f-h)
  let s := mul d (g-e)
  let t := mul (a+b) h
  let u := mul (c-a) (e+f)
  let v := mul (b-d) (g+h)
  fromBlocks (p+s-t+v) (r+t) (q+s) (p-q+r+u)

lemma blocks {I : Type} [Fintype I] [DecidableEq I] (X Y : Mat R (I ⊕ I)) :
    combine (· * ·) X Y = X * Y := by
  obtain ⟨a,b,c,d⟩ := seven X.toBlocks₁₁ X.toBlocks₁₂ X.toBlocks₂₁ X.toBlocks₂₂
    Y.toBlocks₁₁ Y.toBlocks₁₂ Y.toBlocks₂₁ Y.toBlocks₂₂
  unfold combine
  dsimp only
  rw [a,b,c,d, ← fromBlocks_multiply, fromBlocks_toBlocks, fromBlocks_toBlocks]

def transport {I J : Type} (e : I ≃ J) (mul : Mat R I → Mat R I → Mat R I)
    (X Y : Mat R J) : Mat R J :=
  (mul (X.submatrix e e) (Y.submatrix e e)).submatrix e.symm e.symm

lemma transport_mul {I J : Type} [Fintype I] [Fintype J] (e : I ≃ J)
    (X Y : Mat R J) : transport e (· * ·) X Y = X * Y := by
  dsimp only [transport]
  rw [submatrix_mul_equiv]
  ext i j
  simp

abbrev Square (R : Type) (k : ℕ) := Mat R (Fin (2^k))
def halves (k : ℕ) : (Fin (2^k) ⊕ Fin (2^k)) ≃ Fin (2^(k+1)) :=
  Fintype.equivOfCardEq (by simp [pow_succ, mul_two])

def fast : (k : ℕ) → Square R k → Square R k → Square R k
| 0 => fun X Y => Matrix.of fun i j => X i 0 * Y 0 j
| k+1 => transport (halves k) (combine (fast k))

lemma correct (k : ℕ) : fast (R := R) k = (· * ·) := by
  induction k with
  | zero =>
    funext X Y
    ext i j
    simp [fast, Matrix.mul_apply]
  | succ k ih =>
    rw [fast, ih, show combine (R := R) (I := Fin (2^k)) (· * ·) = (· * ·) from
      funext fun X => funext (blocks X)]
    exact funext fun X => funext (transport_mul _ X)

def enlarge (n : ℕ) :
    Fin (2^Nat.clog 2 n) ≃ (Fin n ⊕ Fin (2^Nat.clog 2 n - n)) :=
  Fintype.equivOfCardEq (by
    simp only [Fintype.card_sum, Fintype.card_fin]
    have h : n ≤ 2^Nat.clog 2 n := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp le_rfl
    omega)

def padded {n : ℕ} (X Y : Mat R (Fin n)) : Mat R (Fin n) :=
  (transport (enlarge n) (fast (Nat.clog 2 n))
    (fromBlocks X 0 0 0) (fromBlocks Y 0 0 0)).toBlocks₁₁

/-- logic.complexity.strassen.proof (b). Multiply padded matrices and extract the original block. -/
theorem product {n : ℕ} (X Y : Mat R (Fin n)) : padded X Y = X * Y := by
  unfold padded
  rw [correct, transport_mul, fromBlocks_multiply]
  simp
end

end Arche.Lessons.Complexity.Strassen
