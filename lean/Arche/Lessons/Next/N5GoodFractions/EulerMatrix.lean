import Arche.Lessons.Next.N5GoodFractions.Coth
import Mathlib.LinearAlgebra.Matrix.Notation

/-! The digits of `e` from the digits of `(e+1)/(e-1)`, by moving a matrix of determinant `-2`
through the product. -/

namespace Arche.Lessons.Next.N5GoodFractions.EulerMatrix

open Matrix
open Arche.Lessons.Approximation.ContinuedFraction
open Arche.Lessons.ContinuedFractions

noncomputable section

/-- The matrix of one digit. -/
def D (d : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![d, 1; 1, 0]

/-- The step from `w` to `e`. -/
def C : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 1, -1]

/-- Step 1. -/
theorem slide (m : ℕ) : C * D (4*m+2) = D 1 * D (2*m) * D 1 * C ∧
    C * D (4*m+2) = !![4*(m:ℤ)+3, 1; 4*m+1, 1] := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [C, D] <;> ring
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [C, D] <;> ring

/-- The product `D(2) D(6) ⋯ D(4n-2)`. -/
def old (n : ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  ((List.range n).map fun m : ℕ => D (4*m+2)).prod

/-- The product of the blocks `D(1) D(2m) D(1)` for `m < n`. -/
def new (n : ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  ((List.range n).map fun m : ℕ => D 1 * D (2*m) * D 1).prod

/-- Step 2, for the matrices: `C` passes through the whole product. -/
theorem pass (n : ℕ) : C * old n = new n * C := by
  induction n with
  | zero => simp [old, new]
  | succ n ih =>
    have o : old (n+1) = old n * D (4*n+2) := by simp [old, List.range_succ]
    have w : new (n+1) = new n * (D 1 * D (2*n) * D 1) := by simp [new, List.range_succ]
    rw [o, w, ← mul_assoc, ih, mul_assoc, (slide n).1, ← mul_assoc, ← mul_assoc]

/-- A matrix carries `x` to `(ax+b)/(cx+d)`. -/
def act (M : Matrix (Fin 2) (Fin 2) ℤ) (x : ℝ) : ℝ := (M 0 0 * x + M 0 1) / (M 1 0 * x + M 1 1)

/-- A product carries a number step by step. -/
lemma act_mul (M N : Matrix (Fin 2) (Fin 2) ℤ) (x : ℝ) (h : (N 1 0 * x + N 1 1 : ℝ) ≠ 0) :
    act (M * N) x = act M (act N x) := by
  have e (i : Fin 2) : (((M * N) i 0 : ℤ) : ℝ) * x + ((M * N) i 1 : ℤ) =
      (M i 0 * act N x + M i 1) * (N 1 0 * x + N 1 1) := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, act]
    push_cast
    field_simp
    ring
  rw [act, e 0, e 1, mul_div_mul_right _ _ h]
  rfl

lemma act_D (d : ℤ) {x : ℝ} (hx : x ≠ 0) : act (D d) x = d + 1/x := by
  simp [act, D]
  field_simp

lemma act_C (x : ℝ) : act C x = (x+1)/(x-1) := by
  simp [act, C, sub_eq_add_neg]

/-- `w = (e+1)/(e-1) = [2; 6, 10, …]`. -/
def w : ℝ := (Real.exp 1 + 1)/(Real.exp 1 - 1)

lemma e_gt : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos

lemma w_irr : Irrational w := by
  have := ((Coth.coth.1 2 (by norm_num)).2.1)
  rwa [Coth.coth_exp (by norm_num), Nat.cast_ofNat, div_self two_ne_zero] at this

lemma w_digit (n : ℕ) : a w n = 4*n+2 := Coth.coth.2.1 n

/-- The rest `w_n = [4n+2; 4n+6, …]`. -/
def rest (n : ℕ) : ℝ := t w n

lemma rest_gt (n : ℕ) : 1 < rest n := by
  have h := gap w_irr n
  rw [w_digit] at h
  push_cast at h
  have : (0:ℝ) ≤ n := n.cast_nonneg
  unfold rest
  linarith

lemma rest_step (n : ℕ) : rest n = act (D (4*n+2)) (rest (n+1)) := by
  rw [act_D _ (by linarith [rest_gt (n+1)])]
  have := NumberFieldUnits.Periodic.stepBack w_irr n
  rwa [w_digit] at this

/-- The numbers `u_n = (w_n+1)/(w_n-1)`. -/
def u (n : ℕ) : ℝ := act C (rest n)

lemma u_gt (n : ℕ) : 1 < u n := by
  have := rest_gt n
  rw [u, act_C, one_lt_div (by linarith)]
  linarith

lemma u_zero : u 0 = Real.exp 1 := by
  have := e_gt
  have h : Real.exp 1 - 1 ≠ 0 := by linarith
  change act C w = _
  rw [act_C, w, div_add_one h, div_sub_one h, div_div_div_cancel_right₀ h]
  ring

lemma D_den (d : ℤ) {x : ℝ} (hx : 0 < x) : ((D d 1 0 : ℤ) * x + (D d 1 1 : ℤ) : ℝ) ≠ 0 := by
  simp [D]; exact hx.ne'

lemma C_den {x : ℝ} (hx : 1 < x) : ((C 1 0 : ℤ) * x + (C 1 1 : ℤ) : ℝ) ≠ 0 := by
  simp [C]; intro h; linarith

/-- `w` is the image of `w_n` under `D(2) D(6) ⋯ D(4n-2)`, whose denominator is not zero there. -/
lemma w_image (n : ℕ) :
    ((old n 1 0 : ℤ) * rest n + (old n 1 1 : ℤ) : ℝ) ≠ 0 ∧ act (old n) (rest n) = w := by
  have key (n : ℕ) : 0 ≤ old n 1 0 ∧ 0 ≤ old n 1 1 ∧ 1 ≤ old n 1 0 + old n 1 1 := by
    induction n with
    | zero => simp [old]
    | succ n ih =>
      have o : old (n+1) = old n * D (4*n+2) := by simp [old, List.range_succ]
      rw [o]
      simp only [Matrix.mul_apply, Fin.sum_univ_two, D]
      simp
      refine ⟨by nlinarith, ih.1, ?_⟩
      nlinarith [mul_nonneg ih.1 (Int.natCast_nonneg n)]
  have den (n : ℕ) {x : ℝ} (hx : 1 < x) : ((old n 1 0 : ℤ) * x + (old n 1 1 : ℤ) : ℝ) ≠ 0 := by
    obtain ⟨h0, h1, h2⟩ := key n
    have h0' : (0:ℝ) ≤ old n 1 0 := by exact_mod_cast h0
    have h2' : (1:ℝ) ≤ old n 1 0 + old n 1 1 := by exact_mod_cast h2
    nlinarith
  refine ⟨den n (rest_gt n), ?_⟩
  induction n with
  | zero => simp [old, act, rest, t]
  | succ n ih =>
    have o : old (n+1) = old n * D (4*n+2) := by simp [old, List.range_succ]
    rw [o, act_mul _ _ _ (D_den _ (by linarith [rest_gt (n+1)])), ← rest_step, ih]

/-- Step 2. `e` is the image of `u_n` under the product of the blocks. -/
theorem image (n : ℕ) : act (new n) (u n) = Real.exp 1 := by
  rw [u, ← act_mul _ _ _ (C_den (rest_gt n)), ← pass, act_mul _ _ _ (w_image n).1,
    (w_image n).2, ← u_zero]
  rfl

/-- One block, by the first step: `u_n = [1; 2n, 1, u_{n+1}]`. -/
lemma block (n : ℕ) : u n = 1 + 1/(2*n + 1/(1 + 1/u (n+1))) := by
  have g := u_gt (n+1)
  have g0 : 0 < u (n+1) := by linarith
  have p : 0 < 1 + 1/u (n+1) := by positivity
  have q : (0:ℝ) < 2*n + 1/(1 + 1/u (n+1)) := by positivity
  have h : u n = act (D 1 * D (2*n) * D 1) (u (n+1)) := by
    rw [u, rest_step, ← act_mul _ _ _ (D_den _ (by linarith [rest_gt (n+1)])), (slide n).1,
      act_mul _ _ _ (C_den (rest_gt (n+1)))]
    rfl
  rw [h, act_mul _ _ _ (D_den _ g0), act_D _ g0.ne', Int.cast_one, act_mul _ _ _ (D_den _ p),
    act_D _ p.ne', Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, act_D _ q.ne', Int.cast_one]

/-- Step 3, the exception `D(1) D(0) D(1) = D(2)`. -/
lemma first : D 1 * D 0 * D 1 = D 2 := by decide

/-- The numbers that begin with the digits `2; 1, 2, 1, 1, 4, 1, …`. -/
def V (k : ℕ) : ℝ :=
  if k = 0 then Real.exp 1
  else if k % 3 = 1 then u (k/3+1)
  else if k % 3 = 2 then 2*(k/3+1 : ℕ) + 1/(1 + 1/u (k/3+2))
  else 1 + 1/u (k/3+1)

/-- The digits. -/
def dig (k : ℕ) : ℤ := if k = 0 then 2 else if k % 3 = 2 then 2*(k/3+1 : ℕ) else 1

lemma V1 (m : ℕ) : V (3*m+1) = u (m+1) := by
  unfold V
  rw [ite_eq_right (by omega), ite_eq_left (by omega), show (3*m+1)/3 = m by omega]
lemma V2 (m : ℕ) : V (3*m+2) = 2*(m+1 : ℕ) + 1/(1 + 1/u (m+2)) := by
  unfold V
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), show (3*m+2)/3 = m by omega]
lemma V3 (m : ℕ) : V (3*m+3) = 1 + 1/u (m+2) := by
  unfold V
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), show (3*m+3)/3 = m+1 by omega]
lemma dig1 (m : ℕ) : dig (3*m+1) = 1 := by
  unfold dig; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
lemma dig2 (m : ℕ) : dig (3*m+2) = 2*(m+1 : ℕ) := by
  unfold dig
  rw [ite_eq_right (by omega), ite_eq_left (by omega), show (3*m+2)/3 = m by omega]
lemma dig3 (m : ℕ) : dig (3*m+3) = 1 := by
  unfold dig; rw [ite_eq_right (by omega), ite_eq_right (by omega)]

lemma cases3 (k : ℕ) : k = 0 ∨ ∃ m, k = 3*m+1 ∨ k = 3*m+2 ∨ k = 3*m+3 := by
  rcases k with _|k
  · exact Or.inl rfl
  · exact Or.inr ⟨k/3, by omega⟩

/-- Step 3: each number is its digit and the inverse of the next one. -/
lemma V_step (k : ℕ) : V k = dig k + 1/V (k+1) := by
  rcases cases3 k with rfl | ⟨m, rfl | rfl | rfl⟩
  · rw [show 0+1 = 3*0+1 by rfl, V1]
    have g := u_gt 1
    have h := image 1
    have n1 : new 1 = D 2 := by simpa [new] using first
    rw [n1, act_D _ (by simpa using (by linarith : u 1 ≠ 0))] at h
    simpa [V, dig] using h.symm
  · rw [V1, show 3*m+1+1 = 3*m+2 by rfl, V2, dig1, block]
    push_cast; rfl
  · rw [V2, show 3*m+2+1 = 3*m+3 by rfl, V3, dig2]
    push_cast; rfl
  · rw [V3, show 3*m+3+1 = 3*(m+1)+1 by ring, V1, dig3]
    push_cast; rfl

lemma V_gt (k : ℕ) : 1 < V k := by
  have p (n : ℕ) : 0 < 1/u n := one_div_pos.mpr (by linarith [u_gt n])
  rcases cases3 k with rfl | ⟨m, rfl | rfl | rfl⟩
  · exact e_gt
  · rw [V1]; exact u_gt _
  · rw [V2]
    have : 0 < 1/(1 + 1/u (m+2)) := by have := p (m+2); positivity
    push_cast
    linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]
  · rw [V3]; linarith [p (m+2)]

/-- nt.continued-fractions.e.proof-by-a-change-of-basis. The identity of matrices, the image of
`u_n > 1` for every `n ≥ 1`, and the digits of `e = ∑ 1/k!`, which is irrational: `2`, and then
the blocks `1, 2m, 1` for `m ≥ 1`. -/
theorem euler :
    (∀ m : ℕ, C * D (4*m+2) = D 1 * D (2*m) * D 1 * C) ∧
    (∀ n : ℕ, 1 ≤ n → 1 < u n ∧ act (new n) (u n) = Real.exp 1) ∧
    Real.exp 1 = ∑' k : ℕ, 1 / (k.factorial : ℝ) ∧ Irrational (Real.exp 1) ∧
    a (Real.exp 1) 0 = 2 ∧ ∀ m : ℕ, 1 ≤ m →
      a (Real.exp 1) (3*m-2) = 1 ∧ a (Real.exp 1) (3*m-1) = 2*m ∧ a (Real.exp 1) (3*m) = 1 := by
  obtain ⟨I, d⟩ := Quotients.chain V_step (fun n => V_gt (n+1))
  have v0 : V 0 = Real.exp 1 := rfl
  rw [v0] at I d
  refine ⟨fun m => (slide m).1, fun n _ => ⟨u_gt n, image n⟩, ?_, I, (d 0).2, ?_⟩
  · rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    simp
  · rintro (_|m) hm
    · omega
    · rw [show 3*(m+1)-2 = 3*m+1 by omega, show 3*(m+1)-1 = 3*m+2 by omega,
        show 3*(m+1) = 3*m+3 by omega, (d _).2, (d _).2, (d _).2, dig1, dig2, dig3]
      exact ⟨rfl, rfl, rfl⟩

/-- The remark: `C` has the determinant `-2`. -/
theorem remark : C.det = -2 := by simp [C, Matrix.det_fin_two]

end
end Arche.Lessons.Next.N5GoodFractions.EulerMatrix
