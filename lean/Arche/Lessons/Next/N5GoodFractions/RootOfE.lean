import Arche.Lessons.Next.N5GoodFractions.EulerMatrix

/-! The digits of `e^{1/s}` from the digits of `coth (1/(2s))`, by moving the matrix `C` through the
product. The matrices `D`, `C` and their action on numbers are those of `EulerMatrix`. -/

namespace Arche.Lessons.Next.N5GoodFractions.RootOfE

open Matrix Filter Topology
open Arche.Lessons.Approximation.ContinuedFraction
open Arche.Lessons.ContinuedFractions
open Arche.Lessons.Next.N5GoodFractions.EulerMatrix (D C act act_mul act_D act_C D_den C_den)

noncomputable section

/-- Step 1, for every integer `t`. -/
theorem slide (t : ℤ) : C * D (2*t) = D 1 * D (t-1) * D 1 * C ∧
    C * D (2*t) = !![2*t+1, 1; 2*t-1, 1] := by
  constructor <;>
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [C, D] <;> ring

/-- The number `w = (e^{1/s}+1)/(e^{1/s}-1)`. -/
def w (s : ℕ) : ℝ := (Real.exp (1/s) + 1)/(Real.exp (1/s) - 1)

variable {s : ℕ}

lemma w_coth (hs : 1 ≤ s) : Real.coth (1/((2*s : ℕ) : ℝ)) = w s := by
  have S : (0:ℝ) < s := by exact_mod_cast hs
  rw [Coth.coth_exp (by push_cast; positivity), w]
  have : (2:ℝ)/((2*s : ℕ) : ℝ) = 1/s := by push_cast; field_simp
  rw [this]

lemma w_irr (hs : 1 ≤ s) : Irrational (w s) :=
  w_coth hs ▸ (Coth.coth.1 (2*s) (by omega)).2.1

/-- The digits `2s; 6s, 10s, …` of `w`, written as `2t` with `t = (2m+1)s`. -/
lemma w_digit (hs : 1 ≤ s) (m : ℕ) : a (w s) m = 2*((2*m+1)*s) := by
  rw [← w_coth hs, (Coth.coth.1 (2*s) (by omega)).2.2.1]
  push_cast; ring

lemma e_gt (hs : 1 ≤ s) : 1 < Real.exp (1/s) :=
  Real.one_lt_exp_iff.mpr (one_div_pos.mpr (by exact_mod_cast hs))

/-! Step 2. -/

/-- The rest `w_n = [2(2n+1)s; 2(2n+3)s, …]`. -/
def rest (s n : ℕ) : ℝ := t (w s) n

lemma rest_gt (hs : 1 ≤ s) (n : ℕ) : 1 < rest s n := by
  have h := gap (w_irr hs) n
  rw [w_digit hs] at h
  push_cast at h
  have S : (1:ℝ) ≤ s := by exact_mod_cast hs
  unfold rest
  nlinarith [mul_nonneg n.cast_nonneg (α := ℝ) (show (0:ℝ) ≤ s by linarith)]

lemma rest_step (hs : 1 ≤ s) (n : ℕ) :
    rest s n = act (D (2*((2*n+1)*s))) (rest s (n+1)) := by
  rw [act_D _ (by linarith [rest_gt hs (n+1)])]
  have := NumberFieldUnits.Periodic.stepBack (w_irr hs) n
  rwa [w_digit hs] at this

/-- The numbers `u_n = (w_n+1)/(w_n-1)`. -/
def u (s n : ℕ) : ℝ := act C (rest s n)

lemma u_gt (hs : 1 ≤ s) (n : ℕ) : 1 < u s n := by
  have := rest_gt hs n
  rw [u, act_C, one_lt_div (by linarith)]
  linarith

/-- `e^{1/s} = (w+1)/(w-1)` is the image of `w` under `C`. -/
lemma u_zero (hs : 1 ≤ s) : u s 0 = Real.exp (1/s) := by
  have h : Real.exp (1/s) - 1 ≠ 0 := by linarith [e_gt hs]
  change act C (w s) = _
  rw [act_C, w, div_add_one h, div_sub_one h, div_div_div_cancel_right₀ h]
  ring

/-- One block, by step 1 with `t = (2n+1)s`. -/
lemma block (hs : 1 ≤ s) (n : ℕ) :
    u s n = act (D 1 * D ((2*n+1)*s-1) * D 1) (u s (n+1)) := by
  rw [u, rest_step hs, ← act_mul _ _ _ (D_den _ (by linarith [rest_gt hs (n+1)])), (slide _).1,
    act_mul _ _ _ (C_den (rest_gt hs (n+1)))]
  rfl

/-- The same block in digits: `u_n = [1; (2n+1)s-1, 1, u_{n+1}]`. -/
lemma block_digits (hs : 1 ≤ s) (n : ℕ) :
    u s n = 1 + 1/((((2*n+1)*s-1 : ℤ) : ℝ) + 1/(1 + 1/u s (n+1))) := by
  have g0 : 0 < u s (n+1) := by linarith [u_gt hs (n+1)]
  have p : 0 < 1 + 1/u s (n+1) := by positivity
  have z : (0:ℝ) ≤ (((2*n+1)*s-1 : ℤ) : ℝ) := by
    have : (0:ℤ) ≤ (2*n+1)*s-1 := by
      have : (1:ℤ) ≤ s := by exact_mod_cast hs
      nlinarith [mul_nonneg (Int.natCast_nonneg n) (Int.natCast_nonneg s)]
    exact_mod_cast this
  have q : 0 < (((2*n+1)*s-1 : ℤ) : ℝ) + 1/(1 + 1/u s (n+1)) := by positivity
  rw [block hs, act_mul _ _ _ (D_den _ g0), act_D _ g0.ne', Int.cast_one,
    act_mul _ _ _ (D_den _ p), act_D _ p.ne', act_D _ q.ne', Int.cast_one]

/-- The product of the blocks `D(1) D((2m+1)s-1) D(1)` for `m < n`. -/
def new (s n : ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  ((List.range n).map fun m : ℕ => D 1 * D ((2*m+1)*s-1) * D 1).prod

/-- The lower row of the product has no negative entry and is not zero. -/
lemma new_row (hs : 1 ≤ s) (n : ℕ) :
    0 ≤ new s n 1 0 ∧ 0 ≤ new s n 1 1 ∧ 1 ≤ new s n 1 0 + new s n 1 1 := by
  induction n with
  | zero => simp [new]
  | succ n ih =>
    have o : new s (n+1) = new s n * (D 1 * D ((2*n+1)*s-1) * D 1) := by
      simp [new, List.range_succ]
    have z : (0:ℤ) ≤ (2*n+1)*s-1 := by
      have : (1:ℤ) ≤ s := by exact_mod_cast hs
      nlinarith [mul_nonneg (Int.natCast_nonneg n) (Int.natCast_nonneg s)]
    rw [o]
    generalize ((2*n+1)*s-1 : ℤ) = x at z
    obtain ⟨h0, h1, h2⟩ := ih
    have := mul_nonneg h0 z
    simp only [Matrix.mul_apply, Fin.sum_univ_two, D]
    simp
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith

/-- `e^{1/s}` is the image of `u_n` under the product of the blocks. -/
theorem image (hs : 1 ≤ s) (n : ℕ) : act (new s n) (u s n) = Real.exp (1/s) := by
  induction n with
  | zero => simp [new, act, u_zero hs]
  | succ n ih =>
    have o : new s (n+1) = new s n * (D 1 * D ((2*n+1)*s-1) * D 1) := by
      simp [new, List.range_succ]
    have den : (((D 1 * D ((2*n+1)*s-1) * D 1) 1 0 : ℤ) * u s (n+1) +
        ((D 1 * D ((2*n+1)*s-1) * D 1) 1 1 : ℤ) : ℝ) ≠ 0 := by
      have z : (0:ℤ) ≤ (2*n+1)*s-1 := by
        have : (1:ℤ) ≤ s := by exact_mod_cast hs
        nlinarith [mul_nonneg (Int.natCast_nonneg n) (Int.natCast_nonneg s)]
      have g := u_gt hs (n+1)
      generalize ((2*n+1)*s-1 : ℤ) = x at z
      have z' : (0:ℝ) ≤ x := by exact_mod_cast z
      simp only [Matrix.mul_apply, Fin.sum_univ_two, D]
      simp
      nlinarith
    rw [o, act_mul _ _ _ den, ← block hs, ih]

/-- The numbers that begin with the digits `1; s-1, 1, 1, 3s-1, 1, …`. -/
def V (s k : ℕ) : ℝ :=
  if k % 3 = 0 then u s (k/3)
  else if k % 3 = 1 then (((2*(k/3 : ℕ)+1)*s-1 : ℤ) : ℝ) + 1/(1 + 1/u s (k/3+1))
  else 1 + 1/u s (k/3+1)

/-- The digits. -/
def dig (s k : ℕ) : ℤ := if k % 3 = 1 then (2*(k/3 : ℕ)+1)*s-1 else 1

lemma V0 (s m : ℕ) : V s (3*m) = u s m := by
  unfold V
  rw [ite_eq_left (by omega), show 3*m/3 = m by omega]
lemma V1 (s m : ℕ) :
    V s (3*m+1) = (((2*m+1)*s-1 : ℤ) : ℝ) + 1/(1 + 1/u s (m+1)) := by
  unfold V
  rw [ite_eq_right (by omega), ite_eq_left (by omega), show (3*m+1)/3 = m by omega]
lemma V2 (s m : ℕ) : V s (3*m+2) = 1 + 1/u s (m+1) := by
  unfold V
  rw [ite_eq_right (by omega), ite_eq_right (by omega), show (3*m+2)/3 = m by omega]
lemma dig0 (s m : ℕ) : dig s (3*m) = 1 := by
  unfold dig; rw [ite_eq_right (by omega)]
lemma dig1 (s m : ℕ) : dig s (3*m+1) = (2*m+1)*s-1 := by
  unfold dig; rw [ite_eq_left (by omega), show (3*m+1)/3 = m by omega]
lemma dig2 (s m : ℕ) : dig s (3*m+2) = 1 := by
  unfold dig; rw [ite_eq_right (by omega)]

lemma cases3 (k : ℕ) : ∃ m, k = 3*m ∨ k = 3*m+1 ∨ k = 3*m+2 := ⟨k/3, by omega⟩

/-- Each number is its digit and the inverse of the next one. -/
lemma V_step (hs : 1 ≤ s) (k : ℕ) : V s k = dig s k + 1/V s (k+1) := by
  obtain ⟨m, rfl | rfl | rfl⟩ := cases3 k
  · rw [V0, V1, dig0, block_digits hs, Int.cast_one]
  · rw [V1, show 3*m+1+1 = 3*m+2 by rfl, V2, dig1]
  · rw [V2, show 3*m+2+1 = 3*(m+1) by ring, V0, dig2, Int.cast_one]

/-- As `s ≥ 2`, all digits are at least `1`. -/
lemma dig_pos (hs : 2 ≤ s) (k : ℕ) : 1 ≤ dig s k := by
  obtain ⟨m, rfl | rfl | rfl⟩ := cases3 k
  · rw [dig0]
  · rw [dig1]
    have : (2:ℤ) ≤ s := by exact_mod_cast hs
    nlinarith [mul_nonneg (Int.natCast_nonneg m) (Int.natCast_nonneg s)]
  · rw [dig2]

lemma V_gt (hs : 2 ≤ s) (k : ℕ) : 1 < V s k := by
  have p (n : ℕ) : 0 < 1/u s n := one_div_pos.mpr (by linarith [u_gt (by omega : 1 ≤ s) n])
  have d : (1:ℝ) ≤ dig s k := by exact_mod_cast dig_pos hs k
  obtain ⟨m, rfl | rfl | rfl⟩ := cases3 k
  · rw [V0]; exact u_gt (by omega) _
  · rw [dig1] at d
    rw [V1]
    have : 0 < 1/(1 + 1/u s (m+1)) := by have := p (m+1); positivity
    linarith
  · rw [V2]; linarith [p (m+1)]

theorem digits (hs : 2 ≤ s) :
    Irrational (Real.exp (1/s)) ∧ ∀ k, a (Real.exp (1/s)) k = dig s k := by
  obtain ⟨I, d⟩ := Quotients.chain (V_step (by omega : 1 ≤ s)) (fun n => V_gt hs (n+1))
  have v0 : V s 0 = Real.exp (1/s) := (V0 s 0).trans (u_zero (by omega))
  rw [v0] at I d
  exact ⟨I, fun k => (d k).2⟩

/-- x.nt.good-fractions.root-of-e.solution. The identity of matrices for every integer `t`; for
`s ≥ 2` the number `e^{1/s}` is for every `n` the image of `u_n = (w_n+1)/(w_n-1) > 1` under the
product of the first `n` blocks, where `w_n` is the `n`-th complete quotient of
`w = coth (1/(2s))`; it is irrational with the partial quotients `a_{3m} = 1`,
`a_{3m+1} = (2m+1)s-1`, `a_{3m+2} = 1`, and its convergents tend to it. Then `√e`, with the digits
`1; 1, 1, 1, 5, 1, 1, 9, 1, …`. -/
theorem rootOfE :
    (∀ t : ℤ, C * D (2*t) = D 1 * D (t-1) * D 1 * C) ∧
    (∀ s : ℕ, 2 ≤ s →
      (∀ n : ℕ, 1 < (t (Real.coth (1/(2*s))) n + 1)/(t (Real.coth (1/(2*s))) n - 1) ∧
        act (((List.range n).map fun m : ℕ => D 1 * D ((2*m+1)*s-1) * D 1).prod)
          ((t (Real.coth (1/(2*s))) n + 1)/(t (Real.coth (1/(2*s))) n - 1)) =
            Real.exp (1/s)) ∧
      Irrational (Real.exp (1/s)) ∧
      (∀ m : ℕ, a (Real.exp (1/s)) (3*m) = 1 ∧ a (Real.exp (1/s)) (3*m+1) = (2*m+1)*s-1 ∧
        a (Real.exp (1/s)) (3*m+2) = 1) ∧
      Tendsto (EverySequence.r (a (Real.exp (1/s)))) atTop (𝓝 (Real.exp (1/s)))) ∧
    Irrational √(Real.exp 1) ∧
    ∀ m : ℕ, a √(Real.exp 1) (3*m) = 1 ∧ a √(Real.exp 1) (3*m+1) = 4*m+1 ∧
      a √(Real.exp 1) (3*m+2) = 1 := by
  refine ⟨fun t => (slide t).1, fun s hs => ⟨fun n => ?_, (digits hs).1, fun m => ?_,
    EverySequence.to_number (digits hs).1⟩, ?_⟩
  · have h1 : 1 ≤ s := by omega
    have e := w_coth h1
    push_cast at e
    rw [e, ← act_C]
    exact ⟨u_gt h1 n, image h1 n⟩
  · rw [(digits hs).2, (digits hs).2, (digits hs).2, dig0, dig1, dig2]
    exact ⟨rfl, rfl, rfl⟩
  · have R : √(Real.exp 1) = Real.exp (1/(2:ℕ)) := by
      rw [Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos _).le (Real.exp_pos _).le, ← Real.exp_add]
      norm_num
    have d := digits (s := 2) le_rfl
    rw [R]
    refine ⟨d.1, fun m => ?_⟩
    rw [d.2, d.2, d.2, dig0, dig1, dig2]
    refine ⟨rfl, ?_, rfl⟩
    push_cast; ring

/-- The remark for `s = 1`: the second digit would be `0`, the first block is `D(2)`, and the digits
of `e` begin with `2` instead, followed by the blocks `1, 2m, 1` for `m ≥ 1`. -/
theorem remark : dig 1 1 = 0 ∧ D 1 * D 0 * D 1 = D 2 ∧ a (Real.exp 1) 0 = 2 ∧
    ∀ m : ℕ, 1 ≤ m → a (Real.exp 1) (3*m-2) = dig 1 (3*m) ∧
      a (Real.exp 1) (3*m-1) = dig 1 (3*m+1) ∧ a (Real.exp 1) (3*m) = dig 1 (3*m+2) := by
  obtain ⟨-, -, -, -, h0, h⟩ := EulerMatrix.euler
  refine ⟨by decide, EulerMatrix.first, h0, fun m hm => ?_⟩
  rw [dig0, dig1, dig2]
  refine ⟨(h m hm).1, ?_, (h m hm).2.2⟩
  rw [(h m hm).2.1]; push_cast; ring

end
end Arche.Lessons.Next.N5GoodFractions.RootOfE
