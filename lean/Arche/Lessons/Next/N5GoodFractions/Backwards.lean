import Arche.Lessons.NumberFieldUnits.PellFraction

/-!
The square root of 1009 and its period (`nt.good-fractions.eg-backwards`). `t x k` is the complete
quotient `α_k` and `a x k` the partial quotient.

For use in other files: `step` computes one digit of a square root, `least` finds the least period,
and `root34` gives the digits of `√34`.
-/

namespace Arche.Lessons.Next.N5GoodFractions.Backwards

open Arche.Lessons.Approximation.ContinuedFraction
open Arche.Lessons.NumberFieldUnits.PellFraction (Period irrRoot sqRoot periodOf)

/-- One step for `√d`: if `α_k = (P + √d)/Q` and `s < √d < s + 1`, then the digit and the next
complete quotient are found with integers. -/
lemma step {d : ℕ} (s : ℤ) {k : ℕ} (k' : ℕ) {P Q : ℤ} (c P' Q' : ℤ) (h : t √(d:ℝ) k = (P + √(d:ℝ))/Q)
    (hs : 0 ≤ s ∧ s^2 < d ∧ d < (s+1)^2 ∧ 0 < Q ∧ 0 < Q' ∧ P' = c*Q - P ∧ Q*Q' = d - P'^2 ∧
      P' ≤ s ∧ s + 1 ≤ P' + Q) (hk : k' = k+1 := by rfl) :
    a √(d:ℝ) k = c ∧ t √(d:ℝ) k' = (P' + √(d:ℝ))/Q' := by
  subst hk
  obtain ⟨s0, s1, s2, q0, q0', eP, eQ, l1, l2⟩ := hs
  have S := sqRoot (d := d)
  have R0 := Real.sqrt_nonneg (d:ℝ)
  have s0' : (0:ℝ) ≤ s := by exact_mod_cast s0
  have b1 : (s:ℝ) < √(d:ℝ) := Real.lt_sqrt_of_sq_lt (by exact_mod_cast s1)
  have b2 : √(d:ℝ) < s + 1 := (Real.sqrt_lt' (by linarith)).mpr (by exact_mod_cast s2)
  have l1' : (P':ℝ) ≤ s := by exact_mod_cast l1
  have l2' : (s:ℝ) + 1 ≤ P' + Q := by exact_mod_cast l2
  have q : (0:ℝ) < Q := by exact_mod_cast q0
  have q' : (0:ℝ) < Q' := by exact_mod_cast q0'
  have eP' : (P':ℝ) = c*Q - P := by exact_mod_cast eP
  have eQ' : (Q:ℝ)*Q' = d - P'^2 := by exact_mod_cast eQ
  have fl : a √(d:ℝ) k = c := by
    unfold a
    rw [h, Int.floor_eq_iff, le_div_iff₀ q, div_lt_iff₀ q]
    constructor <;> linarith
  refine ⟨fl, ?_⟩
  change 1/(t √(d:ℝ) k - a √(d:ℝ) k) = _
  rw [fl, h, show (P + √(d:ℝ))/Q - c = (√(d:ℝ) - P')/Q by rw [eP']; field_simp; ring,
    one_div_div, div_eq_div_iff (by linarith) q'.ne']
  linear_combination eQ' - S

/-- A period whose last digit occurs nowhere before is the least one. -/
lemma least {d l : ℕ} (H : Period d l) (ne : ∀ j, 0 < j → j < l → a √(d:ℝ) j ≠ a √(d:ℝ) l) :
    IsLeast {l | Period d l} l := by
  refine ⟨H, fun m hm => ?_⟩
  by_contra! lt
  have := hm.2 (l-m) (by omega)
  rw [Nat.sub_add_cancel lt.le] at this
  exact ne (l-m) (by omega) (by have := hm.1; omega) this.symm

lemma start (d : ℕ) : t √(d:ℝ) 0 = (((0:ℤ):ℝ) + √(d:ℝ))/((1:ℤ):ℝ) := by simp [t]

lemma notSquare {d : ℕ} (s : ℕ) (h1 : s*s < d) (h2 : d < (s+1)*(s+1)) : ¬IsSquare d := by
  rintro ⟨r, rfl⟩
  have := Nat.mul_self_lt_mul_self_iff.mp h1
  have := Nat.mul_self_lt_mul_self_iff.mp h2
  omega

/-- `√1009 = [31; 1, 3, 3, 1, 62, …]` with the table of the complete quotients. -/
lemma root1009 : IsLeast {l | Period 1009 l} 5 ∧
    (a √(1009:ℕ) 0 = 31 ∧ a √(1009:ℕ) 1 = 1 ∧ a √(1009:ℕ) 2 = 3 ∧ a √(1009:ℕ) 3 = 3 ∧
      a √(1009:ℕ) 4 = 1 ∧ a √(1009:ℕ) 5 = 62) ∧
    (t √(1009:ℕ) 1 = ((31:ℤ) + √(1009:ℕ))/(48:ℤ) ∧ t √(1009:ℕ) 2 = ((17:ℤ) + √(1009:ℕ))/(15:ℤ) ∧
      t √(1009:ℕ) 3 = ((28:ℤ) + √(1009:ℕ))/(15:ℤ) ∧ t √(1009:ℕ) 4 = ((17:ℤ) + √(1009:ℕ))/(48:ℤ) ∧
      t √(1009:ℕ) 5 = ((31:ℤ) + √(1009:ℕ))/(1:ℤ)) := by
  obtain ⟨a0, t1⟩ := step 31 1 31 31 48 (start 1009) (by norm_num)
  obtain ⟨a1, t2⟩ := step 31 2 1 17 15 t1 (by norm_num)
  obtain ⟨a2, t3⟩ := step 31 3 3 28 15 t2 (by norm_num)
  obtain ⟨a3, t4⟩ := step 31 4 3 17 48 t3 (by norm_num)
  obtain ⟨a4, t5⟩ := step 31 5 1 31 1 t4 (by norm_num)
  obtain ⟨a5, t6⟩ := step 31 6 62 31 48 t5 (by norm_num)
  refine ⟨least ((periodOf (notSquare 31 (by norm_num) (by norm_num)) (by norm_num)).mpr
    (t6.trans t1.symm)) fun j j0 j5 => ?_, ⟨a0, a1, a2, a3, a4, a5⟩, t1, t2, t3, t4, t5⟩
  interval_cases j <;> omega

/-- `√7 = [2; 1, 1, 1, 4, …]`. -/
lemma root7 : IsLeast {l | Period 7 l} 4 ∧ a √(7:ℕ) 0 = 2 ∧ a √(7:ℕ) 1 = 1 ∧ a √(7:ℕ) 2 = 1 ∧
    a √(7:ℕ) 3 = 1 ∧ a √(7:ℕ) 4 = 4 := by
  obtain ⟨a0, t1⟩ := step 2 1 2 2 3 (start 7) (by norm_num)
  obtain ⟨a1, t2⟩ := step 2 2 1 1 2 t1 (by norm_num)
  obtain ⟨a2, t3⟩ := step 2 3 1 1 3 t2 (by norm_num)
  obtain ⟨a3, t4⟩ := step 2 4 1 2 1 t3 (by norm_num)
  obtain ⟨a4, t5⟩ := step 2 5 4 2 3 t4 (by norm_num)
  refine ⟨least ((periodOf (notSquare 2 (by norm_num) (by norm_num)) (by norm_num)).mpr
    (t5.trans t1.symm)) fun j j0 j5 => ?_, a0, a1, a2, a3, a4⟩
  interval_cases j <;> omega

/-- `√34 = [5; 1, 4, 1, 10, …]`. -/
lemma root34 : IsLeast {l | Period 34 l} 4 ∧ a √(34:ℕ) 0 = 5 ∧ a √(34:ℕ) 1 = 1 ∧
    a √(34:ℕ) 2 = 4 ∧ a √(34:ℕ) 3 = 1 ∧ a √(34:ℕ) 4 = 10 := by
  obtain ⟨a0, t1⟩ := step 5 1 5 5 9 (start 34) (by norm_num)
  obtain ⟨a1, t2⟩ := step 5 2 1 4 2 t1 (by norm_num)
  obtain ⟨a2, t3⟩ := step 5 3 4 4 9 t2 (by norm_num)
  obtain ⟨a3, t4⟩ := step 5 4 1 5 1 t3 (by norm_num)
  obtain ⟨a4, t5⟩ := step 5 5 10 5 9 t4 (by norm_num)
  refine ⟨least ((periodOf (notSquare 5 (by norm_num) (by norm_num)) (by norm_num)).mpr
    (t5.trans t1.symm)) fun j j0 j5 => ?_, a0, a1, a2, a3, a4⟩
  interval_cases j <;> omega

/-- nt.good-fractions.eg-backwards. `Period d l` says that `l ≥ 1` and `a_{k+l} = a_k` for `k ≥ 1`.
The digits of `√1009` with the least period 5, the table of `P_k`, `Q_k` in
`α_k = (P_k + √1009)/Q_k`, the two squares, and the least periods of `√7` and `√34`, which are even,
although 34 is a sum of two squares and 7 is not. -/
theorem backwards :
    (IsLeast {l | Period 1009 l} 5 ∧ 5 = 2*3 - 1 ∧ (62:ℤ) = 2*31 ∧
      (a √1009 0 = 31 ∧ a √1009 1 = 1 ∧ a √1009 2 = 3 ∧ a √1009 3 = 3 ∧ a √1009 4 = 1 ∧
        a √1009 5 = 62)) ∧
    (t √1009 1 = (31 + √1009)/48 ∧ t √1009 2 = (17 + √1009)/15 ∧ t √1009 3 = (28 + √1009)/15 ∧
      t √1009 4 = (17 + √1009)/48 ∧ t √1009 5 = (31 + √1009)/1) ∧
    (28^2 + 15^2 = 784 + 225 ∧ 784 + 225 = 1009) ∧
    (IsLeast {l | Period 7 l} 4 ∧
      (a √7 0 = 2 ∧ a √7 1 = 1 ∧ a √7 2 = 1 ∧ a √7 3 = 1 ∧ a √7 4 = 4) ∧
      ¬∃ x y : ℤ, 7 = x^2 + y^2) ∧
    (IsLeast {l | Period 34 l} 4 ∧
      (a √34 0 = 5 ∧ a √34 1 = 1 ∧ a √34 2 = 4 ∧ a √34 3 = 1 ∧ a √34 4 = 10) ∧
      34 = 5^2 + 3^2) := by
  have A := root1009
  have B := root7
  have C := root34
  push_cast at A B C
  refine ⟨⟨A.1, by norm_num, by norm_num, A.2.1⟩, A.2.2, by norm_num, ⟨B.1, B.2, ?_⟩,
    C.1, C.2, by norm_num⟩
  rintro ⟨x, y, e⟩
  have h1 : x ≤ 2 := by nlinarith
  have h2 : -2 ≤ x := by nlinarith
  have h3 : y ≤ 2 := by nlinarith
  have h4 : -2 ≤ y := by nlinarith
  interval_cases x <;> interval_cases y <;> omega

end Arche.Lessons.Next.N5GoodFractions.Backwards
