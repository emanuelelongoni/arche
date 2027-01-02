import Arche.Lessons.NumberFieldUnits.Periodic
import Arche.Lessons.ContinuedFractions.EverySequence

/-! The square roots `√d = [A; b, c, b, c, …]`, from the quadratic equation of `[0; b, c, b, c, …]`. -/

namespace Arche.Lessons.Next.N5GoodFractions.ShortPeriods

open Filter Topology
open Arche.Lessons.Approximation.ContinuedFraction
open Arche.Lessons.ContinuedFractions
open Arche.Lessons.NumberFieldUnits

noncomputable section

/-- The digits `A; b, c, b, c, …`. -/
def dig (A b c : ℤ) : ℕ → ℤ
  | 0 => A
  | n+1 => if n % 2 = 0 then b else c

lemma dig_pos (A : ℤ) {b c : ℤ} (hb : 1 ≤ b) (hc : 1 ≤ c) (k : ℕ) : 1 ≤ dig A b c (k+1) := by
  change 1 ≤ if k % 2 = 0 then b else c
  split_ifs <;> assumption

lemma dig_two (A b c : ℤ) (k : ℕ) : dig A b c (k+3) = dig A b c (k+1) := by
  change (if (k+2) % 2 = 0 then b else c) = if k % 2 = 0 then b else c
  rw [Nat.add_mod_right]

/-! Step 1: the equation. -/

/-- The digits repeat, so `y = 1/(b + 1/(c + y))`. -/
lemma again {b c : ℤ} {y : ℝ} (I : Irrational y) (h : ∀ k, a y k = dig 0 b c k) :
    0 < y ∧ y = 1 / (b + 1 / (c + y)) := by
  have T : t y 3 = t y 1 := by
    refine Periodic.determined (irr I 3) (irr I 1) fun n => ?_
    rw [Periodic.tailDigit, Periodic.tailDigit, h, h, add_comm 3, add_comm 1, dig_two]
  have h0 := Periodic.stepBack I 0
  have h1 := Periodic.stepBack I 1
  have h2 := Periodic.stepBack I 2
  rw [h] at h0 h1 h2
  rw [T] at h2
  simp only [dig, Int.cast_zero, zero_add] at h0
  change y = 1 / t y 1 at h0
  change t y 1 = b + 1 / t y 2 at h1
  change t y 2 = c + 1 / t y 1 at h2
  have g : 0 < t y 1 := by linarith [large I 0]
  refine ⟨h0 ▸ one_div_pos.mpr g, ?_⟩
  rw [← h0] at h2
  rwa [← h2, ← h1]

/-- Step 1. For integers `b, c ≥ 1` the number `y = [0; b, c, b, c, …]` is the only positive root of
`X² + cX - c/b`. -/
theorem step1 {b c : ℤ} (hb : 1 ≤ b) (hc : 1 ≤ c) {y : ℝ} (I : Irrational y)
    (h : ∀ k, a y k = dig 0 b c k) :
    0 < y ∧ y^2 + c*y - c/b = 0 ∧ ∀ z : ℝ, 0 < z → z^2 + c*z - c/b = 0 → z = y := by
  obtain ⟨y0, e⟩ := again I h
  have B : (0:ℝ) < b := by exact_mod_cast hb
  have G : (0:ℝ) < c := by exact_mod_cast hc
  have cy : 0 < c + y := by linarith
  have e1 : y = (c + y) / (b*(c+y) + 1) := by
    have : (b:ℝ) + 1/(c+y) = (b*(c+y) + 1)/(c+y) := by field_simp
    rwa [this, one_div_div] at e
  have e2 : b*y^2 + b*c*y - c = 0 := by
    rw [eq_div_iff (by positivity)] at e1
    linarith
  have e3 : y^2 + c*y - c/b = 0 := by
    field_simp
    linarith
  refine ⟨y0, e3, fun z z0 ez => ?_⟩
  -- the other root is `-c - y`, which is negative
  have F : (z - y) * (z - (-c - y)) = 0 := by linear_combination ez - e3
  rcases mul_eq_zero.mp F with q | q <;> linarith

/-- An integer added to a number changes the first digit only. -/
lemma add_int (y : ℝ) (n A b c : ℤ) (h : ∀ k, a y k = dig A b c k) (k : ℕ) :
    a (y + n) k = dig (A + n) b c k := by
  cases k with
  | zero =>
    have : ⌊y⌋ = A := h 0
    change ⌊y + n⌋ = A + n
    rw [Int.floor_add_intCast, this]
  | succ k =>
    have T : t (y + n) 1 = t y 1 := by
      change 1 / (y + n - ⌊y + n⌋) = 1 / (y - ⌊y⌋)
      rw [Int.floor_add_intCast]; push_cast; congr 1; ring
    rw [a, EverySequence.t_shift, T, ← EverySequence.t_shift]
    exact h (k+1)

/-! Step 2. -/

/-- Step 2. If `√d = [A; b, c, b, c, …]`, then `c = 2A`, `d = A² + 2A/b`, and `r = 2A/b` is an
integer that divides `2A`. -/
theorem step2 {d : ℕ} (I : Irrational √d) {A b c : ℤ} (h : ∀ k, a √d k = dig A b c k) :
    c = 2*A ∧ (d:ℝ) = A^2 + 2*A/b ∧ ∃ r : ℤ, (r:ℝ) = 2*A/b ∧ r ∣ 2*A ∧ 1 ≤ r ∧ 1 ≤ A := by
  have hd := Error.digit_pos I
  have hb : 1 ≤ b := by have := hd 0; rwa [h] at this
  have hc : 1 ≤ c := by have := hd 1; rwa [h] at this
  have h' : ∀ k, a (√d - A) k = dig 0 b c k := by
    have := add_int √d (-A) A b c h
    simpa [← sub_eq_add_neg] using this
  obtain ⟨-, e, -⟩ := step1 hb hc (I.sub_intCast A) h'
  have B : (0:ℝ) < b := by exact_mod_cast hb
  have S : √(d:ℝ)^2 = d := Real.sq_sqrt d.cast_nonneg
  -- the equation after inserting `y = √d - A`
  have E : (d:ℝ) + (c/2 - A)^2 + 2*(c/2 - A)*√d = c^2/4 + c/b := by
    linear_combination e - S
  have cA : c = 2*A := by
    by_contra ne
    have ne' : ((c - 2*A : ℤ) : ℝ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr ne
    refine I ⟨((c:ℚ)^2/4 + c/b - d - (c/2 - A)^2) / (c - 2*A : ℤ), ?_⟩
    push_cast at ne' ⊢
    rw [div_eq_iff ne']
    linarith
  have dA : (d:ℝ) = A^2 + 2*A/b := by
    rw [cA] at E; push_cast at E
    linear_combination E
  have R : (((d:ℤ) - A^2 : ℤ) : ℝ) = 2*A/b := by push_cast; linarith
  have M : ((d:ℤ) - A^2) * b = 2*A := by
    rw [eq_div_iff B.ne'] at R
    exact_mod_cast R
  exact ⟨cA, dA, (d:ℤ) - A^2, R, ⟨b, M.symm⟩, by nlinarith, by omega⟩

/-! Step 3. -/

/-- `√(m² + r)` is irrational if `1 ≤ r ≤ 2m`, as `m² + r` lies between `m²` and `(m+1)²`. -/
lemma not_square {m r : ℕ} (hr : 1 ≤ r) (h : r ≤ 2*m) : ¬ IsSquare (m^2 + r) := by
  rintro ⟨x, hx⟩
  have h1 : m < x := by nlinarith
  have h2 : x < m + 1 := by nlinarith
  omega

/-- Step 3. If `r` divides `2m`, then `√(m² + r) = [m; 2m/r, 2m, 2m/r, 2m, …]`. -/
theorem step3 {m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) (h : r ∣ 2*m) (k : ℕ) :
    a √((m^2 + r : ℕ) : ℝ) k = dig m (2*m/r : ℕ) (2*m) k := by
  obtain ⟨b, hb⟩ := h
  have b1 : 1 ≤ b := by
    rcases b with _ | b
    · omega
    · omega
  rw [hb, Nat.mul_div_cancel_left _ hr]
  have B1 : (1:ℤ) ≤ b := by exact_mod_cast b1
  have C1 : (1:ℤ) ≤ 2*m := by omega
  -- the number with the digits `0; b, 2m, b, 2m, …`
  obtain ⟨y, ⟨-, I⟩, dy, -⟩ := EverySequence.everySequence (dig_pos 0 B1 C1)
  obtain ⟨-, -, only⟩ := step1 B1 C1 I dy
  have R : (0:ℝ) < r := by exact_mod_cast hr
  have B : (0:ℝ) < b := by exact_mod_cast b1
  have H : (2:ℝ)*m = r*b := by exact_mod_cast hb
  have S : √((m^2 + r : ℕ) : ℝ)^2 = m^2 + r := by
    rw [Real.sq_sqrt (Nat.cast_nonneg _)]; push_cast; rfl
  have pos : 0 < √((m^2 + r : ℕ) : ℝ) - m := by
    rw [sub_pos]
    apply Real.lt_sqrt_of_sq_lt
    push_cast; linarith
  have e : √((m^2 + r : ℕ) : ℝ) - m = y := by
    refine only _ pos ?_
    push_cast [S] at S ⊢
    have q : (2:ℝ)*m/b = r := by rw [H]; field_simp
    rw [q]
    linear_combination S
  have := add_int y m 0 b (2*m) dy k
  rw [← e] at this
  simpa using this

/-- x.nt.good-fractions.short-periods.solution. For an integer `d ≥ 2` that is no square, the
partial quotients of `√d` are `A; b, c, b, c, …` for some `A, b, c` exactly if `d = m² + r` with
integers `m, r ≥ 1` such that `r` divides `2m`. Every such number `m² + r` is at least `2` and no
square, and `√(m² + r) = [m; 2m/r, 2m, 2m/r, 2m, …]`, as partial quotients and as a limit. -/
theorem shortPeriods :
    (∀ d : ℕ, 2 ≤ d → ¬ IsSquare d →
      ((∃ A b c : ℤ, ∀ k, a √d k = dig A b c k) ↔
        ∃ m r : ℕ, 1 ≤ m ∧ 1 ≤ r ∧ r ∣ 2*m ∧ d = m^2 + r)) ∧
    ∀ m r : ℕ, 1 ≤ m → 1 ≤ r → r ∣ 2*m →
      2 ≤ m^2 + r ∧ ¬ IsSquare (m^2 + r) ∧
      (∀ k, a √((m^2 + r : ℕ) : ℝ) k = dig m (2*m/r : ℕ) (2*m) k) ∧
      Tendsto (EverySequence.r (dig m (2*m/r : ℕ) (2*m))) atTop (𝓝 √((m^2 + r : ℕ) : ℝ)) := by
  refine ⟨fun d _ sq => ⟨?_, ?_⟩, fun m r hm hr h => ?_⟩
  · rintro ⟨A, b, c, h⟩
    obtain ⟨-, e, r, hr, dv, r1, A1⟩ := step2 (irrational_sqrt_natCast_iff.mpr sq) h
    lift A to ℕ using by omega
    lift r to ℕ using by omega
    refine ⟨A, r, by omega, by omega, by exact_mod_cast dv, ?_⟩
    rw [← hr] at e
    exact_mod_cast e
  · rintro ⟨m, r, hm, hr, h, rfl⟩
    exact ⟨_, _, _, step3 hm hr h⟩
  · have sq := not_square hr (Nat.le_of_dvd (by omega) h)
    refine ⟨by nlinarith, sq, step3 hm hr h, ?_⟩
    have := EverySequence.to_number (irrational_sqrt_natCast_iff.mpr sq)
    rwa [funext (step3 hm hr h)] at this

/-- The remarks. For the numbers `d = m² + r` of the list, the digits after the first are all equal
exactly if `d` has the form `n² + 1`; four families; and the list below `20`. -/
theorem remark :
    (∀ m r : ℕ, 1 ≤ m → 1 ≤ r → r ∣ 2*m →
      ((∀ k, a √((m^2 + r : ℕ) : ℝ) (k+2) = a √((m^2 + r : ℕ) : ℝ) (k+1)) ↔
        ∃ n : ℕ, m^2 + r = n^2 + 1)) ∧
    (∀ m : ℕ, 1 ≤ m → 1 ∣ 2*m ∧ 2 ∣ 2*m ∧ m ∣ 2*m ∧ 2*m ∣ 2*m) ∧
    ∀ d < 20, (∃ m r : ℕ, 1 ≤ m ∧ 1 ≤ r ∧ r ∣ 2*m ∧ d = m^2 + r) ↔
      d ∈ ({2, 3, 5, 6, 8, 10, 11, 12, 15, 17, 18} : Finset ℕ) := by
  refine ⟨fun m r hm hr h => ?_, fun m _ => ⟨one_dvd _, dvd_mul_right _ _, dvd_mul_left _ _,
    dvd_rfl⟩, fun d hd => ?_⟩
  · have le := Nat.le_of_dvd (by omega) h
    have one : (∃ n : ℕ, m^2 + r = n^2 + 1) ↔ r = 1 := by
      constructor
      · rintro ⟨n, hn⟩
        have h1 : m ≤ n := by by_contra; nlinarith
        have h2 : n < m + 1 := by nlinarith
        obtain rfl : n = m := by omega
        omega
      · rintro rfl; exact ⟨m, rfl⟩
    rw [one]
    simp only [step3 hm hr h]
    constructor
    · intro H
      have := H 0
      simp only [dig] at this
      norm_num at this
      have e : 2*m/r = 2*m := by zify; linarith
      by_contra ne
      have := Nat.div_lt_self (show 0 < 2*m by omega) (show 1 < r by omega)
      omega
    · rintro rfl k
      simp [dig]
  · have small : (∃ m r : ℕ, 1 ≤ m ∧ 1 ≤ r ∧ r ∣ 2*m ∧ d = m^2 + r) ↔
        ∃ m < 5, ∃ r < 20, 1 ≤ m ∧ 1 ≤ r ∧ r ∣ 2*m ∧ d = m^2 + r := by
      constructor
      · rintro ⟨m, r, h1, h2, h3, h4⟩
        exact ⟨m, by nlinarith, r, by nlinarith, h1, h2, h3, h4⟩
      · rintro ⟨m, -, r, -, h⟩; exact ⟨m, r, h⟩
    rw [small]
    interval_cases d <;> decide

end
end Arche.Lessons.Next.N5GoodFractions.ShortPeriods
