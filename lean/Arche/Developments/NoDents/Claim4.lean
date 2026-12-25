import Arche.Lessons.First.W5Near.PowersOfTwo
import Arche.Lessons.First.W5Near.UnitBall

set_option autoImplicit false

namespace Arche.Developments.NoDents.Claim4

/-!
Certificate for the claim `m4` of `dev.ana.near.unit-ball.no-dents`, stated in the section
"Lengths belong to shifts": three distances, and which of the two demands each fails.

`UnitBall.two` is the usual length `√(x² + y²)` in the plane. `PowersOfTwo.d` is the halving
distance.
-/

open Arche.Lessons.First.W5Near
open NormMetric (IsDistance IsNorm)
open UnitBall (two two_isNorm)

/-! ### The root -/

/-- The distance `√|x - y|` on the line. -/
noncomputable def root (x y : ℝ) : ℝ := √|x - y|

theorem root_isDistance : IsDistance root := by
  refine ⟨fun _ _ => Real.sqrt_nonneg _, fun x y => ?_, fun x y => ?_, fun x y z => ?_⟩
  · rw [root, Real.sqrt_eq_zero (abs_nonneg _), abs_eq_zero, sub_eq_zero]
  · rw [root, root, abs_sub_comm]
  · refine Real.sqrt_le_iff.2 ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
    have a := Real.sq_sqrt (abs_nonneg (x - y))
    have b := Real.sq_sqrt (abs_nonneg (y - z))
    have c := mul_nonneg (Real.sqrt_nonneg |x - y|) (Real.sqrt_nonneg |y - z|)
    have := abs_sub_le x y z
    unfold root
    nlinarith

theorem sqrt_four (x : ℝ) : √|4 * x| = 2 * √|x| := by
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), Real.sqrt_mul (by norm_num),
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-! ### The trains -/

/-- `P` and `Q` lie on one line through `0`, the line of all multiples of some `u ≠ 0`. -/
def OneLine (P Q : ℝ × ℝ) : Prop := ∃ u : ℝ × ℝ, u ≠ 0 ∧ ∃ a b : ℝ, P = a • u ∧ Q = b • u

open Classical in
/-- The distance along the rails, if all trains go through `0`. -/
noncomputable def rail (P Q : ℝ × ℝ) : ℝ := if OneLine P Q then two (P - Q) else two P + two Q

theorem oneLine_symm {P Q : ℝ × ℝ} (h : OneLine P Q) : OneLine Q P := by
  obtain ⟨u, hu, a, b, ha, hb⟩ := h
  exact ⟨u, hu, b, a, hb, ha⟩

theorem oneLine_self (P : ℝ × ℝ) : OneLine P P := by
  by_cases h : P = 0
  · exact ⟨(1, 0), by simp, 0, 0, by simp [h], by simp [h]⟩
  · exact ⟨P, h, 1, 1, by simp, by simp⟩

theorem oneLine_zero (P : ℝ × ℝ) : OneLine 0 P := by
  obtain ⟨u, hu, a, _, ha, -⟩ := oneLine_self P
  exact ⟨u, hu, 0, a, by simp, ha⟩

/-- If `Q ≠ 0`, there is only one line through `0` and `Q`. -/
theorem oneLine_trans {P Q R : ℝ × ℝ} (hQ : Q ≠ 0) (h : OneLine P Q) (h' : OneLine Q R) :
    OneLine P R := by
  obtain ⟨u, hu, a, b, rfl, hb⟩ := h
  obtain ⟨w, hw, c, e, hc, rfl⟩ := h'
  have c0 : c ≠ 0 := by rintro rfl; exact hQ (by simpa using hc)
  refine ⟨u, hu, a, e * (c⁻¹ * b), rfl, ?_⟩
  have : w = c⁻¹ • (b • u) := by rw [← hb, hc, smul_smul, inv_mul_cancel₀ c0, one_smul]
  rw [this, smul_smul, smul_smul, mul_assoc]

theorem rail_pos {P Q : ℝ × ℝ} (h : OneLine P Q) : rail P Q = two (P - Q) := ite_eq_left h

theorem rail_neg {P Q : ℝ × ℝ} (h : ¬ OneLine P Q) : rail P Q = two P + two Q := ite_eq_right h

theorem two_sub_le (P Q : ℝ × ℝ) : two (P - Q) ≤ two P + two Q := by
  have := two_isNorm.add_le P (-Q)
  rwa [two_isNorm.neg, ← sub_eq_add_neg] at this

/-- The rails are never shorter than the straight way. -/
theorem le_rail (P Q : ℝ × ℝ) : two (P - Q) ≤ rail P Q := by
  by_cases h : OneLine P Q
  · rw [rail_pos h]
  · rw [rail_neg h]; exact two_sub_le P Q

theorem rail_isDistance : IsDistance rail := by
  have symm : ∀ P Q, rail P Q = rail Q P := fun P Q => by
    by_cases h : OneLine P Q
    · rw [rail_pos h, rail_pos (oneLine_symm h), two_isNorm.sub_comm]
    · rw [rail_neg h, rail_neg fun h' => h (oneLine_symm h'), add_comm]
  -- the way to the capital is at most the way to `Q` and from there to the capital
  have via : ∀ P Q, two P ≤ two (P - Q) + two Q := fun P Q => by
    have := two_isNorm.add_le (P - Q) Q
    rwa [sub_add_cancel] at this
  refine ⟨fun P Q => (two_isNorm.nonneg _).trans (le_rail P Q), fun P Q => ⟨fun h => ?_, ?_⟩, symm,
    fun P Q R => ?_⟩
  · exact sub_eq_zero.1 (two_isNorm.eq_zero _ (le_antisymm (h ▸ le_rail P Q) (two_isNorm.nonneg _)))
  · rintro rfl
    rw [rail_pos (oneLine_self P), sub_self, two_isNorm.zero]
  · by_cases hPR : OneLine P R
    · rw [rail_pos hPR]
      have := two_isNorm.add_le (P - Q) (Q - R)
      rw [sub_add_sub_cancel] at this
      linarith [le_rail P Q, le_rail Q R]
    · rw [rail_neg hPR]
      have a := via P Q
      have b := via R Q
      rw [two_isNorm.sub_comm R Q] at b
      by_cases h : OneLine P Q <;> by_cases h' : OneLine Q R
      · have hQ : Q = 0 := by
          by_contra hQ
          exact hPR (oneLine_trans hQ h h')
        have z := two_isNorm.zero
        rw [rail_pos h, rail_pos h']
        rw [hQ, z] at a b
        rw [hQ]
        linarith
      · rw [rail_pos h, rail_neg h']; linarith
      · rw [rail_neg h, rail_pos h']; linarith
      · rw [rail_neg h, rail_neg h']; linarith [two_isNorm.nonneg Q]

theorem rail_zero (P : ℝ × ℝ) : rail 0 P = two P := by
  rw [rail_pos (oneLine_zero P), zero_sub, two_isNorm.neg]

/-- `(1,0)` and `(1,b)` lie on different lines through `0`, if `b ≠ 0`. -/
theorem not_oneLine {b : ℝ} (hb : b ≠ 0) : ¬ OneLine (1, 0) (1, b) := by
  rintro ⟨⟨x, y⟩, -, s, t, h, h'⟩
  simp only [Prod.smul_mk, smul_eq_mul, Prod.mk.injEq] at h h'
  have s0 : s ≠ 0 := by rintro rfl; simp at h
  have y0 : y = 0 := by simpa [s0] using h.2.symm
  exact hb (by rw [h'.2, y0, mul_zero])

/-! ### The claim -/

/-- The claim `m4`. The last sentence of (b) is not in the claim: the distance along the rails is
in proportion for journeys from `0`, and not for those from every point. -/
theorem certificate :
    -- (a) the root is a distance, unchanged by shifts, and four times as far is twice as long
    (IsDistance root ∧ (∀ x y v : ℝ, root (x + v) (y + v) = root x y) ∧
      ∀ x : ℝ, √|4 * x| = 2 * √|x|) ∧
    -- (b) the distance along the rails is a distance
    (IsDistance rail ∧
      -- in proportion for journeys that start in `0`
      (∀ (t : ℝ) (P : ℝ × ℝ), rail 0 (t • P) = |t| * rail 0 P) ∧
      -- and changed by some shift
      (∃ P Q v : ℝ × ℝ, rail (P + v) (Q + v) ≠ rail P Q) ∧
      -- and not in proportion from every point
      ∃ (P v : ℝ × ℝ) (t : ℝ), rail P (P + t • v) ≠ |t| * rail P (P + v)) ∧
    -- (c) the halving distance: its values
    ((∀ x, PowersOfTwo.d x x = 0) ∧
      (∀ x y : ℤ, x ≠ y → ∃ k : ℕ, (2 : ℤ) ^ k ∣ x - y ∧ ¬ (2 : ℤ) ^ (k + 1) ∣ x - y) ∧
      (∀ (x y : ℤ) (k : ℕ), (2 : ℤ) ^ k ∣ x - y → ¬ (2 : ℤ) ^ (k + 1) ∣ x - y →
        PowersOfTwo.d x y = 1 / 2 ^ k) ∧
      -- it is a distance, unchanged by shifts, and to double a difference halves it
      IsDistance PowersOfTwo.d ∧
      (∀ x y v : ℤ, PowersOfTwo.d (x + v) (y + v) = PowersOfTwo.d x y) ∧
      ∀ x : ℤ, PowersOfTwo.d 0 (2 * x) = PowersOfTwo.d 0 x / 2) := by
  have exact_power : ∀ n : ℤ, n ≠ 0 → ∃ k : ℕ, (2 : ℤ) ^ k ∣ n ∧ ¬ (2 : ℤ) ^ (k + 1) ∣ n :=
    fun n hn => ⟨padicValInt 2 n, (PowersOfTwo.dvd_iff_le hn _).2 le_rfl, fun h => by
      have := (PowersOfTwo.dvd_iff_le hn _).1 h
      omega⟩
  refine ⟨⟨root_isDistance, fun x y v => by rw [root, root, add_sub_add_right_eq_sub], sqrt_four⟩,
    ⟨rail_isDistance, fun t P => ?_, ⟨(0, 0), (1, 0), (0, 1), ?_⟩, ⟨(1, 0), (0, 1), 2, ?_⟩⟩,
    fun x => (PowersOfTwo.d_eq_zero x x).2 rfl, fun x y h => exact_power _ (sub_ne_zero.2 h),
    fun x y k h h' => by rw [PowersOfTwo.d, PowersOfTwo.size_eq h h', one_div],
    ⟨fun _ _ => PowersOfTwo.size_nonneg _, PowersOfTwo.d_eq_zero, PowersOfTwo.d_symm,
      PowersOfTwo.d_triangle⟩,
    fun x y v => by rw [PowersOfTwo.d, PowersOfTwo.d, add_sub_add_right_eq_sub], fun x => ?_⟩
  · rw [rail_zero, rail_zero, two_isNorm.smul, Real.norm_eq_abs]
  · -- `(0,1)` and `(1,1)` lie on different lines, and `(0,0)` and `(1,0)` on one
    have h : ¬ OneLine ((0, 0) + (0, 1)) ((1, 0) + (0, 1)) := by
      rintro ⟨⟨x, y⟩, -, s, t, h, h'⟩
      simp only [Prod.mk_add_mk, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq, add_zero, zero_add]
        at h h'
      have s0 : s ≠ 0 := by rintro rfl; simp at h
      have x0 : x = 0 := by simpa [s0] using h.1.symm
      rw [x0, mul_zero] at h'
      exact one_ne_zero h'.1
    rw [rail_neg h, show ((0 : ℝ), (0 : ℝ)) = 0 from rfl, rail_zero]
    have : (0 : ℝ) < √(1 + 1) := by positivity
    simp only [two, Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero]
    norm_num
  · have e1 : ((1 : ℝ), (0 : ℝ)) + (2 : ℝ) • ((0 : ℝ), (1 : ℝ)) = (1, 2) := by ext <;> simp
    have e2 : ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) = (1, 1) := by ext <;> simp
    rw [e1, e2, rail_neg (not_oneLine two_ne_zero), rail_neg (not_oneLine one_ne_zero)]
    -- `1 + √5 < 2 (1 + √2)`
    have h5 : √(5 : ℝ) < 3 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have h2 : (1 : ℝ) < √2 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    norm_num [two]
    intro h
    linarith
  · by_cases hx : x = 0
    · simp [hx, PowersOfTwo.d, PowersOfTwo.size_zero]
    obtain ⟨k, h, h'⟩ := exact_power (0 - x) (by simpa using hx)
    have e : 0 - 2 * x = 2 * (0 - x) := by ring
    have a : (2 : ℤ) ^ (k + 1) ∣ 0 - 2 * x := by
      rw [e, pow_succ']; exact mul_dvd_mul_left 2 h
    have b : ¬ (2 : ℤ) ^ (k + 1 + 1) ∣ 0 - 2 * x := by
      rw [e, pow_succ' _ (k + 1)]
      exact fun H => h' ((mul_dvd_mul_iff_left two_ne_zero).1 H)
    rw [PowersOfTwo.d, PowersOfTwo.d, PowersOfTwo.size_eq a b, PowersOfTwo.size_eq h h', pow_succ,
      mul_inv]
    ring

end Arche.Developments.NoDents.Claim4
