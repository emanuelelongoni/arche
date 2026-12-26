import Arche.Lessons.Next.C4Numeric.Shared
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Floor.Ring

/-!
# One rounding is a small relative error

The certificate of `lin.numeric.rounding.proof`.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.C4Numeric.Rounding

open Arche.Lessons.Next.C4Numeric.Shared

/-- The floating-point numbers with `t` digits to the base `β`: `0` and all `± m β^e` with
`β^(t-1) ≤ m < β^t` and an integer `e`. -/
def F (β t : ℕ) : Set ℝ :=
  {x | x = 0 ∨ ∃ (m : ℕ) (e : ℤ), β ^ (t - 1) ≤ m ∧ m < β ^ t ∧
    (x = m * (β : ℝ) ^ e ∨ x = -(m * (β : ℝ) ^ e))}

/-- `y` is a number of `S` that is nearest to `x`. -/
def IsNearest (S : Set ℝ) (x y : ℝ) : Prop := y ∈ S ∧ ∀ z ∈ S, |y - x| ≤ |z - x|

/-- The unit roundoff `½ β^(1-t)`. -/
noncomputable def unit (β t : ℕ) : ℝ := 1 / 2 * (β : ℝ) ^ (1 - (t : ℤ))

lemma neg_mem {β t : ℕ} {x : ℝ} (h : x ∈ F β t) : -x ∈ F β t := by
  rcases h with rfl | ⟨m, e, h1, h2, rfl | rfl⟩
  · exact Or.inl neg_zero
  · exact Or.inr ⟨m, e, h1, h2, Or.inr rfl⟩
  · exact Or.inr ⟨m, e, h1, h2, Or.inl (neg_neg _)⟩

/-- `F` is symmetric about `0`. -/
lemma IsNearest.neg {β t : ℕ} {x y : ℝ} (h : IsNearest (F β t) x y) :
    IsNearest (F β t) (-x) (-y) := by
  refine ⟨neg_mem h.1, fun z hz => ?_⟩
  have := h.2 (-z) (neg_mem hz)
  rwa [← abs_neg (-y - -x), ← abs_neg (z - -x), show -(-y - -x) = y - x by ring,
    show -(z - -x) = -z - x by ring]

/-- Step 1: the multiples `m β^e` with `β^s ≤ m ≤ β^(s+1)` lie in `F` (here `t = s + 1`). -/
lemma multiple_mem {β s : ℕ} (hβ : 2 ≤ β) (e : ℤ) (m : ℕ) (h1 : β ^ s ≤ m) (h2 : m ≤ β ^ (s + 1)) :
    (m : ℝ) * (β : ℝ) ^ e ∈ F β (s + 1) := by
  have hb : (β : ℝ) ≠ 0 := by positivity
  rcases h2.lt_or_eq with h | rfl
  · exact Or.inr ⟨m, e, h1, h, Or.inl rfl⟩
  · refine Or.inr ⟨β ^ s, e + 1, le_rfl, Nat.pow_lt_pow_right hβ (Nat.lt_succ_self s), Or.inl ?_⟩
    rw [zpow_add_one₀ hb]; push_cast; ring

/-- Step 1: a number of `F` is at most `β^s β^e` or a multiple of `β^e`. -/
lemma cases_mem {β s : ℕ} (hβ : 2 ≤ β) (e : ℤ) {z : ℝ} (hz : z ∈ F β (s + 1)) :
    z ≤ (β : ℝ) ^ s * (β : ℝ) ^ e ∨ ∃ k : ℤ, z = k * (β : ℝ) ^ e := by
  have hb : (0 : ℝ) < β := by positivity
  have hb1 : (1 : ℝ) ≤ β := by exact_mod_cast (by omega : 1 ≤ β)
  rcases hz with rfl | ⟨m, e', _, h2, rfl | rfl⟩
  · exact Or.inl (by positivity)
  · rcases le_or_gt e e' with he | he
    · right
      obtain ⟨d, rfl⟩ := Int.le.dest he
      exact ⟨m * (β : ℤ) ^ d, by rw [zpow_add₀ hb.ne', zpow_natCast]; push_cast; ring⟩
    · left
      have hm : (m : ℝ) ≤ (β : ℝ) ^ (s + 1) := by exact_mod_cast h2.le
      calc (m : ℝ) * (β : ℝ) ^ e' ≤ (β : ℝ) ^ (s + 1) * (β : ℝ) ^ e' :=
            mul_le_mul_of_nonneg_right hm (by positivity)
        _ = (β : ℝ) ^ s * (β : ℝ) ^ (e' + 1) := by rw [zpow_add_one₀ hb.ne']; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ hb1 he) (by positivity)
  · left
    have h1 : 0 ≤ (m : ℝ) * (β : ℝ) ^ e' := by positivity
    have h2 : 0 ≤ (β : ℝ) ^ s * (β : ℝ) ^ e := by positivity
    linarith

/-- Step 1: for `x > 0` there is `B = β^e` with `β^(t-1) B ≤ x`; a nearest number exists, and each
nearest number `y` has `|y - x| ≤ ½ B` and `y ≥ β^(t-1) B`. -/
lemma step1 {β s : ℕ} (hβ : 2 ≤ β) {x : ℝ} (hx : 0 < x) :
    ∃ B : ℝ, 0 < B ∧ (β : ℝ) ^ s * B ≤ x ∧ (∃ y, IsNearest (F β (s + 1)) x y) ∧
      ∀ y, IsNearest (F β (s + 1)) x y → |y - x| ≤ 1 / 2 * B ∧ (β : ℝ) ^ s * B ≤ y := by
  have hb : (0 : ℝ) < β := by positivity
  obtain ⟨e₀, h1, h2⟩ := exists_mem_Ico_zpow hx (by exact_mod_cast (by omega : 1 < β) : (1 : ℝ) < β)
  obtain ⟨e, rfl⟩ : ∃ e : ℤ, e₀ = s + e := ⟨e₀ - s, by ring⟩
  rw [zpow_add₀ hb.ne', zpow_natCast] at h1
  rw [zpow_add_one₀ hb.ne', zpow_add₀ hb.ne', zpow_natCast] at h2
  set B : ℝ := (β : ℝ) ^ e with hB
  have hB0 : 0 < B := by positivity
  -- the two neighbours `m B ≤ x < (m + 1) B`
  let m := ⌊x / B⌋₊
  have hm1 : (m : ℝ) * B ≤ x := by
    rw [← le_div_iff₀ hB0]; exact Nat.floor_le (by positivity)
  have hm2 : x < (m + 1) * B := by
    rw [← div_lt_iff₀ hB0]; exact Nat.lt_floor_add_one _
  have hm3 : β ^ s ≤ m := by
    apply Nat.le_floor; push_cast; rwa [le_div_iff₀ hB0]
  have hm4 : m + 1 ≤ β ^ (s + 1) := by
    have : (m : ℝ) < (β : ℝ) ^ (s + 1) := by
      refine lt_of_mul_lt_mul_right (hm1.trans_lt (h2.trans_eq ?_)) hB0.le
      ring
    exact_mod_cast this
  have ha : (β : ℝ) ^ s * B ≤ m * B :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hm3) hB0.le
  have mem1 : (m : ℝ) * B ∈ F β (s + 1) := multiple_mem hβ e m hm3 (by omega)
  have mem2 : ((m : ℝ) + 1) * B ∈ F β (s + 1) := by
    have := multiple_mem hβ e (m + 1) (by omega) hm4
    push_cast at this; exact this
  have mem0 : (β : ℝ) ^ s * B ∈ F β (s + 1) := by
    have := multiple_mem hβ e (β ^ s) le_rfl (Nat.pow_le_pow_right (by omega) (Nat.le_succ s))
    push_cast at this; exact this
  -- no number of `F` is nearer than both neighbours
  have far : ∀ z ∈ F β (s + 1), x - m * B ≤ |z - x| ∨ (m + 1) * B - x ≤ |z - x| := by
    intro z hz
    rcases cases_mem hβ e hz with h | ⟨k, rfl⟩
    · left; rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _)
    · rcases le_or_gt k (m : ℤ) with hk | hk
      · left
        have : (k : ℝ) * B ≤ m * B := mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hB0.le
        rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _)
      · right
        have hk' : ((m : ℝ) + 1) ≤ k := by exact_mod_cast hk
        have : ((m : ℝ) + 1) * B ≤ k * B := mul_le_mul_of_nonneg_right hk' hB0.le
        exact le_trans (by linarith) (le_abs_self _)
  have d1 : |(m : ℝ) * B - x| = x - m * B := by
    rw [abs_sub_comm]; exact abs_of_nonneg (by linarith)
  have d2 : |((m : ℝ) + 1) * B - x| = (m + 1) * B - x := abs_of_nonneg (by linarith)
  refine ⟨B, hB0, h1, ?_, fun y hy => ⟨?_, ?_⟩⟩
  · rcases le_total (x - m * B) ((m + 1) * B - x) with h | h
    · exact ⟨_, mem1, fun z hz => by rw [d1]; rcases far z hz with h' | h' <;> linarith⟩
    · exact ⟨_, mem2, fun z hz => by rw [d2]; rcases far z hz with h' | h' <;> linarith⟩
  · have e1 := hy.2 _ mem1
    have e2 := hy.2 _ mem2
    rw [d1] at e1; rw [d2] at e2
    linarith
  · by_contra hlt
    push Not at hlt
    have := hy.2 _ mem0
    rw [abs_sub_comm, abs_of_nonneg (by linarith), abs_sub_comm, abs_of_nonneg (by linarith)] at this
    linarith

lemma unit_eq {β s : ℕ} (hβ : 2 ≤ β) : unit β (s + 1) = 1 / 2 * ((β : ℝ) ^ s)⁻¹ := by
  have hb : (β : ℝ) ≠ 0 := by positivity
  unfold unit
  rw [show (1 : ℤ) - ((s + 1 : ℕ) : ℤ) = -(s : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]

/-- The error `½ B` divided by a number `w ≥ β^(t-1) B` is at most `u`. -/
lemma quotient_le {β s : ℕ} (hβ : 2 ≤ β) {B w d : ℝ} (hB : 0 < B) (hw : (β : ℝ) ^ s * B ≤ w)
    (hd : |d| ≤ 1 / 2 * B) : |d / w| ≤ unit β (s + 1) := by
  have hp : (0 : ℝ) < (β : ℝ) ^ s := by positivity
  have hw0 : 0 < w := lt_of_lt_of_le (by positivity) hw
  rw [unit_eq hβ, abs_div, abs_of_pos hw0, div_le_iff₀ hw0]
  calc |d| ≤ 1 / 2 * B := hd
    _ = 1 / 2 * ((β : ℝ) ^ s)⁻¹ * ((β : ℝ) ^ s * B) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hw (by positivity)

/-- Steps 2 and 3 for `x > 0`. -/
lemma pos_case {β s : ℕ} (hβ : 2 ≤ β) {x y : ℝ} (hx : 0 < x)
    (hy : IsNearest (F β (s + 1)) x y) :
    Acc (unit β (s + 1)) x y ∧ Acc (unit β (s + 1)) y x := by
  obtain ⟨B, hB, h1, -, h2⟩ := step1 (s := s) hβ hx
  obtain ⟨h3, h4⟩ := h2 y hy
  have hy0 : 0 < y := lt_of_lt_of_le (by positivity) h4
  refine ⟨⟨(y - x) / x, quotient_le hβ hB h1 h3, by field_simp; ring⟩,
    ⟨(x - y) / y, quotient_le hβ hB h4 (by rwa [abs_sub_comm]), by field_simp; ring⟩⟩

lemma Acc.neg {u z w : ℝ} (h : Acc u (-z) (-w)) : Acc u z w := by
  obtain ⟨δ, h1, h2⟩ := h
  exact ⟨δ, h1, by linarith⟩

/-- `lin.numeric.rounding.proof`: a nearest floating-point number exists; each nearest `y` is
`x (1 + δ)`, and `x = y (1 + δ')`, with `|δ|, |δ'| ≤ u`; and `0 ≤ u < 1`, so that a machine whose
results are nearest to the exact ones calculates with the accuracy `u`. -/
theorem rounding (β t : ℕ) (hβ : 2 ≤ β) (ht : 1 ≤ t) :
    (∀ x : ℝ, ∃ y, IsNearest (F β t) x y) ∧
    (∀ x y : ℝ, IsNearest (F β t) x y →
      (∃ δ : ℝ, |δ| ≤ unit β t ∧ y = x * (1 + δ)) ∧
      (∃ δ' : ℝ, |δ'| ≤ unit β t ∧ x = y * (1 + δ'))) ∧
    (0 ≤ unit β t ∧ unit β t < 1) ∧
    ∀ z w : ℝ, IsNearest (F β t) z w → Acc (unit β t) z w := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  have hu0 : 0 ≤ unit β (s + 1) := by unfold unit; positivity
  have hu1 : unit β (s + 1) < 1 := by
    rw [unit_eq hβ]
    have : ((β : ℝ) ^ s)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ β)))
    linarith
  have main : ∀ x y : ℝ, IsNearest (F β (s + 1)) x y →
      Acc (unit β (s + 1)) x y ∧ Acc (unit β (s + 1)) y x := by
    intro x y hy
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · have := pos_case hβ (by linarith : 0 < -x) hy.neg
      exact ⟨Acc.neg this.1, Acc.neg this.2⟩
    · have h := hy.2 0 (Or.inl rfl)
      have hy0 : y = 0 := by simpa using h
      subst hy0
      exact ⟨⟨0, by simpa using hu0, by ring⟩, ⟨0, by simpa using hu0, by ring⟩⟩
    · exact pos_case hβ hx hy
  refine ⟨fun x => ?_, main, ⟨hu0, hu1⟩, fun z w h => (main z w h).1⟩
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · obtain ⟨B, -, -, ⟨y, hy⟩, -⟩ := step1 (s := s) hβ (by linarith : 0 < -x)
    exact ⟨-y, by simpa using hy.neg⟩
  · exact ⟨0, Or.inl rfl, fun z _ => by simp⟩
  · obtain ⟨B, -, -, h, -⟩ := step1 (s := s) hβ hx
    exact h

end Arche.Lessons.Next.C4Numeric.Rounding
