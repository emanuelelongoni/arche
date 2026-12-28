import Arche.Lessons.Shor.FactorFromOrder
import Arche.Lessons.Shor.PeriodFinding

/-!
# Splitting fifteen

The example `ana.quantum.eg-fifteen`. Orders are those of units of `ZMod 15`, computed by checking
the defining property for every unit (`orderOf_eq_ord`). The measurement uses the model of
`PeriodFinding.lean`: the function `f x = 7 ^ x` with values in the units modulo `15`, `N = 256`,
and the probability `prob` of an outcome.
-/

open Finset Real

namespace Arche.Lessons.Shor.Fifteen

open FactorFromOrder PeriodFinding Shared

/-- The unit `7` modulo `15`. -/
def seven : (ZMod 15)ˣ := ⟨7, 13, by decide, by decide⟩

/-- *The order.* The powers of `7` modulo `15` are `7, 4, 13, 1`, so `r = 4`. -/
theorem order_seven : ((seven ^ 1 : (ZMod 15)ˣ) : ZMod 15) = 7 ∧ ((seven ^ 2 : (ZMod 15)ˣ) : ZMod 15) = 4 ∧
    ((seven ^ 3 : (ZMod 15)ˣ) : ZMod 15) = 13 ∧ ((seven ^ 4 : (ZMod 15)ˣ) : ZMod 15) = 1 ∧
    orderOf seven = 4 := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨by decide, ?_⟩
  decide

/-- *The factors.* `7² ≡ 4`, which is neither `1` nor `-1`, and `gcd(3, 15) = 3`, `gcd(5, 15) = 5`. -/
theorem factors : (7 ^ 2 : ZMod 15) = 4 ∧ (4 : ZMod 15) ≠ 1 ∧ (4 : ZMod 15) ≠ -1 ∧
    Int.gcd (7 ^ (4 / 2) - 1) 15 = 3 ∧ Nat.gcd (4 - 1) 15 = 3 ∧ Nat.gcd (4 + 1) 15 = 5 := by
  decide

/-- A computable order for units modulo `15`. -/
def ord (u : (ZMod 15)ˣ) : ℕ := if u = 1 then 1 else if u ^ 2 = 1 then 2 else 4

lemma orderOf_eq_ord (u : (ZMod 15)ˣ) : orderOf u = ord u := by
  rw [orderOf_eq_iff]
  · revert u; decide
  · revert u; unfold ord; decide

/-- *Good and bad numbers.* The numbers in `{1, …, 15}` prime to `15` are
`1, 2, 4, 7, 8, 11, 13, 14`; `1` has the odd order `1`, `14 ≡ -1` has the order `2` with
`14 ^ 1 ≡ -1`, and the six others satisfy the condition: `2, 7, 8, 13` have the order `4` and the
square `4`, and `4, 11` have the order `2` and are not `-1`. So the probability is `6/8 ≥ 1/2`. -/
theorem good_bad :
    (range 16).filter (fun a => 1 ≤ a ∧ Nat.Coprime a 15) = {1, 2, 4, 7, 8, 11, 13, 14} ∧
    Fintype.card (ZMod 15)ˣ = 8 ∧
    #(univ.filter fun u : (ZMod 15)ˣ => Good u) = 6 ∧
    (∀ u : (ZMod 15)ˣ, ¬ Good u ↔ ((u : ZMod 15) = 1 ∨ (u : ZMod 15) = 14)) ∧
    (∀ u : (ZMod 15)ˣ, ((u : ZMod 15) = 2 ∨ (u : ZMod 15) = 7 ∨ (u : ZMod 15) = 8 ∨
      (u : ZMod 15) = 13) → orderOf u = 4 ∧ ((u ^ 2 : (ZMod 15)ˣ) : ZMod 15) = 4) ∧
    (∀ u : (ZMod 15)ˣ, ((u : ZMod 15) = 4 ∨ (u : ZMod 15) = 11) → orderOf u = 2 ∧ u ≠ -1) ∧
    (6 / 8 : ℚ) ≥ 1 / 2 := by
  have hgood : ∀ u : (ZMod 15)ˣ, Good u ↔ (Even (ord u) ∧ u ^ (ord u / 2) ≠ -1) := by
    intro u; unfold Good; rw [orderOf_eq_ord]
  refine ⟨by decide, by rw [ZMod.card_units_eq_totient]; decide, ?_, ?_, ?_, ?_, by norm_num⟩
  · rw [filter_congr (fun u _ => hgood u)]; decide
  · intro u; rw [hgood]; revert u; decide
  · intro u; rw [orderOf_eq_ord]; revert u; decide
  · intro u; rw [orderOf_eq_ord]; revert u; decide

/-! ### The measurement -/

/-- The function `f x = 7 ^ x` modulo `15`. -/
noncomputable def f (x : ℤ) : (ZMod 15)ˣ := seven ^ x

lemma f_period (x x' : ℤ) : f x = f x' ↔ x ≡ x' [ZMOD (4 : ℕ)] := by
  unfold f; rw [zpow_eq_zpow_iff_modEq, order_seven.2.2.2.2]

lemma K_64 (b : ℕ) (hb : b < 4) : K 256 4 b = 64 := by
  rw [K_eq 256 4 b hb]; interval_cases b <;> rfl

/-- `∑_{j < 64} e^{2πi·4jy/256}` is `64` if `64 ∣ y`, and `0` otherwise. -/
lemma inner_sum (y : ℕ) :
    ∑ j ∈ range 64, ex ((j : ℝ) * (4 : ℕ) * y / (256 : ℕ)) = if 64 ∣ y then 64 else 0 := by
  have hrw : ∀ j : ℕ, ex ((j : ℝ) * (4 : ℕ) * y / (256 : ℕ)) = ex (j * (y / 64)) := by
    intro j; congr 1; push_cast; ring
  simp_rw [hrw]
  split_ifs with h
  · obtain ⟨k, rfl⟩ := h
    have : ∀ j : ℕ, ex (j * (((64 * k : ℕ) : ℝ) / 64)) = 1 := by
      intro j
      rw [show (j : ℝ) * (((64 * k : ℕ) : ℝ) / 64) = ((j * k : ℕ) : ℤ) by push_cast; ring]
      exact ex_int _
    rw [sum_congr rfl fun j _ => this j]; simp
  · -- `z = e^{2πiy/64} ≠ 1` and `z ^ 64 = 1`
    have hz : ex (y / 64) ≠ 1 := by
      intro h1
      have := norm_ex_sub_one ((y : ℝ) / 64)
      rw [h1, sub_self, norm_zero] at this
      have hs : sin (π * (y / 64)) = 0 := abs_eq_zero.mp (by linarith)
      obtain ⟨m, hm⟩ := sin_eq_zero_iff.mp hs
      have : (y : ℝ) = 64 * m := by
        have := pi_pos
        field_simp at hm; nlinarith
      apply h
      have hy : (y : ℤ) = 64 * m := by exact_mod_cast this
      exact Int.natCast_dvd_natCast.mp ⟨m, hy⟩
    simp_rw [ex_nat_mul]
    rw [geom_sum_eq hz, ← ex_nat_mul,
      show ((64 : ℕ) : ℝ) * (y / 64) = ((y : ℤ) : ℝ) by push_cast; ring, ex_int]
    simp

/-- The outcome `y` has the probability `1/4` if `y` is one of `0, 64, 128, 192`, and `0`
otherwise. -/
theorem prob_eq (y : Fin 256) : prob 256 f y = if 64 ∣ (y : ℕ) then 1 / 4 else 0 := by
  rw [step1 256 4 (by norm_num) (by norm_num) f f_period y]
  rw [sum_congr rfl fun b hb => by rw [K_64 b (mem_range.mp hb)]]
  simp_rw [inner_sum]
  split_ifs <;> norm_num

/-- *The measurement.* `N = 256 ≥ 15²`; the outcome is one of `0, 64, 128, 192`, each with the
probability `1/4`; `64/256 = 1/4` and `192/256 = 3/4` have the denominator `4`, `0` and `128/256 = 1/2`
do not; so the probability of success is `1/2 = φ(4)/4`. -/
theorem measurement :
    15 ^ 2 ≤ 256 ∧
    (∀ y : Fin 256, prob 256 f y = if (y : ℕ) ∈ ({0, 64, 128, 192} : Finset ℕ) then 1 / 4 else 0) ∧
    ((64 : ℚ) / 256 = 1 / 4 ∧ ((64 : ℚ) / 256).den = 4) ∧
    ((192 : ℚ) / 256 = 3 / 4 ∧ ((192 : ℚ) / 256).den = 4) ∧
    ((0 : ℚ) / 256).den = 1 ∧ ((128 : ℚ) / 256 = 1 / 2 ∧ ((128 : ℚ) / 256).den = 2) ∧
    prob 256 f 64 + prob 256 f 192 = 1 / 2 ∧ (Nat.totient 4 : ℝ) / 4 = 1 / 2 := by
  refine ⟨by norm_num, fun y => ?_, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    by norm_num, ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · rw [prob_eq]
    congr 1
    apply propext
    have := y.2
    simp only [mem_insert, mem_singleton]
    omega
  · rw [prob_eq, prob_eq]; norm_num
  · rw [show Nat.totient 4 = 2 by decide]; norm_num

/-- `ana.quantum.eg-fifteen`: the order, the factors, the good and bad numbers, and the
measurement. -/
theorem certificate :
    (((seven ^ 1 : (ZMod 15)ˣ) : ZMod 15) = 7 ∧ ((seven ^ 2 : (ZMod 15)ˣ) : ZMod 15) = 4 ∧
    ((seven ^ 3 : (ZMod 15)ˣ) : ZMod 15) = 13 ∧ ((seven ^ 4 : (ZMod 15)ˣ) : ZMod 15) = 1 ∧
    orderOf seven = 4) ∧
    ((7 ^ 2 : ZMod 15) = 4 ∧ (4 : ZMod 15) ≠ 1 ∧ (4 : ZMod 15) ≠ -1 ∧
    Int.gcd (7 ^ (4 / 2) - 1) 15 = 3 ∧ Nat.gcd (4 - 1) 15 = 3 ∧ Nat.gcd (4 + 1) 15 = 5) ∧
    ((range 16).filter (fun a => 1 ≤ a ∧ Nat.Coprime a 15) = {1, 2, 4, 7, 8, 11, 13, 14} ∧
    Fintype.card (ZMod 15)ˣ = 8 ∧
    #(univ.filter fun u : (ZMod 15)ˣ => Good u) = 6 ∧
    (∀ u : (ZMod 15)ˣ, ¬ Good u ↔ ((u : ZMod 15) = 1 ∨ (u : ZMod 15) = 14)) ∧
    (∀ u : (ZMod 15)ˣ, ((u : ZMod 15) = 2 ∨ (u : ZMod 15) = 7 ∨ (u : ZMod 15) = 8 ∨
      (u : ZMod 15) = 13) → orderOf u = 4 ∧ ((u ^ 2 : (ZMod 15)ˣ) : ZMod 15) = 4) ∧
    (∀ u : (ZMod 15)ˣ, ((u : ZMod 15) = 4 ∨ (u : ZMod 15) = 11) → orderOf u = 2 ∧ u ≠ -1) ∧
    (6 / 8 : ℚ) ≥ 1 / 2) ∧
    (15 ^ 2 ≤ 256 ∧
    (∀ y : Fin 256, prob 256 f y = if (y : ℕ) ∈ ({0, 64, 128, 192} : Finset ℕ) then 1 / 4 else 0) ∧
    ((64 : ℚ) / 256 = 1 / 4 ∧ ((64 : ℚ) / 256).den = 4) ∧
    ((192 : ℚ) / 256 = 3 / 4 ∧ ((192 : ℚ) / 256).den = 4) ∧
    ((0 : ℚ) / 256).den = 1 ∧ ((128 : ℚ) / 256 = 1 / 2 ∧ ((128 : ℚ) / 256).den = 2) ∧
    prob 256 f 64 + prob 256 f 192 = 1 / 2 ∧ (Nat.totient 4 : ℝ) / 4 = 1 / 2) :=
  ⟨order_seven, factors, good_bad, measurement⟩


end Arche.Lessons.Shor.Fifteen
