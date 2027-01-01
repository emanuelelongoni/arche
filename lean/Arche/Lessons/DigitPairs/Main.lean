import Arche.Lessons.DigitPairs.Digits
import Arche.Lessons.DigitPairs.Limit
import Arche.Lessons.DigitPairs.Volume

/-!
# Pairs of digits: the hexagon beats the square

The claim `two-digits` of the inquiry on extensions of modules: the share `7/12` for large bases, and
the example in base four.
-/

namespace Arche.Lessons.DigitPairs.Main

open Arche.Lessons.DigitPairs.Defs Set Filter Topology

/-- **The hexagon.** If `S b` consists of exactly one element of each class modulo `b`,
one for which `x² + xy + y²` is smallest, whichever is taken if there are several, the shares of the
pairs without a carry tend to `7/12`. -/
theorem hexagon (S : ℕ → Set (ℤ × ℤ)) (hS : ∀ b, 1 ≤ b → IsHexagonal b (S b)) :
    Tendsto (fun b => share (S b)) atTop (𝓝 (7 / 12)) := by
  rw [← Volume.volume_pairs]
  exact Limit.share_tendsto S hS

/-- Families as in `hexagon` exist. -/
theorem exists_family : ∃ S : ℕ → Set (ℤ × ℤ), ∀ b, 1 ≤ b → IsHexagonal b (S b) := by
  choose! S hS using Limit.exists_hexagonal
  exact ⟨S, hS⟩

/-- In base `b` the share of `X` is the number of pairs without a carry divided by `b⁴`. -/
theorem share_eq_div (b : ℕ) (X : Set (ℤ × ℤ)) (hX : IsReps (multiples₂ b) X) :
    share X = ((noCarry X).ncard : ℝ) / (b : ℝ) ^ 4 := by
  rw [share, Limit.ncard_reps hX, Limit.index_multiples₂]
  push_cast
  ring

/-- The best shares lie between `0` and `1`, so that their lower limit in `ℝ` is the usual one. -/
theorem best_mem (b : ℕ) (hb : 1 ≤ b) : best (multiples₂ b) ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨X, hX, he⟩ := (Digits.best_isGreatest b hb).1
  obtain ⟨hf, -⟩ := Digits.ncard_two b hb hX
  rw [he, share]
  refine ⟨by positivity, div_le_one_of_le₀ ?_ (by positivity)⟩
  have h : (noCarry X).ncard ≤ (X ×ˢ X).ncard :=
    ncard_le_ncard (fun _ h => ⟨h.1, h.2.1⟩) (hf.prod hf)
  rw [ncard_prod, ← sq] at h
  exact_mod_cast h

/-- For large `b` the best share for pairs of digits is not smaller than about `7/12`. -/
theorem eventually_lt_best (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ b : ℕ in atTop, 7 / 12 - ε < best (multiples₂ b) := by
  obtain ⟨S, hS⟩ := exists_family
  filter_upwards [(hexagon S hS).eventually (lt_mem_nhds (sub_lt_self _ hε)),
    eventually_ge_atTop 1] with b h1 hb
  exact h1.trans_le (Digits.share_le_best b hb (hS b hb).1)

/-- The lower limit of the best shares for pairs of digits is at least `7/12`. -/
theorem le_liminf_best :
    7 / 12 ≤ liminf (fun b : ℕ => best (multiples₂ b)) atTop := by
  obtain ⟨S, hS⟩ := exists_family
  have h := hexagon S hS
  have hbd : IsBoundedUnder (· ≤ ·) atTop (fun b : ℕ => best (multiples₂ b)) :=
    ⟨1, eventually_map.2 ((eventually_ge_atTop 1).mono fun b hb => (best_mem b hb).2)⟩
  rw [← h.liminf_eq]
  exact liminf_le_liminf
    ((eventually_ge_atTop 1).mono fun b hb => Digits.share_le_best b hb (hS b hb).1)
    h.isBoundedUnder_ge hbd.isCoboundedUnder_ge

/-- The best digits in both coordinates give about `9/16` for large `b`. -/
theorem tendsto_best_sq :
    Tendsto (fun b : ℕ => best (multiples b) ^ 2) atTop (𝓝 (9 / 16)) := by
  have key : Tendsto (fun b : ℕ => ((b ^ 2 / 4 : ℕ) : ℝ) / (b : ℝ) ^ 2) atTop (𝓝 (1 / 4)) := by
    have h0 : Tendsto (fun b : ℕ => 1 / 4 - 1 / ((b : ℝ))) atTop (𝓝 (1 / 4)) := by
      simpa using tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h0 tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with b hb
      have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
      have h1 : b ^ 2 ≤ 4 * (b ^ 2 / 4) + 3 := by omega
      have h2 : (b : ℝ) ^ 2 ≤ 4 * ((b ^ 2 / 4 : ℕ) : ℝ) + 3 := by exact_mod_cast h1
      rw [le_div_iff₀ (by positivity)]
      have h3 : (1 / 4 - 1 / (b : ℝ)) * (b : ℝ) ^ 2 = (b : ℝ) ^ 2 / 4 - b := by
        field_simp
      rw [h3]
      linarith
    · filter_upwards [eventually_ge_atTop 1] with b hb
      have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
      have h1 : 4 * (b ^ 2 / 4) ≤ b ^ 2 := by omega
      have h2 : 4 * ((b ^ 2 / 4 : ℕ) : ℝ) ≤ (b : ℝ) ^ 2 := by exact_mod_cast h1
      rw [div_le_iff₀ (by positivity)]
      linarith
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub key |>.pow 2
  norm_num at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with b hb
  rw [Digits.best_one b hb]

/-- **The conjecture fails.** For large `b` the best share for pairs of digits is at least about
`7/12`, while the best digits in both coordinates give about `9/16`. So the best shares do not tend
to `9/16`, pairs do better than the best digits in both coordinates for all large `b`, and also for
`b = 4`. -/
theorem conjecture_fails :
    (∀ ε > 0, ∀ᶠ b : ℕ in atTop, 7 / 12 - ε < best (multiples₂ b)) ∧
    Tendsto (fun b : ℕ => best (multiples b) ^ 2) atTop (𝓝 (9 / 16)) ∧
    ¬ Tendsto (fun b : ℕ => best (multiples₂ b)) atTop (𝓝 (9 / 16)) ∧
    (∀ᶠ b : ℕ in atTop, best (multiples b) ^ 2 < best (multiples₂ b)) ∧
    best (multiples 4) ^ 2 < best (multiples₂ 4) := by
  have h1 := eventually_lt_best (1 / 96) (by norm_num)
  refine ⟨eventually_lt_best, tendsto_best_sq, fun h => ?_, ?_, Digits.two_four⟩
  · have h2 := h.eventually (gt_mem_nhds (show (9 / 16 : ℝ) < 7 / 12 - 1 / 96 by norm_num))
    obtain ⟨b, hb1, hb2⟩ := (h1.and h2).exists
    exact lt_asymm hb1 hb2
  · filter_upwards [h1, tendsto_best_sq.eventually
      (gt_mem_nhds (show (9 / 16 : ℝ) < 7 / 12 - 1 / 96 by norm_num))] with b hb1 hb2
    exact hb2.trans hb1

/-- **The claim `two-digits`.** In this order:

* for `b ≥ 1` the shares of the choices `X` of pairs of digits are the numbers of pairs without a
  carry divided by `b⁴`, and they have a largest value, `best (multiples₂ b)`;
* in base four the points with coordinates from `-1` to `2` are a choice with `144` such pairs, and
  with `(2, -1)`, `(-1, 2)` replaced by `(-2, -1)`, `(-1, -2)` they are a choice with `150`;
* the choices of points of smallest `x² + xy + y²` exist, and for each family of them the shares
  tend to `7/12`;
* the lower limit of the largest values is at least `7/12`, and this is more than `9/16`;
* the parts of `conjecture_fails` about the best digits in both coordinates. -/
theorem two_digits :
    (∀ b : ℕ, 1 ≤ b →
      (∀ X, IsReps (multiples₂ b) X → share X = ((noCarry X).ncard : ℝ) / (b : ℝ) ^ 4) ∧
      IsGreatest {c | ∃ X, IsReps (multiples₂ b) X ∧ c = share X} (best (multiples₂ b))) ∧
    (IsReps (multiples₂ 4) (({-1, 0, 1, 2} : Set ℤ) ×ˢ ({-1, 0, 1, 2} : Set ℤ)) ∧
      (noCarry (({-1, 0, 1, 2} : Set ℤ) ×ˢ ({-1, 0, 1, 2} : Set ℤ))).ncard = 144) ∧
    (IsReps (multiples₂ 4) ((({-1, 0, 1, 2} : Set ℤ) ×ˢ ({-1, 0, 1, 2} : Set ℤ)) \
        {(2, -1), (-1, 2)} ∪ {(-2, -1), (-1, -2)}) ∧
      (noCarry ((({-1, 0, 1, 2} : Set ℤ) ×ˢ ({-1, 0, 1, 2} : Set ℤ)) \
        {(2, -1), (-1, 2)} ∪ {(-2, -1), (-1, -2)})).ncard = 150) ∧
    (∃ S : ℕ → Set (ℤ × ℤ), ∀ b, 1 ≤ b → IsHexagonal b (S b)) ∧
    (∀ S : ℕ → Set (ℤ × ℤ), (∀ b, 1 ≤ b → IsHexagonal b (S b)) →
      Tendsto (fun b => share (S b)) atTop (𝓝 (7 / 12))) ∧
    7 / 12 ≤ liminf (fun b : ℕ => best (multiples₂ b)) atTop ∧
    (9 / 16 : ℝ) < 7 / 12 ∧
    Tendsto (fun b : ℕ => best (multiples b) ^ 2) atTop (𝓝 (9 / 16)) ∧
    ¬ Tendsto (fun b : ℕ => best (multiples₂ b)) atTop (𝓝 (9 / 16)) ∧
    (∀ᶠ b : ℕ in atTop, best (multiples b) ^ 2 < best (multiples₂ b)) ∧
    best (multiples 4) ^ 2 < best (multiples₂ 4) := by
  have h4 := Digits.base_four
  simp only [Digits.B, Digits.A, Finset.coe_union, Finset.coe_sdiff, Finset.coe_product,
    Finset.coe_insert, Finset.coe_singleton] at h4
  exact ⟨fun b hb => ⟨share_eq_div b, Digits.best_isGreatest b hb⟩, ⟨h4.1, h4.2.1⟩, h4.2.2,
    exists_family, hexagon, le_liminf_best, by norm_num, conjecture_fails.2⟩

end Arche.Lessons.DigitPairs.Main
