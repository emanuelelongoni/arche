import Arche.Lessons.MeasureTheory.CantorSet

open Set Filter MeasureTheory Topology
open Arche.Lessons.MeasureTheory.CantorSet

namespace Arche.Lessons.Astra.AnaLengthAnalysis3.Dust

/-- Split the next ternary digit of x/2 between two sequences. -/
private theorem sums (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 2) :
    ∃ a b : Digits, x = value a + value b := by
  let T := Icc (0 : ℝ) 2
  have step (y : T) : ∃ a b : Bool, ∃ z : T,
      3 * (y : ℝ) = (if a then 2 else 0) + (if b then 2 else 0) + z := by
    obtain ⟨y, hy, hy'⟩ := y
    by_cases h : 3*y ≤ 2
    · exact ⟨false, false, ⟨3*y, by constructor <;> linarith⟩, by simp⟩
    by_cases h' : 3*y ≤ 4
    · exact ⟨true, false, ⟨3*y-2, by constructor <;> linarith⟩, by simp⟩
    exact ⟨true, true, ⟨3*y-4, by constructor <;> linarith⟩, by simp; ring⟩
  choose p q next hs using step
  let y : ℕ → T := Nat.rec ⟨x, hx⟩ (fun _ z => next z)
  let a := fun n => p (y n)
  let b := fun n => q (y n)
  have e (n : ℕ) : x = left a n + left b n + (y n).val * r n := by
    induction n with
    | zero => simp [left, y, r]
    | succ n ih =>
      rw [nextLeft, nextLeft, ih, shrink n]
      unfold term a b
      change _ = _ + (next (y n)).val * _
      linear_combination r (n+1) * hs (y n)
  refine ⟨a, b, dist_le_zero.mp (ge_of_tendsto
    (show Tendsto (fun n => 2 * r n) atTop (𝓝 0) by simpa using vanish.const_mul 2)
    (Eventually.of_forall fun n => ?_))⟩
  have va := inside a n
  have vb := inside b n
  simp only [cell, mem_Icc] at va vb
  rw [Real.dist_eq, abs_le]
  have low := mul_nonneg (y n).property.1 (rp n).le
  have high := mul_le_mul_of_nonneg_right (y n).property.2 (rp n).le
  constructor <;> linarith [e n]

private theorem reflect (b : Digits) : value (fun i => !(b i)) = 1 - value b := by
  let a : Digits := fun i => !(b i)
  have e (n : ℕ) : left a n + left b n + r n = 1 := by
    induction n with
    | zero => simp [left, r]
    | succ n ih =>
      rw [nextLeft, nextLeft]
      rw [shrink n] at ih
      cases h : b n <;> simp [term, a, h] <;> linarith
  change value a = _
  refine dist_le_zero.mp (ge_of_tendsto vanish (Eventually.of_forall fun n => ?_))
  have va := inside a n
  have vb := inside b n
  simp only [cell, mem_Icc] at va vb
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith [e n]

theorem two_dusts :
    (∀ x ∈ Icc (0 : ℝ) 2, ∃ c ∈ range value, ∃ d ∈ range value, x = c + d) ∧
    (∀ y ∈ Icc (-1 : ℝ) 1, ∃ c ∈ range value, ∃ d ∈ range value, y = c - d) ∧
    MeasurableSet (range value) ∧ volume (range value) = 0 ∧
    {y | ∃ c ∈ range value, ∃ d ∈ range value, y = c - d} ∈ 𝓝 (0 : ℝ) := by
  have diff (y : ℝ) (hy : y ∈ Icc (-1 : ℝ) 1) :
      ∃ c ∈ range value, ∃ d ∈ range value, y = c - d := by
    obtain ⟨a, b, h⟩ := sums (y+1) (by constructor <;> linarith [hy.1,hy.2])
    exact ⟨_, mem_range_self a, _, mem_range_self (fun i => !(b i)),
      by rw [reflect]; linarith⟩
  refine ⟨?_, diff, cantor.2.2.1.isClosed.measurableSet, cantor.2.1,
    mem_of_superset (Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))
      (fun y hy => diff y hy)⟩
  intro x hx
  obtain ⟨a, b, h⟩ := sums x hx
  exact ⟨_, mem_range_self a, _, mem_range_self b, h⟩

end Arche.Lessons.Astra.AnaLengthAnalysis3.Dust
