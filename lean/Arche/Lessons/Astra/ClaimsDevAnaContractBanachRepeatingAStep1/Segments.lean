import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaContractBanachRepeatingAStep1.Segments

open Set

theorem certificate (f : ℝ → ℝ) (hf : ContinuousOn f (Icc 0 1))
    (self : MapsTo f (Icc 0 1) (Icc 0 1)) :
    (∃ x ∈ Icc (0 : ℝ) 1, f x = x) ∧
    ∀ (n : ℕ) (t m b : ℕ → ℝ) (q : ℝ), t 0 = 0 → t n = 1 →
      (∀ i < n, t i < t (i+1)) →
      (∀ i < n, ∀ x ∈ Icc (t i) (t (i+1)), f x = m i * x + b i) →
      IsGreatest ((fun i => |m i|) '' Iio n) q →
      IsLeast {r : ℝ | ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
        |f x - f y| ≤ r * |x - y|} q := by
  constructor
  · have clo := (self (left_mem_Icc.mpr (show (0:ℝ) ≤ 1 from zero_le_one))).1
    have chi := (self (right_mem_Icc.mpr (show (0:ℝ) ≤ 1 from zero_le_one))).2
    obtain ⟨x, hx, he⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1 from zero_le_one)
      (continuousOn_id.sub hf) (show (0:ℝ) ∈ Icc (0 - f 0) (1 - f 1) from
        ⟨sub_nonpos.mpr clo, sub_nonneg.mpr chi⟩)
    exact ⟨x, hx, (sub_eq_zero.mp he).symm⟩
  intro n t m b q ht0 htn inc aff maxq
  have piece (i : ℕ) (hi : i < n) (x y : ℝ)
      (hx : x ∈ Icc (t i) (t (i+1))) (hy : y ∈ Icc (t i) (t (i+1))) :
      |f x - f y| = |m i| * |x-y| := by
    rw [aff i hi x hx, aff i hi y hy, add_sub_add_right_eq_sub, ← mul_sub, abs_mul]
  have ordered (k : ℕ) (hk : k ≤ n) (x y : ℝ) (hx : 0 ≤ x) (xy : x ≤ y)
      (hy : y ≤ t k) : |f x - f y| ≤ q * |x-y| := by
    induction k generalizing x y with
    | zero =>
      rw [ht0] at hy
      have : x = y := le_antisymm xy (hy.trans hx)
      simp [this]
    | succ i ih =>
      have hi : i < n := hk
      have seg (u : ℝ) (hu : t i ≤ u) (uy : u ≤ y) : |f u - f y| ≤ q * |u-y| := by
        rw [piece i hi u y ⟨hu, uy.trans hy⟩ ⟨hu.trans uy, hy⟩]
        exact mul_le_mul_of_nonneg_right (maxq.2 ⟨i, hi, rfl⟩) (abs_nonneg _)
      rcases le_total y (t i) with h | h
      · exact ih hi.le x y hx xy h
      rcases le_total (t i) x with g | g
      · exact seg x g xy
      calc
        _ ≤ |f x - f (t i)| + |f (t i) - f y| := abs_sub_le _ _ _
        _ ≤ q * |x - t i| + q * |t i - y| :=
          add_le_add (ih hi.le x (t i) hx g le_rfl) (seg (t i) le_rfl h)
        _ = _ := by
          rw [abs_of_nonpos (sub_nonpos.mpr g), abs_of_nonpos (sub_nonpos.mpr h),
            abs_of_nonpos (sub_nonpos.mpr xy)]
          ring
  constructor
  · intro x hx y hy
    rcases le_total x y with h | h
    · exact ordered n le_rfl x y hx.1 h (htn.symm ▸ hy.2)
    · rw [abs_sub_comm, abs_sub_comm x y]
      exact ordered n le_rfl y x hy.1 h (htn.symm ▸ hx.2)
  · intro r hr
    obtain ⟨i, hi, rfl⟩ := maxq.1
    change i < n at hi
    have mono : MonotoneOn t (Iic n) := by
      intro j hj k hk jk
      change k ≤ n at hk
      induction k, jk using Nat.le_induction with
      | base => exact le_rfl
      | succ k _ ih => exact (ih (by omega)).trans (inc k hk).le
    have h := inc i hi
    have l : 0 ≤ t i := ht0 ▸ mono (Nat.zero_le n) hi.le (Nat.zero_le i)
    have u : t (i+1) ≤ 1 := htn ▸ mono hi (mem_Iic.mpr le_rfl) hi
    have bd := hr (t i) ⟨l, h.le.trans u⟩ (t (i+1)) ⟨l.trans h.le, u⟩
    rw [piece i hi _ _ ⟨le_rfl, h.le⟩ ⟨h.le, le_rfl⟩] at bd
    exact le_of_mul_le_mul_right bd (abs_pos.mpr (sub_ne_zero.mpr h.ne))

end Arche.Lessons.Astra.ClaimsDevAnaContractBanachRepeatingAStep1.Segments
