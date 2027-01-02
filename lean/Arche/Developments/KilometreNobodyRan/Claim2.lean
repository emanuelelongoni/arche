import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.KilometreNobodyRan.Claim2

/-!
Certificate for the claim `m2` of `dev.ana.cont.universal-chord.kilometre-nobody-ran`, stated in
"Three kilometres" and under "Any race".
-/

open Set

/-- The account: `n` steps with the sum `n m`. One of them is `m`, or one is larger and one is
smaller. Continuity is not used. -/
theorem account {n : ℕ} (hn : 1 ≤ n) {m : ℝ} {T : ℝ → ℝ} (total : T n - T 0 = n * m) :
    (∃ j < n, T (j + 1) - T j = m) ∨
      ((∃ i < n, m < T (i + 1) - T i) ∧ ∃ j < n, T (j + 1) - T j < m) := by
  have sum : ∑ j ∈ Finset.range n, (T (j + 1) - T j) = ∑ _j ∈ Finset.range n, m := by
    have := Finset.sum_range_sub (fun j : ℕ => T j) n
    push_cast at this
    rw [this, total]
    simp
  have ne : (Finset.range n).Nonempty := ⟨0, Finset.mem_range.2 hn⟩
  by_cases h : ∃ j < n, T (j + 1) - T j = m
  · exact .inl h
  push Not at h
  refine .inr ⟨?_, ?_⟩
  · by_contra! c
    exact (Finset.sum_lt_sum_of_nonempty ne fun j hj =>
      (c j (Finset.mem_range.1 hj)).lt_of_ne (h j (Finset.mem_range.1 hj))).ne sum
  · by_contra! c
    exact (Finset.sum_lt_sum_of_nonempty ne fun j hj =>
      (c j (Finset.mem_range.1 hj)).lt_of_ne (h j (Finset.mem_range.1 hj)).symm).ne sum.symm

/-- The claim `m2`. -/
theorem certificate (n : ℕ) (hn : 1 ≤ n) (m : ℝ) (T : ℝ → ℝ) (hT : ContinuousOn T (Icc 0 n))
    (total : T n - T 0 = n * m) :
    (∃ x ∈ Icc (0 : ℝ) (n - 1), T (x + 1) - T x = m) ∧
    ((∃ j < n, T (j + 1) - T j = m) ∨
      ((∃ i < n, m < T (i + 1) - T i) ∧ ∃ j < n, T (j + 1) - T j < m)) := by
  have acc := account hn total
  refine ⟨?_, acc⟩
  have mem {j : ℕ} (hj : j < n) : (j : ℝ) ∈ Icc (0 : ℝ) (n - 1) := by
    have : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
    exact ⟨j.cast_nonneg, by linarith⟩
  rcases acc with ⟨j, hj, e⟩ | ⟨⟨i, hi, up⟩, ⟨j, hj, lo⟩⟩
  · exact ⟨j, mem hj, e⟩
  -- the slide
  have cw : ContinuousOn (fun x => T (x + 1) - T x) (Icc 0 (n - 1)) := by
    refine (hT.comp (by fun_prop) fun x hx => ?_).sub (hT.mono (Icc_subset_Icc le_rfl (by linarith)))
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have sub : uIcc (j : ℝ) i ⊆ Icc 0 (n - 1) := uIcc_subset_Icc (mem hj) (mem hi)
  obtain ⟨x, hx, e⟩ := intermediate_value_uIcc (cw.mono sub) (mem_uIcc.2 (.inl ⟨lo.le, up.le⟩))
  exact ⟨x, sub hx, e⟩

end Arche.Developments.KilometreNobodyRan.Claim2
