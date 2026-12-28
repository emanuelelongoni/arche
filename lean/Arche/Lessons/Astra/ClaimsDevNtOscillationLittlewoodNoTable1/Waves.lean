import Mathlib

/-! Waves without a constant. Instead of a long-time mean, use two samples
half a period apart. Their sum kills one wave and preserves the eventual
sign and the antiperiods of the other waves. -/

namespace Arche.Lessons.Astra.ClaimsDevNtOscillationLittlewoodNoTable1.Waves

open Real

private lemma vanish {ι : Type*} (s : Finset ι) (d : ι → ℝ) (hd : ∀ i, 0 < d i)
    (u₀ : ℝ) (f : ι → ℝ → ℝ) (hf : ∀ i, Function.Antiperiodic (f i) (d i))
    (hs : ∀ u ≥ u₀, 0 ≤ ∑ i ∈ s, f i u) : ∀ u, ∑ i ∈ s, f i u = 0 := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty => simp
  | @insert j s hj ih =>
    let g (i : ι) (u : ℝ) := f i u + f i (u + d j)
    have hg (i : ι) : Function.Antiperiodic (g i) (d i) := by
      intro u
      unfold g
      rw [add_right_comm u (d i) (d j), hf i, hf i]
      abel
    let H (u : ℝ) := ∑ i ∈ insert j s, f i u
    have e (u : ℝ) : H u + H (u + d j) = ∑ i ∈ s, g i u := by
      unfold H g
      rw [Finset.sum_insert hj, Finset.sum_insert hj, hf j, Finset.sum_add_distrib]
      abel
    have pos (u : ℝ) (hu : u₀ ≤ u) : 0 ≤ ∑ i ∈ s, g i u := by
      rw [← e]
      exact add_nonneg (hs u hu) (hs _ (hu.trans (le_add_of_nonneg_right (hd j).le)))
    have anti : Function.Antiperiodic H (d j) := by
      intro u
      have eq := (e u).trans (ih g hg pos u)
      exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans eq)
    intro u
    obtain ⟨v, hv, eq⟩ := anti.periodic_two_mul.exists_mem_Ico (mul_pos zero_lt_two (hd j)) u u₀
    have h : 0 ≤ H (v + d j) := hs _ (hv.1.trans (le_add_of_nonneg_right (hd j).le))
    rw [anti v] at h
    exact eq.trans (le_antisymm (neg_nonneg.mp h) (hs v hv.1))

/-- A finite sum of cosine waves of positive frequencies that is eventually
nonnegative vanishes at every real argument. -/
theorem certificate {ι : Type*} [Fintype ι] (a γ φ : ι → ℝ) (hγ : ∀ i, 0 < γ i)
    (h : ∃ u₀ : ℝ, ∀ u ≥ u₀, 0 ≤ ∑ i, a i * cos (γ i * u - φ i)) :
    ∀ u : ℝ, ∑ i, a i * cos (γ i * u - φ i) = 0 := by
  obtain ⟨u₀, hs⟩ := h
  refine vanish Finset.univ (fun i => π / γ i) (fun i => div_pos pi_pos (hγ i)) u₀
    (fun i u => a i * cos (γ i * u - φ i)) ?_ hs
  intro i u
  change a i * cos (γ i * (u + π / γ i) - φ i) = -(a i * cos (γ i * u - φ i))
  rw [mul_add, mul_div_cancel₀ _ (hγ i).ne', add_sub_right_comm, cos_add_pi, mul_neg]

end Arche.Lessons.Astra.ClaimsDevNtOscillationLittlewoodNoTable1.Waves
