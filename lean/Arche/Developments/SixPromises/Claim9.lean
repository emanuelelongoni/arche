import Arche.Developments.SixPromises.Basic
import Arche.Lessons.RealLine.Subsequences

set_option autoImplicit false

namespace Arche.Developments.SixPromises.Claim9

/-!
Certificate for the claim `m9` of `dev.ana.line.equivalent-forms.six-promises`, stated in the margin
note "In other spaces they part". On the line `Settles` and `Lim` are the notions with `ε` of
`Basic`; in the plane, with its usual distance, convergence is Mathlib's.
-/

open Filter Topology

/-- The claim `m9`. -/
theorem certificate :
    -- on the real line every sequence that settles converges
    (∀ x : ℕ → ℝ, Settles x → ∃ s, Lim x s) ∧
    -- from 1, 2, 3, … no convergent sequence can be selected
    (¬ ∃ i : ℕ → ℕ, StrictMono i ∧ ∃ s : ℝ, Lim (fun k => ((i k : ℝ) + 1)) s) ∧
    -- in the plane every sequence in a bounded set has a convergent subsequence
    (∀ B : Set (EuclideanSpace ℝ (Fin 2)), Bornology.IsBounded B →
      ∀ x : ℕ → EuclideanSpace ℝ (Fin 2), (∀ n, x n ∈ B) →
        ∃ i : ℕ → ℕ, StrictMono i ∧ ∃ s, Tendsto (x ∘ i) atTop (𝓝 s)) := by
  refine ⟨fun x hx => ?_, ?_, fun B hB x hx => ?_⟩
  · obtain ⟨s, hs⟩ := (Arche.Lessons.RealLine.Subsequences.criterion x).2 hx
    refine ⟨s, fun e he => ?_⟩
    simpa only [Real.dist_eq] using Metric.tendsto_atTop.1 hs e he
  · rintro ⟨i, hi, s, hs⟩
    obtain ⟨N, hN⟩ := hs (1 / 2) (by norm_num)
    have p := abs_lt.1 (hN N le_rfl)
    have q := abs_lt.1 (hN (N + 1) N.le_succ)
    have apart : (i N : ℝ) + 1 ≤ i (N + 1) := by exact_mod_cast hi N.lt_succ_self
    linarith
  · obtain ⟨s, -, i, hi, hs⟩ := tendsto_subseq_of_bounded hB hx
    exact ⟨i, hi, s, hs⟩

end Arche.Developments.SixPromises.Claim9
