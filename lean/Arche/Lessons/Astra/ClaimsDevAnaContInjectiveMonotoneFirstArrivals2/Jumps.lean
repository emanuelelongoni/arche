import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaContInjectiveMonotoneFirstArrivals2.Jumps

open Set

noncomputable section

private def term (x : ℝ) (q : ℚ) : ℝ :=
  if q < x then (1 / 2 : ℝ) ^ Encodable.encode q else 0

private def stairs (x : ℝ) := ∑' q, term x q

private lemma sums (x : ℝ) : Summable (term x) := by
  refine Summable.of_nonneg_of_le ?_ ?_ summable_geometric_two_encode
  · intro q; unfold term; split <;> positivity
  · intro q; unfold term; split <;> simp

private lemma increasing {x y : ℝ} (h : x ≤ y) (q : ℚ) : term x q ≤ term y q := by
  by_cases hx : (q : ℝ) < x
  · simp [term, hx, hx.trans_le h]
  · simp only [term, ite_eq_right hx]; split <;> positivity

private lemma jumps (q : ℚ) : ¬ ContinuousAt stairs (q : ℝ) := by
  intro hc
  obtain ⟨d, hd, close⟩ := Metric.continuousAt_iff.mp hc ((1 / 2 : ℝ) ^ Encodable.encode q)
    (by positivity)
  let y : ℝ := q + d / 2
  have gt : (q : ℝ) < y := by unfold y; linarith
  have e := close (x := y) (by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr gt)]; unfold y; linarith)
  have lower := ((sums y).sub (sums q)).le_tsum q
    (fun r _ => sub_nonneg.mpr (increasing gt.le r))
  rw [(sums y).tsum_sub (sums q)] at lower
  change term y q - term q q ≤ stairs y - stairs q at lower
  simp only [term, ite_eq_left gt, lt_self_iff_false, ite_false, sub_zero] at lower
  rw [Real.dist_eq] at e
  exact (lower.trans (le_abs_self _)).not_gt e

/-- Countability supplies distinct names and leaves a continuity point. A
summable staircase has a jump at every rational, including zero. -/
theorem about_the_jumps :
    (∃ f : ℝ → ℝ, Monotone f ∧ {x ∈ Ioo (0 : ℝ) 1 | ¬ ContinuousAt f x}.Infinite) ∧
    (∀ f : ℝ → ℝ, Monotone f → ∀ a b : ℝ, a < b → ∃ x ∈ Ioo a b, ContinuousAt f x) ∧
    (∀ f : ℝ → ℝ, Monotone f → ∃ name : {x : ℝ // ¬ ContinuousAt f x} → ℕ,
      Function.Injective name) ∧
    (∃ f : ℝ → ℝ, Monotone f ∧ ¬ ContinuousAt f 0 ∧ (∃ x > 0, ¬ ContinuousAt f x) ∧
      ∀ x > 0, ∃ y ∈ Ioo (0 : ℝ) x, ¬ ContinuousAt f y) := by
  have mono : Monotone stairs := fun x y h =>
    (sums x).tsum_le_tsum (increasing h) (sums y)
  have near (x : ℝ) (hx : 0 < x) : ∃ y ∈ Ioo (0 : ℝ) x, ¬ ContinuousAt stairs y := by
    obtain ⟨q, hq⟩ := exists_rat_btwn hx
    exact ⟨q, hq, jumps q⟩
  obtain ⟨x, hx, jx⟩ := near 1 one_pos
  refine ⟨⟨stairs, mono, ?_⟩, ?_, ?_, ⟨stairs, mono, by simpa using jumps 0, ⟨x, hx.1, jx⟩, near⟩⟩
  · intro finite
    obtain ⟨z, hz, least⟩ := Set.Finite.exists_minimalFor id _ finite ⟨x, hx, jx⟩
    obtain ⟨y, hy, jy⟩ := near z hz.1.1
    exact hy.2.not_ge (least (j := y) ⟨⟨hy.1, hy.2.trans hz.1.2⟩, jy⟩ hy.2.le)
  · intro f hf a b hab
    obtain ⟨y, hy, cont⟩ := (hf.countable_not_continuousAt.dense_compl ℝ).inter_open_nonempty
      (Ioo a b) isOpen_Ioo (nonempty_Ioo.mpr hab)
    exact ⟨y, hy, not_not.mp cont⟩
  · intro f hf
    have := hf.countable_not_continuousAt.to_subtype
    exact Countable.exists_injective_nat _

end

end Arche.Lessons.Astra.ClaimsDevAnaContInjectiveMonotoneFirstArrivals2.Jumps
