import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Arche.Developments.OverTheEdge.Claim5

open Filter Finset Topology

/-!
Certificate for the claim `m5` of `dev.ana.series.blocks.over-the-edge`, the second proof that the
sum of all `1/n` has no value.
-/

/-- `1 + 1/2 + ... + 1/n`. -/
noncomputable def all (n : ℕ) : ℝ := ∑ i ∈ range n, 1 / ((i : ℝ) + 1)

/-- The first `n` terms of `1/2 + 1/4 + 1/6 + ...`. -/
noncomputable def evens (n : ℕ) : ℝ := ∑ i ∈ range n, 1 / (2 * (i : ℝ) + 2)

/-- The first `n` terms of `1 + 1/3 + 1/5 + ...`. -/
noncomputable def odds (n : ℕ) : ℝ := ∑ i ∈ range n, 1 / (2 * (i : ℝ) + 1)

/-- The terms with even denominators are the halves of all the terms. -/
theorem evens_eq (n : ℕ) : evens n = all n / 2 := by
  unfold evens all
  rw [sum_div]
  refine sum_congr rfl fun i _ => ?_
  field_simp

/-- The first `2n` terms are the first `n` of each kind. -/
theorem odds_add_evens (n : ℕ) : odds n + evens n = all (2 * n) := by
  induction n with
  | zero => simp [odds, evens, all]
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring]
    unfold odds evens all at *
    simp only [sum_range_succ]
    rw [← ih]
    push_cast
    ring

/-- The comparison term by term, with the first pair kept apart. -/
theorem gap (n : ℕ) : evens (n + 1) + 1 / 2 ≤ odds (n + 1) := by
  unfold evens odds
  rw [sum_range_succ' _ n, sum_range_succ' _ n]
  have h : ∑ i ∈ range n, 1 / (2 * ((i + 1 : ℕ) : ℝ) + 2) ≤
      ∑ i ∈ range n, 1 / (2 * ((i + 1 : ℕ) : ℝ) + 1) :=
    sum_le_sum fun i _ => one_div_le_one_div_of_le (by positivity) (by linarith)
  norm_num at h ⊢
  linarith

/-- The claim `m5`. -/
theorem certificate :
    -- if `1 + 1/2 + 1/3 + ...` had the value `S`, both halves would have the value `S/2`
    (∀ S : ℝ, Tendsto all atTop (𝓝 S) →
      Tendsto evens atTop (𝓝 (S / 2)) ∧ Tendsto odds atTop (𝓝 (S / 2))) ∧
    -- this rests on two identities that hold for every `n`
    (∀ n, evens n = all n / 2 ∧ odds n = all (2 * n) - all n / 2) ∧
    -- term by term the odd denominators give more, and the first pair alone gives 1/2 more
    ((∀ i : ℕ, 1 / (2 * (i : ℝ) + 2) < 1 / (2 * (i : ℝ) + 1)) ∧
      ∀ n, 1 ≤ n → evens n + 1 / 2 ≤ odds n) ∧
    -- so values of the two sums would differ by at least 1/2
    (∀ E O : ℝ, Tendsto evens atTop (𝓝 E) → Tendsto odds atTop (𝓝 O) → E + 1 / 2 ≤ O) ∧
    -- hence there is no value `S`
    ¬ ∃ S : ℝ, Tendsto all atTop (𝓝 S) := by
  have ident (n : ℕ) : evens n = all n / 2 ∧ odds n = all (2 * n) - all n / 2 :=
    ⟨evens_eq n, by linarith [evens_eq n, odds_add_evens n]⟩
  have halves (S : ℝ) (h : Tendsto all atTop (𝓝 S)) :
      Tendsto evens atTop (𝓝 (S / 2)) ∧ Tendsto odds atTop (𝓝 (S / 2)) := by
    have he : Tendsto evens atTop (𝓝 (S / 2)) :=
      (h.div_const 2).congr fun n => (evens_eq n).symm
    refine ⟨he, ?_⟩
    have h2 : Tendsto (fun n => all (2 * n)) atTop (𝓝 S) :=
      h.comp (tendsto_id.const_mul_atTop' (by norm_num : 0 < 2))
    have h3 := h2.sub (h.div_const 2)
    rw [sub_half] at h3
    exact h3.congr fun n => (ident n).2.symm
  have more (n : ℕ) (hn : 1 ≤ n) : evens n + 1 / 2 ≤ odds n := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact gap k
  have limits (E O : ℝ) (hE : Tendsto evens atTop (𝓝 E)) (hO : Tendsto odds atTop (𝓝 O)) :
      E + 1 / 2 ≤ O :=
    le_of_tendsto_of_tendsto (hE.add_const _) hO ((eventually_ge_atTop 1).mono more)
  refine ⟨halves, ident, ⟨fun i => ?_, more⟩, limits, ?_⟩
  · exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  · rintro ⟨S, h⟩
    have := limits _ _ (halves S h).1 (halves S h).2
    linarith

end Arche.Developments.OverTheEdge.Claim5
