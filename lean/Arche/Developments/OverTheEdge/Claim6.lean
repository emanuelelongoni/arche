import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace Arche.Developments.OverTheEdge.Claim6

open Filter Finset Topology

/-!
Certificate for the claim `m6` of `dev.ana.series.blocks.over-the-edge`, the section "Under a sum
that is known". A sequence is numbered from 0 here.
-/

/-- The sum of the terms of `a` has the value `s`: the partial sums converge to `s`. -/
def HasValue (a : ℕ → ℝ) (s : ℝ) : Prop :=
  Tendsto (fun n => ∑ i ∈ range n, a i) atTop (𝓝 s)

/-- Terms that are not negative and lie under those of a sum with the value `B` have a sum with a
value, at most `B`. -/
theorem under {c b : ℕ → ℝ} {B : ℝ} (h0 : ∀ n, 0 ≤ c n) (hc : ∀ n, c n ≤ b n)
    (hb : HasValue b B) : ∃ s, HasValue c s ∧ s ≤ B := by
  have mb : Monotone fun n => ∑ i ∈ range n, b i := monotone_nat_of_le_succ fun n => by
    rw [sum_range_succ]
    linarith [h0 n, hc n]
  have bound (n : ℕ) : ∑ i ∈ range n, c i ≤ B :=
    (sum_le_sum fun i _ => hc i).trans (mb.ge_of_tendsto hb n)
  have mc : Monotone fun n => ∑ i ∈ range n, c i := monotone_nat_of_le_succ fun n => by
    rw [sum_range_succ]
    linarith [h0 n]
  have hs := tendsto_atTop_ciSup mc ⟨B, by rintro _ ⟨n, rfl⟩; exact bound n⟩
  exact ⟨_, hs, le_of_tendsto hs (Eventually.of_forall bound)⟩

/-- If two sequences differ at finitely many places only and the sum of the first has a value, so
has the sum of the second. -/
theorem change {a a' : ℕ → ℝ} (hf : {n | a n ≠ a' n}.Finite) (h : ∃ s, HasValue a s) :
    ∃ s, HasValue a' s := by
  obtain ⟨s, hs⟩ := h
  obtain ⟨N, hN⟩ := hf.bddAbove
  have eq (n : ℕ) (hn : N + 1 ≤ n) : a n = a' n := by
    by_contra hne
    have := hN hne
    omega
  refine ⟨s + (∑ i ∈ range (N + 1), a' i - ∑ i ∈ range (N + 1), a i),
    (Tendsto.add_const _ hs).congr' ?_⟩
  filter_upwards [eventually_ge_atTop (N + 1)] with n hn
  rw [← sum_range_add_sum_Ico a hn, ← sum_range_add_sum_Ico a' hn,
    sum_congr rfl fun i hi => eq i (mem_Ico.1 hi).1]
  ring

/-- The claim `m6`. -/
theorem certificate :
    -- the sums of the positive terms and of the sizes of the negative ones have values, each at
    -- most the known one, and their difference is the value of the sum with its signs
    (∀ (a b : ℕ → ℝ) (B : ℝ), (∀ n, |a n| ≤ b n) → HasValue b B →
      ∃ P M : ℝ, HasValue (fun n => max (a n) 0) P ∧ HasValue (fun n => max (-a n) 0) M ∧
        P ≤ B ∧ M ≤ B ∧ HasValue a (P - M)) ∧
    -- a change of finitely many terms does not matter
    (∀ a a' : ℕ → ℝ, {n | a n ≠ a' n}.Finite →
      ((∃ s, HasValue a s) ↔ ∃ s, HasValue a' s)) ∧
    -- nor does it matter if the first `N` terms are left out
    (∀ (a : ℕ → ℝ) (N : ℕ), (∃ s, HasValue a s) ↔ ∃ s, HasValue (fun n => a (N + n)) s) := by
  refine ⟨fun a b B hab hb => ?_, fun a a' hf => ⟨change hf, change ?_⟩, fun a N => ⟨?_, ?_⟩⟩
  · obtain ⟨P, hP, hPB⟩ := under (c := fun n => max (a n) 0) (fun n => le_max_right _ _)
      (fun n => max_le ((le_abs_self _).trans (hab n)) ((abs_nonneg _).trans (hab n))) hb
    obtain ⟨M, hM, hMB⟩ := under (c := fun n => max (-a n) 0) (fun n => le_max_right _ _)
      (fun n => max_le ((neg_le_abs _).trans (hab n)) ((abs_nonneg _).trans (hab n))) hb
    refine ⟨P, M, hP, hM, hPB, hMB, (Tendsto.sub hP hM).congr fun n => ?_⟩
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rcases le_total 0 (a i) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
    · rw [max_eq_right h, max_eq_left (by linarith), zero_sub, neg_neg]
  · simpa only [ne_comm] using hf
  · rintro ⟨s, hs⟩
    refine ⟨s - ∑ i ∈ range N, a i,
      ((hs.comp (tendsto_add_atTop_nat N)).sub_const _).congr fun n => ?_⟩
    simp only [Function.comp_apply]
    rw [add_comm n N, sum_range_add, add_sub_cancel_left]
  · rintro ⟨s, hs⟩
    refine ⟨∑ i ∈ range N, a i + s, (tendsto_add_atTop_iff_nat N).1 ?_⟩
    refine (Tendsto.const_add _ hs).congr fun n => ?_
    rw [add_comm n N, sum_range_add]

end Arche.Developments.OverTheEdge.Claim6
