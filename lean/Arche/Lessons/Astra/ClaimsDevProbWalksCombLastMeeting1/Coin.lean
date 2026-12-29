import Arche.Developments.CoinsAndDebts.Claim6

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal

namespace Arche.Lessons.Astra.ClaimsDevProbWalksCombLastMeeting1.Coin

open Arche.Developments.CoinsAndDebts.Claim6 (FairThrows pattern never)

variable {Ω : Type*}

/-- The first head is at toss `n + 1`, with toss indices starting at zero. -/
def firstHead (X : ℕ → Ω → Bool) (n : ℕ) : Set Ω :=
  {ω | (∀ i < n, X i ω = false) ∧ X n ω = true}

private theorem firstHead_pattern (X : ℕ → Ω → Bool) (n : ℕ) :
    firstHead X n = {ω | ∀ i < n + 1, X i ω = decide (i = n)} := by
  ext ω
  simp only [firstHead, Set.mem_ofPred_eq, Nat.lt_succ_iff_lt_or_eq]
  constructor
  · rintro ⟨before, head⟩ i (hi | rfl)
    · simpa [hi.ne] using before i hi
    · simpa using head
  · intro toss
    exact ⟨fun i hi => by simpa [hi.ne] using toss i (.inl hi), by simpa using toss n (.inr rfl)⟩

variable [MeasurableSpace Ω]

private theorem firstHead_measurable {P : Measure Ω} {X : ℕ → Ω → Bool}
    (h : FairThrows P X) (n : ℕ) : MeasurableSet (firstHead X n) := by
  have events : firstHead X n = (⋂ i ∈ Finset.range n, X i ⁻¹' {false}) ∩ X n ⁻¹' {true} := by
    ext ω
    simp [firstHead]
  rw [events]
  exact (Finset.measurableSet_biInter _ fun i _ =>
    h.measurable i (measurableSet_singleton _)).inter (h.measurable n (measurableSet_singleton _))

/-- The case with no heads has probability zero. On the first-head event at toss
`n + 1` the payout is exactly `2 ^ (n + 1)`. -/
theorem certificate {P : Measure Ω} {X : ℕ → Ω → Bool} (h : FairThrows P X)
    (payout : Ω → ℝ≥0∞)
    (pays : ∀ ω n, ω ∈ firstHead X n → payout ω = 2 ^ (n + 1)) :
    (∀ᵐ ω ∂P, ∃ n, ω ∈ firstHead X n ∧ payout ω = 2 ^ (n + 1) ∧ payout ω < ∞) ∧
    (∫⁻ ω, payout ω ∂P) = ∞ := by
  have first : ∀ᵐ ω ∂P, ∃ n, ω ∈ firstHead X n := by
    filter_upwards [compl_mem_ae_iff.mpr (never h)] with ω hω
    have ex : ∃ n, X n ω = true := by simpa using hω
    refine ⟨Nat.find ex, ?_, Nat.find_spec ex⟩
    exact fun i hi => by simpa using Nat.find_min ex hi
  refine ⟨first.mono ?_, ?_⟩
  · rintro ω ⟨n, hn⟩
    exact ⟨n, hn, pays ω n hn, by rw [pays ω n hn]; simp⟩
  have expand : ∀ᵐ ω ∂P, payout ω =
      ∑' n, (firstHead X n).indicator (fun _ => (2 : ℝ≥0∞) ^ (n + 1)) ω := by
    filter_upwards [first] with ω hω
    obtain ⟨n, hn⟩ := hω
    rw [tsum_eq_single n, Set.indicator_of_mem hn, pays ω n hn]
    intro m hmn
    apply Set.indicator_of_notMem
    intro hm
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · exact Bool.noConfusion (hm.2.symm.trans (hn.1 m hlt))
    · exact Bool.noConfusion (hn.2.symm.trans (hm.1 n hgt))
  rw [lintegral_congr_ae expand, lintegral_tsum fun n =>
    (measurable_const.indicator (firstHead_measurable h n)).aemeasurable]
  have term (n : ℕ) :
      (∫⁻ ω, (firstHead X n).indicator (fun _ => (2 : ℝ≥0∞) ^ (n + 1)) ω ∂P) = 1 := by
    rw [lintegral_indicator_const (firstHead_measurable h n), firstHead_pattern,
      pattern h (fun i => decide (i = n)) (n + 1), one_div, ENNReal.mul_inv_cancel]
    · simp
    · simp
  simp only [term]
  exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero

end Arche.Lessons.Astra.ClaimsDevProbWalksCombLastMeeting1.Coin
