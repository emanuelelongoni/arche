import Arche.Lessons.Next.N14Return.Times
import Arche.Lessons.IntervalAndLattices.Correspondence
import Arche.Lessons.Additive.Roth

/-! Return after `n` and after `2n` steps, from Roth's theorem. -/

open MeasureTheory Filter Finset
namespace Arche.Lessons.Next.N14Return.Twice
open IntervalAndLattices.Correspondence

/-- Step 1. A set with positive upper density contains `a, a + n, a + 2n`. -/
lemma step1 (S : Set ℕ) (hS : 0 < ud S) : ∃ a n, 1 ≤ n ∧ a ∈ S ∧ a+n ∈ S ∧ a+2*n ∈ S := by
  classical
  obtain ⟨δ, h0, h2⟩ : ∃ δ : ℝ, 0 < δ ∧ 2*δ < ud S := ⟨ud S/4, by linarith, by linarith⟩
  obtain ⟨N₁, roth⟩ := Additive.Roth.roth δ h0
  obtain ⟨N₂, large⟩ := exists_nat_ge (1/δ)
  -- a large `N` for which `S` has at least `2 δ N` members below `N`
  obtain ⟨N, hN, dense⟩ := frequently_atTop.mp (frequently_lt_of_lt_limsup (cobdd S) h2) (N₁+N₂+1)
  have pos : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  rw [freq, lt_div_iff₀ pos] at dense
  -- at most the member `0` is lost when one passes to `1, …, N`
  have lost : #{i ∈ range N | i ∈ S} ≤ #{i ∈ Icc 1 N | i ∈ S}+1 := by
    have : ({i ∈ range N | i ∈ S} : Finset ℕ) ⊆ insert 0 {i ∈ Icc 1 N | i ∈ S} := by
      intro i hi
      simp only [mem_filter, mem_range, mem_insert, mem_Icc] at hi ⊢
      by_cases z : i = 0
      · exact Or.inl z
      · exact Or.inr ⟨⟨by omega, by omega⟩, hi.2⟩
    exact (card_le_card this).trans (card_insert_le _ _)
  have lost : (#{i ∈ range N | i ∈ S}:ℝ) ≤ #{i ∈ Icc 1 N | i ∈ S}+1 := by exact_mod_cast lost
  have big : 1 ≤ δ*N := by
    have : (N₂:ℝ) ≤ N := by exact_mod_cast (show N₂ ≤ N by omega)
    have := (div_le_iff₀ h0).mp (large.trans this)
    linarith
  obtain ⟨x, d, hd, h1, h2, h3⟩ := roth N (by omega) _ (filter_subset (· ∈ S) _) (by linarith)
  exact ⟨x, d, hd, (mem_filter.mp h1).2, (mem_filter.mp h2).2, (mem_filter.mp h3).2⟩

/-- Step 2, for spaces in the lowest universe: the equivalence of the correspondence principle. -/
lemma step2 : Recurrence 2 := by
  refine (cert.2 2 (by norm_num)).mp fun S hS => ?_
  obtain ⟨a, n, hn, h0, h1, h2⟩ := step1 S hS
  refine ⟨a, n, hn, fun j hj => ?_⟩
  interval_cases j
  · simpa using h0
  · simpa using h1
  · exact h2

/-- `ana.recurrence.twice.proof`. If `T` preserves `μ` with `μ(X) = 1` and `μ(A) > 0`, then
`μ(A ∩ T^{-n}(A) ∩ T^{-2n}(A)) > 0` for some `n ≥ 1`. -/
theorem twice {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X}
    (hT : MeasurePreserving T μ μ) {A : Set X} (mA : MeasurableSet A) (pos : 0 < μ A) :
    ∃ n ≥ 1, 0 < μ (A ∩ T^[n] ⁻¹' A ∩ T^[2*n] ⁻¹' A) := by
  -- the sequences of the visits carry the system to one in the lowest universe
  obtain ⟨ν, pr, inv, pc, pre⟩ := Times.coded hT mA
  have e0 : Times.code T A ⁻¹' Times.one = A := pre 0
  have p : 0 < ν Times.one := by
    rwa [← pc.measure_preimage Times.measurableSet_one.nullMeasurableSet, e0]
  obtain ⟨n, hn, h⟩ := step2 _ _ Times.shift ν Times.one pr inv Times.measurableSet_one p
  refine ⟨n, hn, ?_⟩
  have e : meet Times.shift Times.one (fun j : Fin (2+1) => j*n) =
      Times.one ∩ Times.shift^[n] ⁻¹' Times.one ∩ Times.shift^[2*n] ⁻¹' Times.one := by
    ext x
    simp [meet, Fin.forall_fin_succ, and_assoc]
  have m (k) : MeasurableSet (Times.shift^[k] ⁻¹' Times.one) :=
    (Times.measurable_shift.iterate k) Times.measurableSet_one
  rwa [e, ← pc.measure_preimage
    ((Times.measurableSet_one.inter (m n)).inter (m (2*n))).nullMeasurableSet, Set.preimage_inter,
    Set.preimage_inter, e0, pre n, pre (2*n)] at h

end Arche.Lessons.Next.N14Return.Twice
