import Mathlib

open Finset MeasureTheory

namespace Arche.Lessons.Astra.ClaimsDevProbEvidencePValueSevenInAThousand2.Plans

abbrev Tosses := ℕ → Bool

def tails (x : Tosses) (n : ℕ) := (range n).filter fun i => x i = false
def heads (x : Tosses) (n : ℕ) := (range n).filter fun i => x i ≠ false

lemma total (x : Tosses) (n : ℕ) : (tails x n).card + (heads x n).card = n := by
  simpa [tails,heads] using card_filter_add_card_filter_not (s := range n) (fun i => x i = false)

/-- Nine heads have appeared while the third tail has not yet occurred. -/
def beforeThird (x : Tosses) := ∃ n, 9 ≤ (heads x n).card ∧ (tails x n).card < 3

theorem stopping (x : Tosses) : beforeThird x ↔ (tails x 11).card ≤ 2 := by
  have t := total x 11
  constructor
  · rintro ⟨n,h,q⟩
    rcases le_total n 11 with hn|hn
    · have h' : (heads x n).card ≤ (heads x 11).card :=
        card_le_card (filter_subset_filter _ (range_mono hn))
      omega
    · have h' : (tails x 11).card ≤ (tails x n).card :=
        card_le_card (filter_subset_filter _ (range_mono hn))
      omega
  · intro h
    exact ⟨11, by omega, by omega⟩

def good (n k : ℕ) := (range n).powerset.filter fun s => s.card ≤ k

lemma count (n k : ℕ) : (good n k).card = ∑ i ∈ range (k+1), n.choose i := by
  have eq : good n k = (range (k+1)).biUnion fun i => (range n).powersetCard i := by
    ext s
    simp [good, and_comm]
  rw [eq,card_biUnion ((range n).pairwise_disjoint_powersetCard.set_pairwise _)]
  simp

def Fair (P : Measure Tosses) : Prop :=
  ∀ n : ℕ, ∀ s ⊆ range n, P.real {x | tails x n = s} = 1 / 2^n

lemma prefixMass (P : Measure Tosses) [IsProbabilityMeasure P] (hP : Fair P) (n k : ℕ) :
    P.real {x | (tails x n).card ≤ k} = (good n k).card / (2:ℝ)^n := by
  let f (s : Finset ℕ) := {x : Tosses | tails x n = s}
  have eq : {x : Tosses | (tails x n).card ≤ k} = ⋃ s ∈ good n k, f s := by
    ext x
    have h : tails x n ⊆ range n := filter_subset _ _
    simp [good,f,h]
  have hd : Set.PairwiseDisjoint (↑(good n k)) f := by
    intro i _ j _ hij
    exact Set.disjoint_left.mpr fun _ hi hj => hij (Eq.trans (Eq.symm hi) hj)
  have hm (s) (_ : s ∈ good n k) : MeasurableSet (f s) := by
    have E : f s = ⋂ i : ℕ, {x : Tosses | i ∈ tails x n ↔ i ∈ s} := by
      ext x
      simp only [f, Set.mem_ofPred_eq, Set.mem_iInter, Finset.ext_iff]
    rw [E]
    apply MeasurableSet.iInter
    intro i
    by_cases h : i ∈ s <;> by_cases q : i < n <;> simp [tails,h,q] <;> measurability
  rw [eq,measureReal_biUnion_finset hd hm]
  have he (s) (hs : s ∈ good n k) : P.real (f s) = 1 / 2^n :=
    hP n s (mem_powerset.mp (mem_filter.mp hs).1)
  rw [sum_congr rfl he,sum_const]
  simp [div_eq_mul_inv]

theorem same_tosses_two_plans (P : Measure Tosses) [IsProbabilityMeasure P] (hP : Fair P) :
    (∀ x, beforeThird x ↔ (tails x 11).card ≤ 2) ∧
    (good 12 3).card = 299 ∧ (good 11 2).card = 67 ∧
    P.real {x | 9 ≤ (heads x 12).card} = 299 / 4096 ∧
    P.real {x | beforeThird x} = 67 / 2048 := by
  have fixed : {x : Tosses | 9 ≤ (heads x 12).card} = {x | (tails x 12).card ≤ 3} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    have := total x 12
    omega
  have a : (good 12 3).card = 299 := by rw [count]; decide
  have b : (good 11 2).card = 67 := by rw [count]; decide
  refine ⟨stopping,a,b,?_,?_⟩
  · rw [fixed,prefixMass P hP,a]
    norm_num
  · simp_rw [stopping]
    rw [prefixMass P hP,b]
    norm_num

end Arche.Lessons.Astra.ClaimsDevProbEvidencePValueSevenInAThousand2.Plans
