import Arche.Lessons.Permutations.AverageNumberOfCycles

namespace Arche.Lessons.Astra.PermutationsGrpPermutations3.Statistics

open Equiv Equiv.Perm Finset Function
open Arche.Lessons.Permutations.AverageNumberOfCycles

abbrev S (n : ℕ) := Perm (Fin n)

def shape : Fin 5 → Multiset ℕ := ![0, {2}, {2, 2}, {3}, {4}]
def representative : Fin 5 → S 4 :=
  ![1, swap 0 1, swap 0 1 * swap 2 3, [0, 1, 2].formPerm, [0, 1, 2, 3].formPerm]
def multiplicity : Fin 5 → ℕ := ![1, 6, 3, 8, 6]
def rowCycles : Fin 5 → Fin 4 → ℕ :=
  ![![4, 0, 0, 0], ![2, 1, 0, 0], ![0, 2, 0, 0], ![1, 0, 1, 0], ![0, 0, 0, 1]]
def rowTotal : Fin 5 → ℕ := ![4, 3, 2, 2, 1]

def shapeCount (m : Multiset ℕ) : ℕ :=
  (univ.filter fun p : S 4 => p.cycleType = m).card

def cycleTally (n k : ℕ) : ℕ :=
  (univ.filter fun p : S n => cycleCount p = k).card

def fixedTally (k : ℕ) : ℕ :=
  (univ.filter fun p : S 4 => cyclesOfLength p 1 = k).card

def totalAt (k : ℕ) : ℕ := ∑ p : S 4, cyclesOfLength p k
def totalCycles (n : ℕ) : ℕ := ∑ p : S n, cycleCount p

def S4Table : Prop :=
    (∀ p : S 4, ∃ r : Fin 5, p.cycleType = shape r) ∧
    ∀ r : Fin 5,
      (representative r).cycleType = shape r ∧ shapeCount (shape r) = multiplicity r ∧
      ∀ p : S 4, p.cycleType = shape r →
        (∀ k : Fin 4, cyclesOfLength p (k.val + 1) = rowCycles r k) ∧
        cycleCount p = rowTotal r

theorem s4_table : S4Table := by
  unfold S4Table
  constructor
  · decide +kernel
  · decide +kernel

def TotalsByLength : Prop :=
    totalAt 1 = 24 ∧ totalAt 2 = 12 ∧ totalAt 3 = 8 ∧ totalAt 4 = 6 ∧
    ∀ k : ℕ, 1 ≤ k → k ≤ 4 → totalAt k = (4 : ℕ).factorial / k

theorem totals_by_length : TotalsByLength := by
  unfold TotalsByLength
  have byLength4 (k : ℕ) (h1 : 1 ≤ k) (h4 : k ≤ 4) : k * totalAt k = 24 := by
    simpa [totalAt, Fintype.card_fin, Nat.factorial] using
      (byLength (α := Fin 4) h1 (by simpa using h4))
  have h1 := byLength4 1 (by decide) (by decide)
  have h2 := byLength4 2 (by decide) (by decide)
  have h3 := byLength4 3 (by decide) (by decide)
  have h4 := byLength4 4 (by decide) (by decide)
  refine ⟨by omega, by omega, by omega, by omega, fun k hlo hhi => ?_⟩
  interval_cases k <;> norm_num [Nat.factorial] <;> omega

def ByNumberOfCycles : Prop :=
    (∀ p : S 4, cycleCount p ∈ [1, 2, 3, 4]) ∧
    cycleTally 4 4 = 1 ∧ cycleTally 4 3 = 6 ∧ cycleTally 4 2 = 11 ∧ cycleTally 4 1 = 6 ∧
    fixedTally 0 = 9 ∧ fixedTally 1 = 8 ∧ fixedTally 2 = 6 ∧
    fixedTally 3 = 0 ∧ fixedTally 4 = 1

theorem by_number_of_cycles : ByNumberOfCycles := by
  unfold ByNumberOfCycles
  decide +kernel

private theorem toHarmonic (n : ℕ) :
    (totalCycles n : ℚ) = (n.factorial : ℚ) * harmonic n := by
  simpa only [totalCycles, Nat.cast_sum, Fintype.card_fin] using (allCycles (α := Fin n))

def TotalsAndAverages : Prop :=
    (Fintype.card (S 4) = 24) ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ 4 →
      totalAt k = ∑ r : Fin 5, multiplicity r *
          (if h : k - 1 < 4 then rowCycles r ⟨k - 1, h⟩ else 0)) ∧
    totalCycles 4 = 50 ∧
    totalCycles 4 = totalAt 1 + totalAt 2 + totalAt 3 + totalAt 4 ∧
    totalCycles 4 = ∑ r : Fin 5, multiplicity r * rowTotal r ∧
    totalCycles 4 = ∑ k : Fin 4, cycleTally 4 (k.val + 1) * (k.val + 1) ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ 4 → (totalAt k : ℚ) / Fintype.card (S 4) = 1 / k) ∧
    (totalCycles 4 : ℚ) / Fintype.card (S 4) = 25 / 12 ∧
    25 / 12 = harmonic 4

theorem totals_and_averages : TotalsAndAverages := by
  unfold TotalsAndAverages
  have hcard : Fintype.card (S 4) = 24 := by rw [Fintype.card_perm, Fintype.card_fin]; decide
  have hh : harmonic 4 = (25 / 12 : ℚ) := by
    norm_num [harmonic, Finset.sum_range_succ]
  have hcycles := toHarmonic 4
  rw [hh] at hcycles
  norm_num at hcycles
  have hc : totalCycles 4 = 50 := by exact_mod_cast hcycles
  obtain ⟨h1, h2, h3, h4, _⟩ := totals_by_length
  obtain ⟨_, hn4, hn3, hn2, hn1, _⟩ := by_number_of_cycles
  refine ⟨hcard, ?_, hc, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hlo hhi
    interval_cases k
    · rw [h1]; decide +kernel
    · rw [h2]; decide +kernel
    · rw [h3]; decide +kernel
    · rw [h4]; decide +kernel
  · rw [hc]
    decide +kernel
  · simp [Fin.sum_univ_succ, hc, hn1, hn2, hn3, hn4]
  · intro k hlo hhi
    interval_cases k <;> norm_num [hcard, h1, h2, h3, h4]
  · norm_num [hcard, hc]
  · exact hh.symm

def PointCounts : Prop :=
    (∀ a : Fin 4, ∀ k : ℕ, 1 ≤ k → k ≤ 4 →
      (univ.filter fun p : S 4 => minimalPeriod p a = k).card = 6) ∧
    (univ.filter fun p : S 4 => p 0 = 0).card = 6 ∧
    ∀ k : ℕ, 1 ≤ k → k ≤ 4 →
      (∑ a : Fin 4, (univ.filter fun p : S 4 => minimalPeriod p a = k).card) =
        24 ∧ k * totalAt k = 24

theorem point_counts : PointCounts := by
  unfold PointCounts
  have hp (a : Fin 4) (k : ℕ) (hlo : 1 ≤ k) (hhi : k ≤ 4) :
      (univ.filter fun p : S 4 => minimalPeriod p a = k).card = 6 := by
    simpa [Nat.factorial] using (Arche.Lessons.Permutations.CycleOfAPoint.uniformLength a hlo (by simpa using hhi))
  refine ⟨hp, ?_, fun k hlo hhi => ⟨?_, ?_⟩⟩
  · simpa only [minimalPeriod_eq_one_iff_isFixedPt, IsFixedPt] using hp 0 1 le_rfl (by decide)
  · simp_rw [fun a : Fin 4 => hp a k hlo hhi]
    simp
  · simpa [totalAt, Nat.factorial] using (countThePointsInCyclesOfLengthK (α := Fin 4) (by decide)).1
      k hlo (by simpa using hhi)

theorem never_one_moved (n : ℕ) (hn : 1 ≤ n) (p : S n) :
    cyclesOfLength p 1 ≠ n - 1 := by
  intro he
  have hfix : cyclesOfLength p 1 = p.supportFinsetᶜ.card := by
    unfold cyclesOfLength
    simp only [ite_true]
    congr 1
    ext x
    simp [mem_supportFinset_iff]
  rw [hfix, Finset.card_compl, Fintype.card_fin] at he
  have hle : p.supportFinset.card ≤ n := by simpa using Finset.card_le_univ p.supportFinset
  have hne : p ≠ 1 := by
    intro hp
    simp [hp] at he
    omega
  have htwo := two_le_card_supportFinset_of_ne_one hne
  omega

theorem average_not_attained (p : S 4) : (cycleCount p : ℚ) ≠ 25 / 12 := by
  intro he
  have hd := congrArg Rat.den he
  norm_num at hd

def SmallestCases : Prop :=
    (∀ p : S 1, p = 1 ∧ cycleCount p = 1) ∧
    (∀ p : S 2, (p = 1 ∧ cycleCount p = 2) ∨ (p = swap 0 1 ∧ cycleCount p = 1)) ∧
    (∀ p : S 3, (p = 1 ∧ cycleCount p = 3) ∨
      (p.cycleType = {2} ∧ cycleCount p = 2) ∨
      (p.cycleType = {3} ∧ cycleCount p = 1)) ∧
    cycleTally 1 1 = 1 ∧ cycleTally 2 2 = 1 ∧ cycleTally 2 1 = 1 ∧
    cycleTally 3 3 = 1 ∧ cycleTally 3 2 = 3 ∧ cycleTally 3 1 = 2 ∧
    totalCycles 1 = 1 ∧ totalCycles 2 = 3 ∧ totalCycles 3 = 11 ∧
    ∀ n : ℕ, 1 ≤ n → n ≤ 3 → (totalCycles n : ℚ) = (n.factorial : ℚ) * harmonic n

theorem smallest_cases : SmallestCases := by
  unfold SmallestCases
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, fun n _ _ => toHarmonic n⟩

theorem example_claims :
    S4Table ∧ TotalsByLength ∧ TotalsAndAverages ∧ ByNumberOfCycles ∧
    PointCounts ∧ SmallestCases ∧
    (∀ n : ℕ, 1 ≤ n → ∀ p : S n, cyclesOfLength p 1 ≠ n - 1) ∧
    (∀ p : S 4, (cycleCount p : ℚ) ≠ 25 / 12) :=
  ⟨s4_table, totals_by_length, totals_and_averages, by_number_of_cycles,
    point_counts, smallest_cases, never_one_moved, average_not_attained⟩

end Arche.Lessons.Astra.PermutationsGrpPermutations3.Statistics
