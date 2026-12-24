import Mathlib
import Arche.Lessons.Cosets.CentreAndCentralisers
import Arche.Lessons.Cosets.QuotientByCentre
import Arche.Lessons.Cosets.Statements.CentralQuotientNotPrime

namespace Arche.Lessons.Cosets.Statements.CommutingProbability

open Arche.Lessons.Cosets.CentreAndCentralisers (centraliserWholeExactlyForCentralPoint centraliserStrictlyBetweenForNoncentralPoint)
open Arche.Lessons.Cosets.QuotientByCentre (centreIndexNotPrimeByCyclicQuotient noncommutativeCentreIndexAtLeastFourWhenFinite CommutingPairs centrePairsByFirstCoordinate centreSumOfPointwiseBounds centreCommutingPairsBoundAndEquality)
open Arche.Lessons.Cosets.Statements.CentralQuotientNotPrime (cyclicQuotientByCentreByPowerProducts)

open Subgroup
open scoped BigOperators Classical

variable {G : Type*} [Group G]

private theorem indexTwoOfNoncentralCentraliserWhenCentreIndexFour [Finite G] (x : G)
    (out : x ∉ center G) (four : (center G).index = 4) :
    (centralizer ({x} : Set G)).index = 2 := by
  let C := centralizer ({x} : Set G)
  have ⟨lo, hi⟩ : center G < C ∧ C < ⊤ :=
    centraliserStrictlyBetweenForNoncentralPoint x out
  have tower := relIndex_mul_index lo.le
  change (center G).relIndex C * C.index = (center G).index at tower
  rw [four] at tower
  have first : 2 ≤ (center G).relIndex C := by
    have pos : 0 < (center G).relIndex C := Nat.card_pos
    have ne : (center G).relIndex C ≠ 1 :=
      fun h => lo.ne (le_antisymm lo.le (relIndex_eq_one.mp h))
    omega
  have other : 2 ≤ C.index := C.one_lt_index_of_ne_top hi.ne
  have bound := Nat.mul_le_mul_right C.index first
  rw [tower] at bound
  change C.index = 2
  omega

private theorem twiceCentraliserCardPointwise [Fintype G] (x : G) :
    2 * Nat.card (centralizer ({x} : Set G)) ≤
      Nat.card G + if x ∈ center G then Nat.card G else 0 := by
  classical
  by_cases central : x ∈ center G
  · have eq := (centraliserWholeExactlyForCentralPoint x).mpr central
    rw [eq, Subgroup.card_top]
    simp [central, two_mul]
  · have proper : centralizer ({x} : Set G) ≠ ⊤ :=
      fun h => central ((centraliserWholeExactlyForCentralPoint x).mp h)
    let C := centralizer ({x} : Set G)
    have two : 2 ≤ C.index := C.one_lt_index_of_ne_top proper
    have le := Nat.mul_le_mul_right (Nat.card C) two
    rw [C.index_mul_card] at le
    simpa [central, C] using le

private theorem twiceCentraliserCardPointwiseSharp [Fintype G] (x : G)
    (four : (center G).index = 4) :
    2 * Nat.card (centralizer ({x} : Set G)) =
      Nat.card G + if x ∈ center G then Nat.card G else 0 := by
  classical
  by_cases central : x ∈ center G
  · have eq := (centraliserWholeExactlyForCentralPoint x).mpr central
    rw [eq, Subgroup.card_top]
    simp [central, two_mul]
  · let C := centralizer ({x} : Set G)
    have idx := indexTwoOfNoncentralCentraliserWhenCentreIndexFour x central four
    exact (by simp [central] : Nat.card G = Nat.card G + if x ∈ center G then Nat.card G else 0) ▸
      (idx ▸ C.index_mul_card)

private theorem centreConjugacyClassBoundAndEquality [Finite G]
    (nonabelian : ¬ ∀ a b : G, a * b = b * a) :
    8 * Nat.card (ConjClasses G) ≤ 5 * Nat.card G ∧
      (8 * Nat.card (ConjClasses G) = 5 * Nat.card G ↔ (center G).index = 4) := by
  have eq : Nat.card (CommutingPairs G) = Nat.card (ConjClasses G) * Nat.card G :=
    card_comm_eq_card_conjClasses_mul_card G
  obtain ⟨⟨_, _, bound⟩, sharp⟩ := centreCommutingPairsBoundAndEquality nonabelian
  change 8 * Nat.card (CommutingPairs G) ≤ _ at bound
  change (8 * Nat.card (CommutingPairs G) = _ ↔ _) at sharp
  rw [eq] at bound sharp
  have left : 8 * (Nat.card (ConjClasses G) * Nat.card G) =
      (8 * Nat.card (ConjClasses G)) * Nat.card G := by ring
  have right : 5 * Nat.card G ^ 2 = (5 * Nat.card G) * Nat.card G := by ring
  rw [left, right] at bound sharp
  exact ⟨Nat.le_of_mul_le_mul_right bound (Nat.card_pos (α := G)),
    ⟨fun h => sharp.mp (congrArg (· * Nat.card G) h),
      fun h => Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := G)) (sharp.mpr h)⟩⟩

/-- Source: grp.cosets.commuting-probability. -/
theorem commutingProbability [Finite G] (nonabelian : ¬ ∀ a b : G, a * b = b * a) :
    letI := Fintype.ofFinite G
    let n := Nat.card G
    let z := Nat.card (center G)
    let k := Nat.card (ConjClasses G)
    let p := Nat.card {xy : G × G // xy.1 * xy.2 = xy.2 * xy.1}
    p = (∑ x : G, Nat.card (centralizer ({x} : Set G))) ∧ p = k * n ∧
    2 * p ≤ n * (n + z) ∧ 4 * (n * (n + z)) ≤ 5 * n^2 ∧
    8 * p ≤ 5 * n^2 ∧ (8 * p = 5 * n^2 ↔ (center G).index = 4) ∧
    8 * k ≤ 5 * n ∧ (8 * k = 5 * n ↔ (center G).index = 4) ∧
    commProb G ≤ 5/8 := by
  intro n z k p
  let : Fintype G := Fintype.ofFinite G
  obtain ⟨⟨first, second, bound⟩, sharp⟩ := centreCommutingPairsBoundAndEquality nonabelian
  obtain ⟨classBound, classSharp⟩ := centreConjugacyClassBoundAndEquality nonabelian
  refine ⟨centrePairsByFirstCoordinate, card_comm_eq_card_conjClasses_mul_card G,
    first, second, bound, sharp, classBound, classSharp, ?_⟩
  change (p : ℚ) / (n : ℚ)^2 ≤ 5/8
  have npos : (0 : ℚ) < n := by exact_mod_cast (Nat.card_pos (α := G))
  apply (div_le_iff₀ (pow_pos npos 2)).mpr
  change 8 * p ≤ 5 * n^2 at bound
  have castBound : (8 : ℚ) * p ≤ 5 * (n : ℚ)^2 := by exact_mod_cast bound
  linarith

end Arche.Lessons.Cosets.Statements.CommutingProbability
