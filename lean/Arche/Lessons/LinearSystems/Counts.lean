import Mathlib
import Arche.Lessons.LinearSystems.Rank

open Matrix Module Arche.Lessons.LinearSystems.Rank
open scoped Classical
noncomputable section
namespace Arche.Lessons.LinearSystems.Counts
variable {K : Type*} [Field K] [Fintype K] {m n : ℕ}

lemma coordinates (K V : Type*) [Field K] [Fintype K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] :
    Nat.card V = Fintype.card K ^ finrank K V := by
  let B := Module.finBasis K V
  rw [Nat.card_congr B.equivFun.toEquiv, Nat.card_fun]
  simp [Nat.card_eq_fintype_card]

variable (A : Matrix (Fin m) (Fin n) K)
local notation "q" => Fintype.card K
def size (b : Fin m → K) := Nat.card {v // A *ᵥ v = b}

/-- lin.systems.count.proof -/
theorem counts :
    Nat.card (LinearMap.range A.mulVecLin) = q ^ r A ∧
    (∀ b ∈ LinearMap.range A.mulVecLin, size A b = q ^ (n - r A)) ∧
    q ^ n = q ^ r A * q ^ (n - r A) := by
  have reached := coordinates K (LinearMap.range A.mulVecLin)
  obtain ⟨P,h⟩ := eliminate A
  have rank := rankSteps A P h
  refine ⟨reached, ?_, ?_⟩
  · rintro _ ⟨v,rfl⟩
    let E : N A ≃ {w // A *ᵥ w = A *ᵥ v} :=
      { toFun := fun u => ⟨v + u.val, by
          rw [mulVec_add, show A *ᵥ u.val = 0 from u.property, add_zero]⟩
        invFun := fun w => ⟨w.val - v, by
          change A *ᵥ (w.val - v) = 0
          rw [mulVec_sub,w.property,sub_self]⟩
        left_inv := fun u => Subtype.ext (by simp)
        right_inv := fun w => Subtype.ext (by simp) }
    change Nat.card {w // A *ᵥ w = A *ᵥ v} = _
    rw [← Nat.card_congr E, coordinates K, rank.2.1]
  · rw [← pow_add, Nat.add_sub_of_le rank.2.2.2.1]

def average : ℚ := (∑ b, size A b : ℕ) / (q : ℚ)^m

lemma divide (total : ∑ b, size A b = q^n) :
    average A = (q : ℚ)^((n : ℤ) - m) := by
  have h : (q : ℚ) ≠ 0 := by positivity
  rw [average,total,zpow_sub₀ h]
  simp

/-- lin.systems.average-solutions.proof-by-rank -/
theorem byRank : average A = (q : ℚ)^((n : ℤ) - m) := by
  obtain ⟨a,b,c⟩ := counts A
  apply divide
  let U := LinearMap.range A.mulVecLin
  have each (y : Fin m → K) : size A y = if y ∈ U then q^(n-r A) else 0 := by
    split
    · exact b y ‹_›
    · rename_i h
      have : IsEmpty {v // A *ᵥ v = y} := ⟨fun v => h ⟨v.val,v.property⟩⟩
      simp [size]
  have card : (Finset.univ.filter fun y => y ∈ U).card = q ^ r A := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact a
  simp_rw [each]
  rw [← Finset.sum_filter, Finset.sum_const, card, smul_eq_mul,c]

/-- lin.systems.average-solutions.proof-each-column-solves-one-system -/
theorem byPairs : average A = (q : ℚ)^((n : ℤ) - m) := by
  apply divide
  have pairs := Fintype.card_congr (Equiv.sigmaFiberEquiv (fun v => A *ᵥ v))
  rw [Fintype.card_sigma] at pairs
  simpa [size,Nat.card_eq_fintype_card,Fintype.card_fun] using pairs

end Arche.Lessons.LinearSystems.Counts
