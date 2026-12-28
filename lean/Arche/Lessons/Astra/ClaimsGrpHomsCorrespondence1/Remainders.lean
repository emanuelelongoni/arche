import Mathlib

namespace Arche.Lessons.Astra.ClaimsGrpHomsCorrespondence1.Remainders
noncomputable section
def tells (m d : ℕ) : Prop :=
  ∀ a b : ℕ, a % m = b % m → (d ∣ a ↔ d ∣ b)

theorem criterion (m d : ℕ) : tells m d ↔ d ∣ m := by
  constructor
  · intro h
    exact (h 0 m (by simp)).mp (dvd_zero _)
  intro h a b he
  have e : Nat.ModEq d a b := (show Nat.ModEq m a b from he).of_dvd h
  exact e.dvd_iff dvd_rfl

theorem signed (m d : ℕ) :
    (∀ a b : ℤ, a % (m : ℤ) = b % (m : ℤ) → ((d : ℤ) ∣ a ↔ (d : ℤ) ∣ b)) ↔ tells m d := by
  rw [criterion,← Int.natCast_dvd_natCast]
  constructor
  · intro h
    exact (h 0 m (by simp)).mp (dvd_zero _)
  intro h a b he
  have e : Int.ModEq d a b := (show Int.ModEq m a b from he).of_dvd h
  exact e.dvd_iff

theorem twoDigits :
    {d : ℕ | 1 ≤ d ∧ tells 100 d} = ↑({1,2,4,5,10,20,25,50,100} : Finset ℕ) ∧
    Nat.card {d : ℕ // 1 ≤ d ∧ tells 100 d} = 9 := by
  have eq : {d : ℕ | 1 ≤ d ∧ tells 100 d} = ↑(Nat.divisors 100) := by
    ext d
    simp only [Set.mem_ofPred_eq,criterion,Finset.mem_coe,Nat.mem_divisors]
    exact ⟨fun h => ⟨h.2,by decide⟩,fun h => ⟨Nat.pos_of_dvd_of_pos h.1 (by decide),h.1⟩⟩
  have l : Nat.divisors 100 = {1,2,4,5,10,20,25,50,100} := by decide
  rw [l] at eq
  refine ⟨eq,?_⟩
  change Nat.card ↥({d : ℕ | 1 ≤ d ∧ tells 100 d}) = 9
  rw [eq]
  change Nat.card ↥({1,2,4,5,10,20,25,50,100} : Finset ℕ) = 9
  rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  decide

theorem modulo18 : tells 18 9 ∧ ¬ tells 18 4 ∧ ¬ tells 18 12 ∧ tells 18 6 ∧
    0 % 18 = 18 % 18 ∧ 4 ∣ (0 : ℕ) ∧ 12 ∣ (0 : ℕ) ∧ ¬4 ∣ (18 : ℕ) ∧ ¬12 ∣ (18 : ℕ) := by
  simp only [criterion]
  decide
end
end Arche.Lessons.Astra.ClaimsGrpHomsCorrespondence1.Remainders
