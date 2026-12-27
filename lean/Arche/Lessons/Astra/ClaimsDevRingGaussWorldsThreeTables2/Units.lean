import Arche.Lessons.Next.N1Gaussian.Worlds

namespace Arche.Lessons.Astra.ClaimsDevRingGaussWorldsThreeTables2.Units
open Arche.Lessons.Next.N1Gaussian.Worlds

lemma field_case {p : ℕ} [Fact p.Prime] (h : p % 4 = 3) :
    (¬ ∃ x : ZMod p, x^2 = -1) ∧ IsField (R p) ∧ Nat.card (R p) = p^2 ∧
    (∀ z : R p, IsUnit z ↔ z ≠ 0) ∧ Nat.card (R p)ˣ = p^2 - 1 := by
  have f := isField h
  let : Nontrivial (R p) := ⟨f.exists_pair_ne⟩
  refine ⟨?_,f,card_R,fun z => ⟨IsUnit.ne_zero,fun e => ?_⟩,card_units_field h⟩
  · rintro ⟨x,hx⟩
    exact (ZMod.exists_sq_eq_neg_one_iff (p := p)).mp ⟨x,by rw [← sq,hx]⟩ h
  · obtain ⟨y,ey⟩ := isUnit_of_ne_zero h e
    exact isUnit_of_dvd_one ⟨y,ey.symm⟩

theorem units_in_four_rings :
    (Nat.card (R 2)ˣ = 2 ∧ Nat.card (R 3)ˣ = 8 ∧
      Nat.card (R 5)ˣ = 16 ∧ Nat.card (R 7)ˣ = 48) ∧
    ((1+(I : R 2))^2 = 0 ∧ (1+(I : R 2)) ≠ 0 ∧ ¬ IsUnit (1+(I : R 2)) ∧
      ∀ z : R 2, (z = 0 ∨ z = 1 ∨ z = 1+I ∨ z = I) ∧ (IsUnit z ↔ z = 1 ∨ z = I)) ∧
    (∀ p : ℕ, p = 3 ∨ p = 7 →
      (¬ ∃ x : ZMod p, x^2 = -1) ∧ IsField (R p) ∧ Nat.card (R p) = p^2 ∧
      (∀ z : R p, IsUnit z ↔ z ≠ 0) ∧ Nat.card (R p)ˣ = p^2 - 1) ∧
    (∃ φ : R 5 ≃+* ZMod 5 × ZMod 5, ∀ z : R 5, IsUnit z ↔ (φ z).1 ≠ 0 ∧ (φ z).2 ≠ 0) ∧
    Nat.card (ZMod 5)ˣ = 4 ∧ Nat.card (R 5)ˣ = 4 * 4 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have k : Nat.card (R 5)ˣ = 16 := card_units_split (p := 5) rfl
  refine ⟨⟨card_units_two,card_units_field (p := 3) rfl,k,card_units_field (p := 7) rfl⟩,
    ⟨ε_sq,ε_ne,?_,?_⟩,?_,?_,?_,k⟩
  · let : Nontrivial (R 2) := ⟨⟨ε,0,ε_ne⟩⟩
    exact fun h => (h.pow 2).ne_zero ε_sq
  · intro z
    change (z = 0 ∨ z = 1 ∨ z = ε ∨ z = I) ∧ _
    simpa only [one_add_ε] using And.intro (four z) (units_two z)
  · rintro p (rfl|rfl) <;> exact field_case rfl
  · obtain ⟨φ,_⟩ := splits (p := 5) rfl 2 (by decide)
    refine ⟨φ,fun z => ?_⟩
    rw [← isUnit_map_iff φ,Prod.isUnit_iff,isUnit_iff_ne_zero,isUnit_iff_ne_zero]
  · rw [Nat.card_units,Nat.card_zmod]
end Arche.Lessons.Astra.ClaimsDevRingGaussWorldsThreeTables2.Units
