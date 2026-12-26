import Arche.Lessons.Descriptions
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Tauto

namespace Arche.Lessons.Astra.ClaimsDevPhilAbsentPointingTheMurderer2.Count
open Set Descriptions

variable {M : Type*} {a b : M}

/-- Once the two answers are prescribed, restriction to the remaining
people is a bijection onto their power set. -/
theorem prescribed (size : Nat.card M = 4) (ne : a ≠ b) (p q : Prop) :
    {G : Set M | (a ∈ G ↔ p) ∧ (b ∈ G ↔ q)}.ncard = 4 := by
  let R : Set M := ({a,b} : Set M)ᶜ
  have ra : a ∉ R := by simp [R]
  have rb : b ∉ R := by simp [R]
  have four : (𝒫 R).ncard = 4 := by
    have : Finite M := Nat.finite_of_card_ne_zero (by omega)
    unfold R
    rw [ncard_powerset, ncard_compl, ncard_pair ne, size]
    decide
  refine Eq.trans ?_ four
  refine ncard_congr (fun G _ => G ∩ R) (fun _ _ => inter_subset_right) ?_ ?_
  · rintro G H ⟨ga, gb⟩ ⟨ha, hb⟩ e
    ext x
    by_cases xa : x = a
    · exact xa ▸ ga.trans ha.symm
    by_cases xb : x = b
    · exact xb ▸ gb.trans hb.symm
    have xr : x ∈ R := by simp [R, xa, xb]
    simpa [xr] using Set.ext_iff.mp e x
  · intro T hT
    change T ⊆ R at hT
    have ta : a ∉ T := fun h => ra (hT h)
    have tb : b ∉ T := fun h => rb (hT h)
    refine ⟨{x | x ∈ T ∨ (x = a ∧ p) ∨ (x = b ∧ q)}, by simp [ta,tb,ne,ne.symm], ?_⟩
    ext x
    constructor
    · rintro ⟨(h | ⟨rfl,_⟩ | ⟨rfl,_⟩), xr⟩
      · exact h
      · exact (ra xr).elim
      · exact (rb xr).elim
    · exact fun h => ⟨Or.inl h, hT h⟩

theorem how_often (size : Nat.card M = 4) (ne : a ≠ b) (F : M → Prop)
    (fb : F b) (only : ∀ x, F x → x = b) :
    (∀ G : Set M, The F (fun y => y ∈ G) ↔ b ∈ G) ∧
    Nat.card (Set M) = 16 ∧
    {G : Set M | The F (fun y => y ∈ G) ↔ a ∈ G}.ncard = 8 ∧
    {G : Set M | The F (fun y => y ∈ G) ∧ a ∉ G}.ncard = 4 := by
  have : Finite M := Nat.finite_of_card_ne_zero (by omega)
  have key (G : Set M) : The F (fun y => y ∈ G) ↔ b ∈ G := by
    constructor
    · rintro ⟨x, hx, _, gx⟩
      exact only x hx ▸ gx
    · exact fun h => ⟨b, fb, only, h⟩
  have both : {G : Set M | a ∈ G ∧ b ∈ G}.ncard = 4 := by
    simpa using prescribed size ne True True
  have neither : {G : Set M | a ∉ G ∧ b ∉ G}.ncard = 4 := by
    simpa using prescribed size ne False False
  refine ⟨key, ?_, ?_, ?_⟩
  · simpa [size] using ncard_powerset (univ : Set M)
  · have eq : {G : Set M | The F (fun y => y ∈ G) ↔ a ∈ G} =
        {G | a ∈ G ∧ b ∈ G} ∪ {G | a ∉ G ∧ b ∉ G} := by
      ext G
      simp only [mem_ofPred_eq, mem_union, key]
      tauto
    rw [eq, ncard_union_eq, both, neither]
    exact Set.disjoint_left.mpr fun _ h k => k.1 h.1
  · simpa [key, and_comm] using prescribed size ne False True

end Arche.Lessons.Astra.ClaimsDevPhilAbsentPointingTheMurderer2.Count
