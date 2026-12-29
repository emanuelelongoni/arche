import Mathlib

open Set

namespace Arche.Lessons.Astra.ClaimsDevNtClassOneNineFivePlaces2.Chairs

theorem two_more_chairs {G : Type} (f : G ↪ Fin 7) (known : Fin 5 ↪ G) :
    Finite G ∧ Nat.card {g : G // g ∉ range known} ≤ 2 ∧
    (Nonempty (Fin 5 ↪ Fin 7) ∧ Nat.card (Fin 5) = 5 ∧
      Nat.card {g : Fin 5 // g ∉ range (Equiv.refl _)} = 0) ∧
    (∃ i : Fin 5 ↪ Fin 7, Nat.card {g : Fin 7 // g ∉ range i} = 2) := by
  have hfin : Finite G := Finite.of_injective f f.injective
  have hc : ∀ {A : Type} [Finite A] (i : Fin 5 ↪ A),
      Nat.card {g : A // g ∉ range i} = Nat.card A - 5 := by
    intro A _ i
    have h := ncard_add_ncard_compl (range i)
    rw [ncard_range_of_injective i.injective, Nat.card_fin] at h
    change 5 + Nat.card {g : A // g ∉ range i} = Nat.card A at h
    omega
  let i : Fin 5 ↪ Fin 7 :=
    ⟨fun p => ⟨p.val,p.isLt.trans (by decide)⟩, fun _ _ e => Fin.ext (congrArg (fun q : Fin 7 => q.val) e)⟩
  refine ⟨hfin, ?_, ⟨⟨i⟩, by simp, ?_⟩, ⟨i, by rw [hc i, Nat.card_fin]⟩⟩
  · have h := Nat.card_le_card_of_injective f f.injective
    rw [Nat.card_fin] at h
    rw [hc known]
    omega
  · simp

end Arche.Lessons.Astra.ClaimsDevNtClassOneNineFivePlaces2.Chairs
