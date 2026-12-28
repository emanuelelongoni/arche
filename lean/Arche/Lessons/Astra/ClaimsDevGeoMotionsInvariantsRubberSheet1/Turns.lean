import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevGeoMotionsInvariantsRubberSheet1.Turns

def keepsNext (f : Equiv.Perm (ZMod 4)) : Prop :=
  ∀ i j : ZMod 4, j = i + 1 → f j = f i + 1

private theorem turns (f : Equiv.Perm (ZMod 4)) :
    keepsNext f ↔ ∃ a : ZMod 4, f = Equiv.addRight a := by
  constructor
  · intro h
    refine ⟨f 0, ?_⟩
    ext x
    change f x = x + f 0
    have first : f 1 = f 0 + 1 := h 0 1 (by decide)
    have second : f 2 = f 1 + 1 := h 1 2 (by decide)
    have third : f 3 = f 2 + 1 := h 2 3 (by decide)
    have cases : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
    rcases cases x with rfl | rfl | rfl | rfl <;> (try simp only [third, second, first]) <;> ring
  · rintro ⟨a, rfl⟩ i _ rfl
    change i + 1 + a = i + a + 1
    ring

theorem m11 :
    (∀ f, keepsNext f ↔ ∃ a : ZMod 4, f = Equiv.addRight a) ∧
    {f | keepsNext f}.ncard = 4 ∧
    ∀ S : Set (ZMod 4), (∀ a i : ZMod 4, i ∈ S → i + a ∈ S) →
      (S = ∅ ∨ S = Set.univ) ∧ ∀ f : Equiv.Perm (ZMod 4), Set.MapsTo f S S := by
  refine ⟨turns, ?_, ?_⟩
  · have eq : {f | keepsNext f} = Set.range (Equiv.addRight : ZMod 4 → Equiv.Perm (ZMod 4)) := by
      ext f
      simp only [Set.mem_ofPred_eq, turns, Set.mem_range, eq_comm]
    have inj : Function.Injective (Equiv.addRight : ZMod 4 → Equiv.Perm (ZMod 4)) := by
      intro a b h
      simpa using congrArg (fun f : Equiv.Perm (ZMod 4) => f 0) h
    rw [eq, Set.ncard_range_of_injective inj, Nat.card_eq_fintype_card, ZMod.card]
  · intro S h
    have all (i : ZMod 4) (hi : i ∈ S) (j : ZMod 4) : j ∈ S := by
      simpa using h (j - i) i hi
    refine ⟨?_, fun f i hi => all i hi (f i)⟩
    rcases S.eq_empty_or_nonempty with e | ⟨i, hi⟩
    · exact Or.inl e
    · exact Or.inr (Set.eq_univ_of_forall (all i hi))

end Arche.Lessons.Astra.ClaimsDevGeoMotionsInvariantsRubberSheet1.Turns
