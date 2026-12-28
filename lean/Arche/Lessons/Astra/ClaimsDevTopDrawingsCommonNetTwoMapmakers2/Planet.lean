import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1.Smooth

namespace Arche.Lessons.Astra.ClaimsDevTopDrawingsCommonNetTwoMapmakers2.Planet
open Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1.Smooth

variable {A B C D : Type} [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace C] [TopologicalSpace D] [T2Space A] [T2Space B] [T2Space C] [T2Space D]

def counts (N : Net A) (v e f : ℕ) : Prop :=
  Nat.card (N.Cell 0) = v ∧ Nat.card (N.Cell 1) = e ∧ Nat.card (N.Cell 2) = f

private lemma value {N : Net A} {v e f : ℕ} (h : counts N v e f) :
    chi ℚ A = (v : ℤ) - e + f := by
  rw [← count ℚ N, Net.count, h.1, h.2.1, h.2.2]

/-- The premise about three mapmakers tells us more than an equality of Euler
characteristics. We allow any of the four triples to be the one promised. -/
theorem certificate (a : Net A) (b : Net B) (c : Net C) (d : Net D)
    (ha : counts a 7 21 14) (hb : counts b 12 24 12)
    (hc : counts c 9 18 9) (hd : counts d 6 15 10)
    (three : (Nonempty (A ≃ₜ B) ∧ Nonempty (A ≃ₜ C)) ∨
             (Nonempty (A ≃ₜ B) ∧ Nonempty (A ≃ₜ D)) ∨
             (Nonempty (A ≃ₜ C) ∧ Nonempty (A ≃ₜ D)) ∨
             (Nonempty (B ≃ₜ C) ∧ Nonempty (B ≃ₜ D))) :
    chi ℚ A = 0 ∧ chi ℚ B = 0 ∧ chi ℚ C = 0 ∧ chi ℚ D = 1 ∧
    Nonempty (A ≃ₜ B) ∧ Nonempty (A ≃ₜ C) ∧ Nonempty (B ≃ₜ C) ∧
    IsEmpty (A ≃ₜ D) ∧ IsEmpty (B ≃ₜ D) ∧ IsEmpty (C ≃ₜ D) := by
  have xa := value ha
  have xb := value hb
  have xc := value hc
  have xd := value hd
  norm_num at xa xb xc xd
  have no {X : Type} [TopologicalSpace X] (h : chi ℚ X = 0) : IsEmpty (X ≃ₜ D) := by
    refine ⟨fun e => ?_⟩
    have := invariant ℚ e
    omega
  have ad := no xa
  have bd := no xb
  refine ⟨xa, xb, xc, xd, ?_⟩
  rcases three with ⟨⟨u⟩, ⟨v⟩⟩ | ⟨_, ⟨e⟩⟩ | ⟨_, ⟨e⟩⟩ | ⟨_, ⟨e⟩⟩
  · exact ⟨⟨u⟩, ⟨v⟩, ⟨u.symm.trans v⟩, ad, bd, no xc⟩
  · exact (ad.false e).elim
  · exact (ad.false e).elim
  · exact (bd.false e).elim

end Arche.Lessons.Astra.ClaimsDevTopDrawingsCommonNetTwoMapmakers2.Planet
