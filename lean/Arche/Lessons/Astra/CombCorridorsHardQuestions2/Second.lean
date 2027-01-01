import Arche.Lessons.Astra.CombCorridorsHardQuestions2.Closings
import Arche.Lessons.Astra.CombCorridorsHardQuestions2.Pairing

namespace Arche.Lessons.Astra.CombCorridorsHardQuestions2.Second

open Arche.Lessons.Astra.CombCorridorsHardQuestions2.Shared
open Arche.Lessons.Astra.CombCorridorsHardQuestions1
open Arche.Lessons.Astra.CombCorridorsHardQuestions1.Shared
     Arche.Lessons.Astra.CombCorridorsHardQuestions1.Cycle

open Arche.Lessons.Astra.CombCorridorsHardQuestions2
open scoped Classical

/-- Smith's evenness theorem with Thomason's actual nonbacktracking walk. -/
theorem certificate {V : Type} [Finite V] (G : SimpleGraph V)
    (c : Cubic G) (u v : V) (d : G.Adj u v) :
    (∀ P, IsRoom G u v P → ∀ w, P.getLast? = some w →
      (pivots G u P).ncard = if G.Adj w u then 1 else 2) ∧
    (∀ P, IsRoom G u v P → ∀ x y Q, Door G u P x Q → Door G u P y Q → x = y) ∧
    (∃ f : Endpoint G u v ≃ ThroughEdge G u v, ∀ P, (f P).val.val = around P.val) ∧
    (∃ mate : Endpoint G u v → Endpoint G u v, Function.Involutive mate ∧
      ∀ P, mate P ≠ P ∧ ∃ L, Forced G u v P (mate P) L ∧ Forced G u v (mate P) P L.reverse) ∧
    Even (Nat.card (ThroughEdge G u v)) ∧
    ∀ E : ThroughEdge G u v, ∃ F : ThroughEdge G u v, F ≠ E := by
  obtain ⟨doorCount, inject, f, closes⟩ := Closings.correspondence G c u v d
  have count (P) (r : IsRoom G u v P) :
      (pivots G u P).ncard = 1 ∨ (pivots G u P).ncard = 2 := by
    obtain ⟨w, hw⟩ := Slice.some_last (Doors.first_ne r.1.2)
    rw [doorCount P r w hw]
    split <;> simp
  obtain ⟨mate, inv, walks⟩ := Pairing.pairing c count
  refine ⟨doorCount, inject, ⟨f, closes⟩, ⟨mate, inv, walks⟩, ?_, ?_⟩
  · let := Fintype.ofFinite (ThroughEdge G u v)
    let := Fintype.ofEquiv (ThroughEdge G u v) f.symm
    rw [← Nat.card_congr f, Nat.card_eq_fintype_card]
    exact Corridor.even_involution mate inv (fun P => (walks P).1)
  · intro E
    refine ⟨f (mate (f.symm E)), fun he => (walks (f.symm E)).1 ?_⟩
    exact f.injective (he.trans (f.apply_symm_apply E).symm)

end Arche.Lessons.Astra.CombCorridorsHardQuestions2.Second
