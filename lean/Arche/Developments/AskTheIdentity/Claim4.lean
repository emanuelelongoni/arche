import Arche.Lessons.First.W3Maps.KnownByMaps

set_option autoImplicit false

namespace Arche.Developments.AskTheIdentity.Claim4

open CategoryTheory Arche.Lessons.Category.Thin Arche.Lessons.Category.ConcreteCategories
open Arche.Lessons.First.W3Maps.KnownByMaps (Two Allowed f)

/-!
Certificate for the claim `m4` of `dev.cat.maps.known-by-maps.ask-the-identity`, stated in "Is it enough to
count?".

`Two` has the two objects `A` and `B`, each with the set `{0, 1, 2}`, which is `Fin 3`. The map `s` of the
text is `f` in the imported file. `Allowed X Y k` says that the map `k` is allowed from `X` to `Y`, and
`Arrow Allowed X Y` is the type of these maps. `CatOn Hom` is the data and the laws of a category whose
arrows are given by `Hom`; `K.comp k l` is first `k`, then `l`.
-/

/-- The arrows of the example from `X` to `Y`. -/
abbrev Arr (X Y : Two) : Type := Arrow (U := fun _ : Two => Fin 3) Allowed X Y

/-- Claim `m4`. There are exactly two objects. The allowed maps are the identity and the constants from an
object to itself, and `s` and the constants from one object to the other. They form a category `K`, composed
as maps, there are exactly four arrows from every object to every object, no arrow from `A` to `B` is
one-to-one, and `A` and `B` are not isomorphic. -/
theorem certificate :
    (Two.A ≠ Two.B ∧ ∀ X : Two, X = .A ∨ X = .B) ∧
    (f 0 = 0 ∧ f 1 = 0 ∧ f 2 = 1) ∧
    ((∀ X k, Allowed X X k ↔ k = (fun x => x) ∨ ∃ c, k = fun _ => c) ∧
      ∀ X Y, X ≠ Y → ∀ k, Allowed X Y k ↔ k = f ∨ ∃ c, k = fun _ => c) ∧
    ∃ K : CatOn Arr,
      (∀ X x, (K.id X).fn x = x) ∧
      (∀ X Y Z (k : Arr X Y) (l : Arr Y Z), (K.comp k l).fn = l.fn ∘ k.fn) ∧
      (∀ X Y, Nat.card (Arr X Y) = 4) ∧
      (∀ k : Arr .A .B, ¬ Function.Injective k.fn) ∧
      (letI := K.toCategory
       ¬ Nonempty (Two.A ≅ Two.B)) := by
  obtain ⟨⟨K, one, comp, count, noInj, noIso, -⟩, -⟩ :=
    Arche.Lessons.First.W3Maps.KnownByMaps.falseCounting
  refine ⟨⟨by decide, by decide⟩, by decide, ⟨fun X k => ?_, fun X Y h k => ?_⟩, K, one, comp,
    fun X Y => (count X Y).2, noInj, noIso⟩
  · simp [Allowed, or_comm]
  · simp [Allowed, h, or_comm]

end Arche.Developments.AskTheIdentity.Claim4
