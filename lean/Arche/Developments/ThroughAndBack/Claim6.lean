import Arche.Lessons.First.W3Natural.Groups

set_option autoImplicit false

namespace Arche.Developments.ThroughAndBack.Claim6

/-!
Certificate for the claim `m6` of `dev.cat.natural.preserves.through-and-back`, stated in the answer to
"When the centre does come along".
-/

open CategoryTheory Equiv

universe u

/-- If `f : G → H` reaches every element of `H`, it sends the centre of `G` into the centre of `H`: write
`y = f(x)`, then `f(z) y = f(zx) = f(xz) = y f(z)`. -/
theorem centre_goes {G H : Type*} [Group G] [Group H] (f : G →* H) (hf : Function.Surjective f) (z : G)
    (hz : z ∈ Subgroup.center G) : f z ∈ Subgroup.center H := by
  refine Subgroup.mem_center_iff.mpr fun y => ?_
  obtain ⟨x, rfl⟩ := hf y
  rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hz x]

/-- A group, as an object of the category whose arrows are the surjective homomorphisms. -/
structure Onto : Type (u + 1) where
  carrier : Type u
  [group : Group carrier]

attribute [instance] Onto.group

/-- The category: the arrows are the homomorphisms that reach every element, with the usual identities and
composites. -/
instance : Category.{u} Onto.{u} where
  Hom G H := {f : G.carrier →* H.carrier // Function.Surjective f}
  id G := ⟨MonoidHom.id G.carrier, fun x => ⟨x, rfl⟩⟩
  comp f g := ⟨g.1.comp f.1, g.2.comp f.2⟩

/-- The restriction to the centres. -/
def centre : Onto.{u} ⥤ GrpCat.{u} where
  obj G := GrpCat.of (Subgroup.center G.carrier)
  map f := GrpCat.ofHom
    { toFun := fun z => ⟨f.1 z.1, centre_goes f.1 f.2 z.1 z.2⟩
      map_one' := Subtype.ext (map_one f.1)
      map_mul' := fun a b => Subtype.ext (map_mul f.1 a.1 b.1) }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Claim `m6`. The first part is the statement about the centres. The second is about the functor `centre`: its value
at `G` is the centre of `G`, and `f` goes to the restriction of `f`. The last says that no homomorphism from
`C = {1, -1}` that sends `-1` to the exchange of the first two of three things reaches every element of
`S₃`; the `s` of the opening is the only such homomorphism, and it reaches two of six elements. -/
theorem certificate :
    (∀ (G H : Type u) [Group G] [Group H] (f : G →* H), Function.Surjective f →
      ∀ z ∈ Subgroup.center G, f z ∈ Subgroup.center H) ∧
    ((∀ G : Onto.{u}, centre.obj G = GrpCat.of (Subgroup.center G.carrier)) ∧
      ∀ (G H : Onto.{u}) (f : G ⟶ H) (z : Subgroup.center G.carrier),
        ((centre.map f).hom z : Subgroup.center H.carrier).1 = f.1 z.1) ∧
    ∃ s : ℤˣ →* Perm (Fin 3), s (-1) = swap 0 1 ∧ (∀ t : ℤˣ →* Perm (Fin 3), t (-1) = swap 0 1 → t = s) ∧
      Set.range s = {1, swap 0 1} ∧ Fintype.card (Perm (Fin 3)) = 6 ∧ ¬ Function.Surjective s := by
  refine ⟨fun G H _ _ => centre_goes, ⟨fun _ => rfl, fun _ _ _ _ => rfl⟩,
    Arche.Lessons.First.W3Natural.Groups.s, rfl, fun t ht => ?_, ?_, by decide, by decide⟩
  · ext1 c
    rcases Int.units_eq_one_or c with rfl | rfl
    · rw [map_one, map_one]
    · exact ht
  · ext p
    constructor
    · rintro ⟨c, rfl⟩
      rcases Int.units_eq_one_or c with rfl | rfl
      · exact .inl rfl
      · exact .inr rfl
    · rintro (rfl | rfl)
      · exact ⟨1, rfl⟩
      · exact ⟨-1, rfl⟩

end Arche.Developments.ThroughAndBack.Claim6
