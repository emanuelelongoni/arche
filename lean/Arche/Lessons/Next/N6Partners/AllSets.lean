import Mathlib.CategoryTheory.Adjunction.AdjointFunctorTheorems
import Mathlib.CategoryTheory.PUnit
import Mathlib.SetTheory.ZFC.Basic
import Mathlib.Tactic

/-!
All sets, ordered by containing: a category with all small limits, and a functor that keeps them and
has no left adjoint. The sets are those of Mathlib's model `ZFSet.{u}` of set theory; "small" means
indexed by a type of the universe `u`, and such a type has as many elements as some set of the model.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N6Partners.AllSets

open CategoryTheory Limits

universe u w w'

/-- The category of all sets, with one arrow `S → T` if `S ⊇ T`, and none otherwise. -/
abbrev Sets : Type (u + 1) := ZFSet.{u}ᵒᵈ

/-- The arrows are as in the prose. -/
theorem arrows (S T : Sets.{u}) :
    Subsingleton (S ⟶ T) ∧ (Nonempty (S ⟶ T) ↔ OrderDual.ofDual T ⊆ OrderDual.ofDual S) :=
  ⟨inferInstance, ⟨fun ⟨f⟩ => leOfHom f, fun h => ⟨homOfLE h⟩⟩⟩

variable {J : Type u} [Category.{u} J]

/-- The union `L` of the sets `S_i`. -/
noncomputable def unionOf {ι : Type u} (S : ι → ZFSet.{u}) : ZFSet.{u} := ZFSet.sUnion (ZFSet.range S)

theorem mem_unionOf {ι : Type u} (S : ι → ZFSet.{u}) (x : ZFSet.{u}) :
    x ∈ unionOf S ↔ ∃ i, x ∈ S i := by
  simp [unionOf]

/-- `L ⊇ S_i` for all `i`. The equations between arrows hold by themselves. -/
noncomputable def unionCone (S : J ⥤ Sets.{u}) : Cone S where
  pt := OrderDual.toDual (unionOf fun j => OrderDual.ofDual (S.obj j))
  π :=
    { app := fun j => homOfLE fun _ hx => (mem_unionOf _ _).mpr ⟨j, hx⟩
      naturality := fun _ _ _ => Subsingleton.elim _ _ }

/-- If `V ⊇ S_i` for all `i`, then `V ⊇ L`. -/
noncomputable def unionLimit (S : J ⥤ Sets.{u}) : IsLimit (unionCone S) where
  lift c := homOfLE fun x hx => by
    obtain ⟨j, hj⟩ := (mem_unionOf _ x).mp hx
    exact leOfHom (c.π.app j) hj
  fac _ _ := Subsingleton.elim _ _
  uniq _ _ _ := Subsingleton.elim _ _

/-- The functor to the category with one object and one arrow. -/
abbrev G : Sets.{u} ⥤ Discrete PUnit.{1} := Functor.star _

/-- In the category with one object and one arrow every cone is a limit. -/
def everyCone {K : Type w} [Category.{w'} K] {F : K ⥤ Discrete PUnit.{1}} (c : Cone F) : IsLimit c where
  lift _ := eqToHom (Subsingleton.elim _ _)
  fac _ _ := Subsingleton.elim _ _
  uniq _ _ _ := Subsingleton.elim _ _

/-- No set contains all sets as subsets: with `r = {x ∈ X : x ∉ x}` the set `{r}` is not a subset. -/
theorem no_largest (X : ZFSet.{u}) : ¬ ∀ T : ZFSet.{u}, T ⊆ X := by
  intro all
  let r := ZFSet.sep (fun x => x ∉ x) X
  have rX : r ∉ X := by
    intro h
    have paradox : r ∈ r ↔ r ∉ r := ZFSet.mem_sep.trans ⟨fun k => k.2, fun k => ⟨h, k⟩⟩
    exact (iff_not_self paradox).elim
  exact rX (all {r} (ZFSet.mem_singleton.mpr rfl))

/-- A left adjoint would send the one object to a set `X` with exactly one arrow `X → T` for each `T`. -/
theorem no_left_adjoint : ¬ ∃ F : Discrete PUnit.{1} ⥤ Sets.{u}, Nonempty (F ⊣ G) := by
  rintro ⟨F, ⟨a⟩⟩
  let X := F.obj ⟨⟨⟩⟩
  have arrow (T : Sets.{u}) : X ⟶ T := (a.homEquiv ⟨⟨⟩⟩ T).symm (𝟙 _)
  exact no_largest (OrderDual.ofDual X) fun T => leOfHom (arrow (OrderDual.toDual T))

/-- If each set were contained in some `B_i`, the union of the `B_i` would contain every set. -/
theorem no_candidates {ι : Type u} (B : ι → ZFSet.{u}) : ¬ ∀ T : ZFSet.{u}, ∃ i, T ⊆ B i := by
  intro all
  refine no_largest (unionOf B) fun T x hx => ?_
  obtain ⟨i, hi⟩ := all T
  exact (mem_unionOf B x).mpr ⟨i, hi hx⟩

/-- `cat.partners.eg-all-sets`. In the category of all sets with one arrow `S → T` if `S ⊇ T`, the union
is the limit of each small diagram; the functor to the category with one object and one arrow keeps all
limits; it has no left adjoint; no small family of sets has a member above each set, and so the second
condition of Freyd's theorem fails. -/
theorem allSets :
    (∀ S T : Sets.{u}, Subsingleton (S ⟶ T) ∧
      (Nonempty (S ⟶ T) ↔ OrderDual.ofDual T ⊆ OrderDual.ofDual S)) ∧
    (∀ (J : Type u) [Category.{u} J] (S : J ⥤ Sets.{u}), ∃ c : Cone S, Nonempty (IsLimit c) ∧
      ∀ x, x ∈ OrderDual.ofDual c.pt ↔ ∃ j, x ∈ OrderDual.ofDual (S.obj j)) ∧
    HasLimitsOfSize.{u, u} Sets.{u} ∧
    PreservesLimitsOfSize.{w', w} G.{u} ∧
    (¬ ∃ F : Discrete PUnit.{1} ⥤ Sets.{u}, Nonempty (F ⊣ G)) ∧
    (∀ (ι : Type u) (B : ι → ZFSet.{u}), ¬ ∀ T : ZFSet.{u}, ∃ i, T ⊆ B i) ∧
    ¬ SolutionSetCondition.{u} G.{u} := by
  refine ⟨arrows, fun J _ S => ⟨unionCone S, ⟨unionLimit S⟩, fun x => mem_unionOf _ x⟩,
    ⟨fun J _ => ⟨fun S => ⟨⟨_, unionLimit S⟩⟩⟩⟩,
    ⟨fun {K} _ => ⟨fun {_} => ⟨fun _ => ⟨everyCone _⟩⟩⟩⟩, no_left_adjoint, fun _ => no_candidates,
    fun h => ?_⟩
  obtain ⟨ι, B, _, reach⟩ := h ⟨⟨⟩⟩
  refine no_candidates (fun i => OrderDual.ofDual (B i)) fun T => ?_
  obtain ⟨i, g, _⟩ := reach (OrderDual.toDual T) (𝟙 _)
  exact ⟨i, leOfHom g⟩

end Arche.Lessons.Next.N6Partners.AllSets
