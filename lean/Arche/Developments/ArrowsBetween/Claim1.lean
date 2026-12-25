import Arche.Lessons.First.W4Topology.Preorders

set_option autoImplicit false

namespace Arche.Developments.ArrowsBetween.Claim1

/-!
Certificate for the claim `m1` of `dev.top.nearness.preorders.arrows-between-points`, stated in
"Each point has a smallest open set" and "And back again".

From `Arche.Lessons.First.W4Topology.Preorders`: `Spec t x y` says that every open set that contains
`x` contains `y`; `IsUp r U` says that `U` contains with each `x` all `y` with `r x y`; `IsPre r`
says that `r` is reflexive and transitive; `InterClosed t` says that every intersection of open sets
is open; `smallest t x` is the intersection `U_x` of all open sets that contain `x`.
-/

open Set Topology Arche.Lessons.First.W4Topology.Preorders

/-- `U` is the smallest open set that contains `x`. -/
def IsSmallestOpen {X : Type*} (t : TopologicalSpace X) (x : X) (U : Set X) : Prop :=
  IsLeast {V : Set X | IsOpen[t] V ∧ x ∈ V} U

/-- Where all intersections of open sets are open, `U_x` is the smallest open set around `x`. -/
theorem smallest_isLeast {X : Type*} {t : TopologicalSpace X} (ht : InterClosed t) (x : X) :
    IsSmallestOpen t x (smallest t x) :=
  ⟨⟨isOpen_smallest ht x, fun _ hU => hU.2⟩, fun _ hV _ hy => hy _ hV⟩

/-- An open set is the union of the sets `U_x` of its points. -/
theorem open_eq_union {X : Type*} (t : TopologicalSpace X) {U : Set X} (hU : IsOpen[t] U) :
    U = ⋃ x ∈ U, smallest t x := by
  ext y
  simp only [mem_iUnion, exists_prop]
  exact ⟨fun hy => ⟨y, hy, fun _ hV => hV.2⟩, fun ⟨_, hx, hy⟩ => hy U ⟨hU, hx⟩⟩

/-- If `y` is in `U_x`, then `U_y ⊆ U_x`. -/
theorem smallest_subset {X : Type*} (t : TopologicalSpace X) {x y : X} (h : y ∈ smallest t x) :
    smallest t y ⊆ smallest t x :=
  fun _ hz V hV => hz V ⟨hV.1, h V hV⟩

/-- For a finite set, preorders and topologies correspond one to one. -/
def finiteEquiv (X : Type*) [Finite X] :
    {r : X → X → Prop // IsPre r} ≃ TopologicalSpace X where
  toFun r := upTop r.1
  invFun t := ⟨Spec t, spec_isPre t⟩
  left_inv r := Subtype.ext (spec_upTop r.2)
  right_inv t := upTop_spec (interClosed_of_finite t)

/-- The claim `m1`. -/
theorem certificate :
    -- in a finite space `U_x` is the smallest open set that contains `x`; in particular it is open
    (∀ (X : Type*) [Finite X] (t : TopologicalSpace X) (x : X),
      IsOpen[t] (smallest t x) ∧ IsSmallestOpen t x (smallest t x)) ∧
    -- every open `U` is the union of the `U_x` with `x` in `U`
    (∀ (X : Type*) [Finite X] (t : TopologicalSpace X) (U : Set X), IsOpen[t] U →
      U = ⋃ x ∈ U, smallest t x) ∧
    -- if `y` is in `U_x`, then `U_y ⊆ U_x`
    (∀ (X : Type*) [Finite X] (t : TopologicalSpace X) (x y : X), y ∈ smallest t x →
      smallest t y ⊆ smallest t x) ∧
    -- in every space the relation is a preorder, and `x ≤ y` says that `y` is in `U_x`
    (∀ (X : Type*) (t : TopologicalSpace X), IsPre (Spec t) ∧
      ∀ x y, Spec t x y ↔ y ∈ smallest t x) ∧
    -- for a preorder on any set the sets that go up are the open sets of a topology in which every
    -- intersection of open sets is open
    (∀ (X : Type*) (r : X → X → Prop), IsPre r → ∃ t : TopologicalSpace X,
      (∀ U, IsOpen[t] U ↔ IsUp r U) ∧ InterClosed t) ∧
    -- on a finite set the two steps are inverse to each other
    (∀ (X : Type*) [Finite X], ∃ e : {r : X → X → Prop // IsPre r} ≃ TopologicalSpace X,
      (∀ r U, IsOpen[e r] U ↔ IsUp r.1 U) ∧ ∀ t, (e.symm t).1 = Spec t) ∧
    -- the choice of the pause is impossible; the points `1, 2, 3` are `0, 1, 2` here
    (¬ ∃ t : TopologicalSpace (Fin 3), IsSmallestOpen t 0 {0, 1} ∧ IsSmallestOpen t 1 {1, 2} ∧
      IsSmallestOpen t 2 {2}) := by
  refine ⟨fun X _ t x => ?_, fun X _ t U => open_eq_union t, fun X _ t x y => smallest_subset t,
    fun X t => ⟨spec_isPre t, fun x y => (mem_smallest t x y).symm⟩,
    fun X r _ => ⟨upTop r, fun _ => Iff.rfl, upTop_interClosed r⟩,
    fun X _ => ⟨finiteEquiv X, fun _ _ => Iff.rfl, fun _ => rfl⟩, ?_⟩
  · have h := smallest_isLeast (interClosed_of_finite t) x
    exact ⟨h.1.1, h⟩
  · rintro ⟨t, h0, h1, -⟩
    have h : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := h1.2 ⟨h0.1.1, by simp⟩ (by simp)
    simp at h

end Arche.Developments.ArrowsBetween.Claim1
