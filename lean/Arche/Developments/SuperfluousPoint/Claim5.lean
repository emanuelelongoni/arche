import Arche.Lessons.First.W4Topology.Quotients

set_option autoImplicit false

namespace Arche.Developments.SuperfluousPoint.Claim5

/-!
Certificate for the claim `m5` of `dev.top.built.quotient-map.the-superfluous-point`, the exercise
"Out of a quotient".

`Quotient s` is the set of the classes, with the quotient topology `instTopologicalSpaceQuotient`.
-/

open Topology
open Arche.Lessons.First.W4Topology.Quotients (continuous_iff)

universe u v

/-- The property of the exercise, for a topology `T` on the set of the classes: a map `g` to a space
`Z` is continuous if and only if `x ↦ g(q(x))` is. The spaces `Z` are taken from the universe of
`X`, so that less is asked than for all spaces. -/
def TestsMaps {X : Type u} [TopologicalSpace X] (s : Setoid X)
    (T : TopologicalSpace (Quotient s)) : Prop :=
  ∀ (Z : Type u) (TZ : TopologicalSpace Z) (g : Quotient s → Z),
    Continuous[T, TZ] g ↔ Continuous fun x => g (Quotient.mk s x)

/-- Two topologies with the property: every open set of the second is open in the first. -/
theorem compare {X : Type u} [TopologicalSpace X] {s : Setoid X}
    {T₁ T₂ : TopologicalSpace (Quotient s)} (h₁ : TestsMaps s T₁) (h₂ : TestsMaps s T₂) :
    T₁ ≤ T₂ := by
  have q₂ : Continuous[_, T₂] (Quotient.mk s) := (h₂ _ T₂ id).1 (@continuous_id _ T₂)
  exact continuous_id_iff_le.1 ((h₁ _ T₂ id).2 q₂)

/-- The quotient topology has the property. -/
theorem quotient_testsMaps {X : Type u} [TopologicalSpace X] (s : Setoid X) :
    TestsMaps s instTopologicalSpaceQuotient :=
  fun _ _ g => continuous_iff ⟨Quotient.mk_surjective, fun _ => Iff.rfl⟩ g

/-- `m5`. -/
theorem certificate :
    (∀ (X : Type u) [TopologicalSpace X] (s : Setoid X) (Z : Type v) [TopologicalSpace Z]
      (g : Quotient s → Z), Continuous g ↔ Continuous fun x => g (Quotient.mk s x)) ∧
    (∀ (X : Type u) [TopologicalSpace X] (s : Setoid X) (T : TopologicalSpace (Quotient s)),
      (∀ (Z : Type u) (TZ : TopologicalSpace Z) (g : Quotient s → Z),
        Continuous[T, TZ] g ↔ Continuous fun x => g (Quotient.mk s x)) →
      T = instTopologicalSpaceQuotient ∧
        ∀ V : Set (Quotient s), IsOpen[T] V ↔ IsOpen (Quotient.mk s ⁻¹' V)) := by
  have A : ∀ (X : Type u) [TopologicalSpace X] (s : Setoid X) (Z : Type _) [TopologicalSpace Z]
      (g : Quotient s → Z), Continuous g ↔ Continuous fun x => g (Quotient.mk s x) :=
    fun X _ s Z _ g => continuous_iff ⟨Quotient.mk_surjective, fun _ => Iff.rfl⟩ g
  refine ⟨A, fun X _ s T h => ?_⟩
  have hq := quotient_testsMaps s
  obtain rfl : T = instTopologicalSpaceQuotient := le_antisymm (compare h hq) (compare hq h)
  exact ⟨rfl, fun _ => Iff.rfl⟩

end Arche.Developments.SuperfluousPoint.Claim5
