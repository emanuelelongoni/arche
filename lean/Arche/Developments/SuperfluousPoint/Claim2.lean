import Arche.Lessons.First.W4Topology.GluedCircle
import Arche.Lessons.First.W4Topology.Quotients

set_option autoImplicit false

namespace Arche.Developments.SuperfluousPoint.Claim2

/-!
Certificate for the claim `m2` of `dev.top.built.quotient-map.the-superfluous-point`, stated in the
sections "What time is it?" and "Maps out of a glued space".

`Quotient s` carries the quotient topology: a set is open if the points behind it form an open set.
`GluedCircle.shifts` is the relation on the line for which `t` and `t'` are equivalent if `t - t'` is
an integer.
-/

open Set Function
open Arche.Lessons.First.W4Topology.GluedCircle (shifts)
open Arche.Lessons.First.W4Topology.Quotients (IsQuot existsUnique_factor factor_continuous)

/-- The map to the classes is a quotient map. -/
theorem isQuot_mk {X : Type*} [TopologicalSpace X] (s : Setoid X) : IsQuot (Quotient.mk s) :=
  ⟨Quotient.mk_surjective, fun _ => Iff.rfl⟩

/-- A function on the line with `f(t + 1) = f(t)` takes the same value at any two moments that differ
by an integer. -/
theorem periodic {Z : Type*} {f : ℝ → Z} (h : ∀ t, f (t + 1) = f t) (t t' : ℝ)
    (ht : shifts t t') : f t = f t' := by
  obtain ⟨n, hn⟩ := ht
  have := Periodic.int_mul (show Periodic f 1 from h) n t'
  rw [mul_one] at this
  rw [← this, ← hn]
  congr 1
  ring

/-- `m2`. -/
theorem certificate :
    -- a continuous map with the same value at glued points gives exactly one map on the classes,
    -- and this map is continuous
    (∀ (X Z : Type*) [TopologicalSpace X] [TopologicalSpace Z] (s : Setoid X) (f : X → Z),
      Continuous f → (∀ x x', s x x' → f x = f x') →
        (∃! g : Quotient s → Z, ∀ x, g (Quotient.mk s x) = f x) ∧
        ∀ g : Quotient s → Z, (∀ x, g (Quotient.mk s x) = f x) → Continuous g) ∧
    -- and every continuous map on the classes comes from such a map
    (∀ (X Z : Type*) [TopologicalSpace X] [TopologicalSpace Z] (s : Setoid X)
      (g : Quotient s → Z), Continuous g →
        Continuous (fun x => g (Quotient.mk s x)) ∧
        ∀ x x', s x x' → g (Quotient.mk s x) = g (Quotient.mk s x')) ∧
    -- the clock: `g ↦ g ∘ q` is a bijection from the continuous maps on the line modulo the
    -- integers to the continuous maps `f` on the line with `f(t + 1) = f(t)`
    (∀ (Z : Type*) [TopologicalSpace Z],
      BijOn (fun (g : Quotient shifts → Z) (t : ℝ) => g (Quotient.mk shifts t))
        {g | Continuous g} {f | Continuous f ∧ ∀ t, f (t + 1) = f t}) := by
  have A : ∀ (X Z : Type _) [TopologicalSpace X] [TopologicalSpace Z] (s : Setoid X) (f : X → Z),
      Continuous f → (∀ x x', s x x' → f x = f x') →
        (∃! g : Quotient s → Z, ∀ x, g (Quotient.mk s x) = f x) ∧
        ∀ g : Quotient s → Z, (∀ x, g (Quotient.mk s x) = f x) → Continuous g := by
    intro X Z _ _ s f hf h
    refine ⟨?_, fun g hg => factor_continuous (isQuot_mk s) hf (funext hg)⟩
    obtain ⟨g, hg, hu⟩ := existsUnique_factor (isQuot_mk s).1 f
      fun x x' hx => h x x' (Quotient.exact hx)
    exact ⟨g, fun x => congrFun hg x, fun g' hg' => hu g' (funext hg')⟩
  refine ⟨A, fun X Z _ _ s g hg => ⟨hg.comp continuous_quotient_mk',
    fun x x' h => congrArg g (Quotient.sound h)⟩, fun Z _ => ⟨?_, ?_, ?_⟩⟩
  · intro g hg
    exact ⟨Continuous.comp hg continuous_quotient_mk',
      fun t => congrArg g (Quotient.sound ⟨1, by push_cast; ring⟩)⟩
  · intro g _ g' _ h
    funext c
    obtain ⟨t, rfl⟩ := Quotient.exists_rep c
    exact congrFun h t
  · rintro f ⟨hf, h⟩
    refine ⟨Quotient.lift f (periodic h), ?_, rfl⟩
    exact hf.quotient_lift _

end Arche.Developments.SuperfluousPoint.Claim2
