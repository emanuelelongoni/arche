import Arche.Lessons.Next.N4Turns.HomotopyInvariance
import Arche.Lessons.Next.N4Turns.CircleIntegers

set_option autoImplicit false

/-! What `TakeOut`, `MoebiusRim` and `TorusCurves` use together: the group of the circle, homeomorphisms,
and the group of a space that has a deformation retract. -/

noncomputable section

namespace Arche.Lessons.Next.N4Turns.SharedGroups

open scoped unitInterval
open Path.Homotopic.Quotient
open Arche.Lessons.Topology.Cylinder Arche.Lessons.First.W4Topology.Retracts
open Arche.Lessons.Loops HomotopyInvariance

universe u v

/-- `top.turns.circle-integers` for Mathlib's fundamental group, in which the last loop is written
on the left. The integers are commutative, so the order does not matter. -/
theorem circle_group (b : Circle) : Nonempty (FundamentalGroup Circle b ≃* Multiplicative ℤ) := by
  obtain ⟨φ, -⟩ := (CircleIntegers.circleIntegers b).2.1
  let := GroupLaws.loopGroup b
  let ψ : FundamentalGroup Circle b ≃ CircleIntegers.Pi1 b :=
    ⟨fun x => x.toPath, fun x => FundamentalGroup.fromPath x, fun _ => rfl, fun _ => rfl⟩
  exact ⟨MulEquiv.mk' (ψ.trans φ.toEquiv) fun x y => (φ.map_mul (ψ y) (ψ x)).trans (mul_comm _ _)⟩

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- A homeomorphism is a homotopy equivalence. -/
theorem homeo_equivalence (h : X ≃ₜ Y) : IsHomotopyEquivalence (⟨h, h.continuous⟩ : C(X, Y)) :=
  (isHomotopyEquivalence_iff _).2 ⟨h.toHomotopyEquiv, rfl⟩

/-- A homeomorphism gives an isomorphism of the groups. -/
theorem homeo_group (h : X ≃ₜ Y) (a : X) :
    Nonempty (FundamentalGroup X a ≃* FundamentalGroup Y (h a)) :=
  ⟨MulEquiv.ofBijective _ (equivalence_bijective (homeo_equivalence h) a)⟩

/-- If a deformation retract is path connected, then so is the space, by the paths `t ↦ H(x,t)`. -/
theorem spread {A : Set X} (hA : IsDeformationRetract A) (conn : ∀ x y : A, Joined x y)
    (x y : X) : Joined x y := by
  obtain ⟨H, hH⟩ := hA
  exact (joined hH x).trans (((conn ⟨_, hH.2.2.1 x⟩ ⟨_, hH.2.2.1 y⟩).map
    continuous_subtypeVal).trans (joined hH y).symm)

/-- The group of the space at a point of a deformation retract is the group of the retract. -/
theorem retract_group {A : Set X} (hA : IsDeformationRetract A) (a : A) :
    Nonempty (FundamentalGroup A a ≃* FundamentalGroup X a) :=
  ⟨MulEquiv.ofBijective _ (homotopyInvariance.{u, u}.2.2.1 X A hA a)⟩

/-- A space with a deformation retract that is homeomorphic to the circle has the group `ℤ` at each
of its points. -/
theorem integers {A : Set X} (hA : IsDeformationRetract A) (h : Circle ≃ₜ A) (b : X) :
    Nonempty (FundamentalGroup X b ≃* Multiplicative ℤ) := by
  have conn (x y : A) : Joined x y := by
    have := (PathConnectedSpace.joined (h.symm x) (h.symm y)).map h.continuous
    rwa [h.apply_symm_apply, h.apply_symm_apply] at this
  obtain ⟨p⟩ := spread hA conn (h 1) b
  obtain ⟨e₁⟩ := circle_group 1
  obtain ⟨e₂⟩ := homeo_group h 1
  obtain ⟨e₃⟩ := retract_group hA (h 1)
  exact ⟨(BasePoint.transport p).symm.trans (e₃.symm.trans (e₂.symm.trans e₁))⟩

/-- A continuous injective map from the circle to a Hausdorff space is a homeomorphism to its image,
because the circle is compact. -/
def ontoImage [T2Space X] (f : C(Circle, X)) (hf : Function.Injective f) (A : Set X)
    (hA : Set.range f = A) : Circle ≃ₜ A :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (fun z => (⟨f z, hA ▸ Set.mem_range_self z⟩ : A))
      ⟨fun _ _ h => hf (congrArg Subtype.val h), fun ⟨a, ha⟩ => by
        obtain ⟨z, rfl⟩ := hA.symm ▸ ha
        exact ⟨z, rfl⟩⟩)
    (f.continuous.subtype_mk _)

theorem ontoImage_apply [T2Space X] (f : C(Circle, X)) (hf : Function.Injective f) (A : Set X)
    (hA : Set.range f = A) (z : Circle) : (ontoImage f hf A hA z : X) = f z := rfl

/-- The identity of the circle has the degree `1`. -/
theorem degree_id : Degree.degree (ContinuousMap.id Circle) = 1 := by
  have := Degree.compute (ContinuousMap.id Circle) (a := fun s => (s : ℝ)) (by fun_prop)
    (fun s => rfl)
  have : (1 : ℝ) = Degree.degree (ContinuousMap.id Circle) := by simpa using this
  exact_mod_cast this.symm

/-- A constant map of the circle has the degree `0`. -/
theorem degree_const (c : Circle) : Degree.degree (ContinuousMap.const Circle c) = 0 := by
  have := Degree.compute (ContinuousMap.const Circle c) (a := fun _ => Lifting.ell c)
    continuous_const (fun _ => Lifting.sectionE c)
  have : (0 : ℝ) = Degree.degree (ContinuousMap.const Circle c) := by simpa using this
  exact_mod_cast this.symm

end Arche.Lessons.Next.N4Turns.SharedGroups
