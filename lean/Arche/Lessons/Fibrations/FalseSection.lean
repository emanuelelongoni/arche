import Arche.Lessons.Fibrations.Spheres
import Arche.Lessons.Fibrations.CubeSections

/-! top.fibrations.false-section.witness: the Hopf map has no section. -/

namespace Arche.Lessons.Fibrations.FalseSection
open Set Topology Shared HopfSections Spheres CubeSections
open scoped unitInterval
noncomputable section

/-- In `S² × S¹` the loop `z ↦ (x₀, z)` is not homotopic to a constant loop, because its
projection to the circle is not. -/
theorem loop_essential {X : Type*} [TopologicalSpace X] (x₀ : X) :
    ¬ SimplyConnectedSpace (X × S1) := by
  intro h
  let j : C(A, X × S1) := ⟨fun a => (x₀, angle a), continuous_const.prodMk angle.continuous⟩
  let q : C(X × S1, A) := ⟨fun y => angle.symm y.2, angle.symm.continuous.comp continuous_snd⟩
  have e (a : A) : q (j a) = a := angle.symm_apply_apply a
  have k := (SimplyConnectedSpace.paths_homotopic (once.map j.continuous) (.refl _)).map q
  have k' : once.Homotopic (.refl 0) := by
    have := k.pathCast (e 0).symm (e 0).symm
    convert! this using 1
    · ext t; exact (e _).symm
    · ext t; exact (e _).symm
  have z : (.of (.mk once) : FundamentalGroup A 0) = 1 :=
    congrArg FundamentalGroup.fromPath (Quotient.sound k')
  exact one_ne_zero (once_infinite 1 (by rw [z, one_zpow]))

/-- The Hopf map has no section: a section `s` would give the homeomorphism
`(x, z) ↦ s(x) z` of `S² × S¹` with `S³`, which is simply connected. -/
theorem noSection : ¬ ∃ s : C(S2, S3), ∀ x, hopf (s x) = x := by
  rintro ⟨s, hs⟩
  let e₁ := product univ (fun x => s x) (s.continuous.comp continuous_subtypeVal) fun x => hs x
  let e₂ : S3 ≃ₜ ↥(hopf ⁻¹' univ) := (Homeomorph.Set.univ S3).symm
  let e : S3 ≃ₜ ↥(univ : Set S2) × S1 := e₂.trans e₁
  exact loop_essential (⟨north, trivial⟩ : ↥(univ : Set S2))
    e.symm.toHomotopyEquiv.simplyConnectedSpace

instance : PathConnectedSpace S1 :=
  angle.surjective.pathConnectedSpace angle.continuous

/-- Over the sphere without a point there is a section, for every bundle: lift the map of the
square that pinches its border to this point. -/
theorem punctured {E F : Type*} [TopologicalSpace E] [TopologicalSpace F] [Nonempty F]
    {p : E → S2} (hp : LocallyTrivial F p) (b : S2) :
    ∃ s : C({x : S2 // x ≠ b}, E), ∀ x, p (s x) = x := by
  obtain ⟨c, cc, sc, hb, ic⟩ := pinch std2 b
  obtain ⟨e, he⟩ := nonemptyFibre hp (c fun _ => 0)
  obtain ⟨g, hg⟩ := liftMap (CubeLifting.lift hp) c e he
  let U : Set S2 := {x | x ≠ b}
  let r : ↥(c ⁻¹' U) → U := U.restrictPreimage c
  have qr : IsQuotientMap r := (cc.restrictPreimage U).isQuotientMap
    (c.continuous.restrictPreimage) (U.restrictPreimage_surjective sc)
  choose i hi using qr.surjective
  have key (x : ↥(c ⁻¹' U)) : i (r x) = x := by
    have h : c (i (r x)) = c x := congrArg Subtype.val (hi (r x))
    exact Subtype.ext ((ic _ _ h).resolve_right fun k => x.2 k.2)
  refine ⟨⟨fun x => g (i x), ?_⟩, fun x => ?_⟩
  · rw [qr.continuous_iff]
    exact (g.continuous.comp continuous_subtypeVal).congr fun x => by
      change g x = g (i (r x)); rw [key]
  · exact (hg _).trans (congrArg Subtype.val (hi x))

/-- top.fibrations.false-section.witness. The claim that every bundle over the sphere with a
path connected fibre has a section is false, and the Hopf map is a counterexample. What is true:
the formula `s` is a section of the Hopf map over the sphere without `-i`, every bundle has a
section over the sphere without a given point, and every bundle over a cube has a section. -/
theorem falseSection :
    (¬ ∀ (E F : Type) [TopologicalSpace E] [TopologicalSpace F] [PathConnectedSpace F]
      (p : E → S2), LocallyTrivial F p → ∃ s : C(S2, E), ∀ x, p (s x) = x) ∧
    (LocallyTrivial S1 hopf ∧ PathConnectedSpace S1 ∧
      ¬ ∃ s : C(S2, S3), ∀ x, hopf (s x) = x) ∧
    (Continuous s ∧ ∀ x, hopf (s x) = x) ∧
    (∀ (E F : Type) [TopologicalSpace E] [TopologicalSpace F] [PathConnectedSpace F]
      (p : E → S2), LocallyTrivial F p → ∀ b,
        ∃ s : C({x : S2 // x ≠ b}, E), ∀ x, p (s x) = x) ∧
    ∀ (E F : Type) [TopologicalSpace E] [TopologicalSpace F] [PathConnectedSpace F] (n : ℕ)
      (p : E → Fin n → I), LocallyTrivial F p → ∃ s : C(Fin n → I, E), ∀ x, p (s x) = x := by
  refine ⟨fun h => noSection (h S3 S1 hopf locallyTrivial),
    ⟨locallyTrivial, inferInstance, noSection⟩, ⟨s_continuous, s_section⟩,
    fun E F _ _ _ p hp b => punctured hp b, fun E F _ _ _ n p hp => ?_⟩
  obtain ⟨e, he⟩ := nonemptyFibre hp fun _ => 0
  exact liftMap (CubeLifting.lift hp) (.id _) e he

end
end Arche.Lessons.Fibrations.FalseSection
