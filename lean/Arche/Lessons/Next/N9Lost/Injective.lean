import Arche.Lessons.ExactSequences.Baer
import Arche.Lessons.ExactSequences.Projective

/-!
# Injective and projective modules in every universe

The definitions of the prose, by extension and by lifting of maps, with their independence of the
universe.  Baer's criterion is imported from the certificate of `mod.exact.baer.proof`.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N9Lost.Injective

open Function

universe u v w w'

/-- `E` is injective: for every module `B` and every submodule `A` of `B` each linear map `A → E` can be
extended to `B`.  The modules `B` are those of the universe `w`. -/
def IsInjective (R : Type u) (E : Type v) [Ring R] [AddCommGroup E] [Module R E] : Prop :=
  ∀ (B : Type w) [AddCommGroup B] [Module R B] (A : Submodule R B) (f : A →ₗ[R] E),
    ∃ g : B →ₗ[R] E, ∀ a : A, g a = f a

/-- `P` is projective: each linear map from `P` to `C` can be lifted along every surjective linear map
`B → C`. -/
def IsProjective (R : Type u) (P : Type v) [Ring R] [AddCommGroup P] [Module R P] : Prop :=
  ∀ (B C : Type w) [AddCommGroup B] [AddCommGroup C] [Module R B] [Module R C] (g : B →ₗ[R] C),
    Surjective g → ∀ v : P →ₗ[R] C, ∃ t : P →ₗ[R] B, g ∘ₗ t = v

variable {R : Type u} {E : Type v} [Ring R] [AddCommGroup E] [Module R E]

/-- An injective module receives extensions from the left ideals. -/
theorem IsInjective.baer (h : IsInjective.{u, v, max u w} R E) : Module.Baer R E := by
  intro I f
  let up : R ≃ₗ[R] ULift.{w} R := ULift.moduleEquiv.symm
  obtain ⟨g, hg⟩ := h (ULift.{w} R) (Submodule.map up.toLinearMap I)
    (f ∘ₗ (up.submoduleMap I).symm.toLinearMap)
  refine ⟨g ∘ₗ up.toLinearMap, fun x hx => ?_⟩
  have e := hg (up.submoduleMap I ⟨x, hx⟩)
  simpa using e

/-- Baer's criterion, for the modules `B` of every universe. -/
theorem of_baer (h : Module.Baer R E) : IsInjective.{u, v, w} R E := fun _ _ _ A f => by
  obtain ⟨g, hg⟩ := ExactSequences.Baer.certificate h A f
  exact ⟨g, fun a => LinearMap.congr_fun hg a⟩

/-- The definition does not depend on the universe of the modules `B`, as soon as it contains `R`. -/
theorem IsInjective.all (h : IsInjective.{u, v, max u w} R E) : IsInjective.{u, v, w'} R E :=
  of_baer h.baer

/-- A map that vanishes on the kernel of a surjective map factors through it. -/
theorem descend {F B N : Type*} [AddCommGroup F] [AddCommGroup B] [AddCommGroup N] [Module R F]
    [Module R B] [Module R N] (p : F →ₗ[R] B) (hp : Surjective p) (g : F →ₗ[R] N)
    (h : ∀ x, p x = 0 → g x = 0) : ∃ k : B →ₗ[R] N, ∀ x, k (p x) = g x := by
  let q := p.quotKerEquivOfSurjective hp
  refine ⟨(LinearMap.ker p).liftQ g h ∘ₗ q.symm.toLinearMap, fun x => ?_⟩
  have e : q.symm (p x) = Submodule.Quotient.mk x :=
    (LinearEquiv.symm_apply_eq q).2 rfl
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, e]
  rfl

/-- The definition by lifting agrees with Mathlib's `Module.Projective`. -/
theorem isProjective_iff (R : Type u) (P : Type v) [Ring R] [AddCommGroup P] [Module R P] :
    IsProjective.{u, v, max u v w} R P ↔ Module.Projective R P := by
  constructor
  · intro h
    let D := ULift.{max u v w} (P →₀ R)
    let d : D ≃ₗ[R] (P →₀ R) := ULift.moduleEquiv
    let c : ULift.{max u v w} P ≃ₗ[R] P := ULift.moduleEquiv
    obtain ⟨t, ht⟩ := h D (ULift.{max u v w} P)
      (c.symm.toLinearMap ∘ₗ Finsupp.linearCombination R (id : P → P) ∘ₗ d.toLinearMap)
      (c.symm.surjective.comp ((Finsupp.linearCombination_surjective R surjective_id).comp
        d.surjective)) c.symm.toLinearMap
    exact Module.Projective.of_split (d.toLinearMap ∘ₗ t) (Finsupp.linearCombination R (id : P → P))
      (LinearMap.ext fun x => c.symm.injective (LinearMap.congr_fun ht x))
  · intro _ B C _ _ _ _ g hg v
    exact Module.projective_lifting_property g v hg

/-- `P` is projective if it is a summand of a free module: there are maps `P → F → P` with the
composite `1`. -/
theorem of_summand {P F : Type*} [AddCommGroup P] [Module R P] [AddCommGroup F] [Module R F]
    [Module.Free R F] (i : P →ₗ[R] F) (s : F →ₗ[R] P) (h : ∀ x, s (i x) = x) :
    IsProjective.{u, _, w} R P := by
  intro B C _ _ _ _ g hg v
  let b := Module.Free.chooseBasis R F
  choose m hm using fun j => hg (v (s (b j)))
  have e : g ∘ₗ b.constr ℤ m = v ∘ₗ s := b.ext fun j => by simp [hm]
  exact ⟨b.constr ℤ m ∘ₗ i, LinearMap.ext fun x => by
    have := LinearMap.congr_fun e (i x)
    simpa [h] using this⟩

end Arche.Lessons.Next.N9Lost.Injective
