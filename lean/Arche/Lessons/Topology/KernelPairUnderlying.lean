import Arche.Lessons.Category.QuotientSchemes
import Arche.Lessons.Topology.KernelPair

set_option autoImplicit false

namespace Arche.Lessons.Topology.KernelPairUnderlying

open Arche.SetQuotients Arche.Lessons.Category.QuotientSchemes
open scoped _root_.Topology

universe u v w

/-- top.limits.kernel-pair.underlying.proof. The same pairs and projections in Set and Top. -/
theorem sameData {X : Type u} {S : Type v} [TopologicalSpace X] (f : X → S) :
    KernelPair.Pairs f = Pairs (Setoid.ker f) ∧
    (∀ p : KernelPair.Pairs f, KernelPair.first f p = first (Setoid.ker f) p) ∧
    (∀ p : KernelPair.Pairs f, KernelPair.second f p = second (Setoid.ker f) p) :=
  ⟨rfl, fun _ => rfl, fun _ => rfl⟩

/-- top.limits.kernel-pair.underlying, following top.limits.kernel-pair.underlying.proof.
The two Set descents agree under the comparison, and the quotient topology detects continuity. -/
theorem underlying {X : Type u} {S : Type v} [TopologicalSpace X] (f : X → S)
    (onto : Function.Surjective f) :
    IsCoequaliser.{u,u,w,u} (KernelPair.first f) (KernelPair.second f) (project (Setoid.ker f)) ∧
    IsCoequaliser.{u,v,w,u} (KernelPair.first f) (KernelPair.second f) f ∧
    ∃ (β : Classes (Setoid.ker f) → S) (γ : S → Classes (Setoid.ker f)),
      (β ∘ project (Setoid.ker f) = f ∧ ∀ β', β' ∘ project (Setoid.ker f) = f → β' = β) ∧
      (γ ∘ f = project (Setoid.ker f) ∧ ∀ γ', γ' ∘ f = project (Setoid.ker f) → γ' = γ) ∧
      γ ∘ β = id ∧ β ∘ γ = id ∧
      ∀ (Z : Type w) [z : TopologicalSpace Z] (k : X → Z), k ∘ KernelPair.first f =
        k ∘ KernelPair.second f →
        ∃ (u : Classes (Setoid.ker f) → Z) (h : S → Z),
          (u ∘ project (Setoid.ker f) = k ∧ ∀ u', u' ∘ project (Setoid.ker f) = k → u' = u) ∧
          (h ∘ f = k ∧ ∀ h', h' ∘ f = k → h' = h) ∧
          h ∘ β = u ∧ u ∘ γ = h ∧
          (Continuous[KernelPair.quotientSpace f, z] h ↔ Continuous k) ∧
          (Continuous k → ∃ t : S → Z,
            (Continuous[KernelPair.quotientSpace f, z] t ∧ t ∘ f = k) ∧
            (∀ t', Continuous[KernelPair.quotientSpace f, z] t' ∧ t' ∘ f = k → t' = t) ∧
            t = h) := by
  let π := project (Setoid.ker f)
  -- Step 1. Apply the class result and check all three scheme clauses.
  have scheme : Scheme (Setoid.ker f) f := ⟨fun _ _ e => e, fun _ _ e => e, onto⟩
  have cp := (kernelPair.{u,w} (Setoid.ker f)).2.2.2
  have cf := schemeIsCoequaliser.{u,v,w} _ f scheme
  -- Step 2. Compare in both directions, then test each coequaliser against itself.
  have compare : ∃ (β : Classes (Setoid.ker f) → S) (γ : S → Classes (Setoid.ker f)),
      (β ∘ π = f ∧ ∀ b, b ∘ π = f → b = β) ∧
      (γ ∘ f = π ∧ ∀ g, g ∘ f = π → g = γ) ∧ γ ∘ β = id ∧ β ∘ γ = id := by
    have cpS := (kernelPair.{u,v} (Setoid.ker f)).2.2.2
    have cfπ := schemeIsCoequaliser.{u,v,u} _ f scheme
    have cpπ := (kernelPair.{u,u} (Setoid.ker f)).2.2.2
    have cfS := schemeIsCoequaliser.{u,v,v} _ f scheme
    obtain ⟨β, b, ub⟩ := cpS.2 S f cf.1
    obtain ⟨γ, g, ug⟩ := cfπ.2 _ π cp.1
    refine ⟨β, γ, ⟨b, ub⟩, ⟨g, ug⟩, ?_, ?_⟩
    · apply (cpπ.2 _ π cp.1).unique _ (show id ∘ π = π from rfl)
      change γ ∘ (β ∘ π) = π
      rw [b, g]
    · apply (cfS.2 S f cf.1).unique _ (show id ∘ f = f from rfl)
      change β ∘ (γ ∘ f) = f
      rw [g, b]
  obtain ⟨β, γ, b, g, gb, bg⟩ := compare
  refine ⟨cp, cf, β, γ, b, g, gb, bg, ?_⟩
  intro Z z k eq
  -- Step 3. Descend as functions, with no continuity assumption.
  have descend : ∃ (u : Classes (Setoid.ker f) → Z) (h : S → Z),
      (u ∘ π = k ∧ ∀ v, v ∘ π = k → v = u) ∧
      (h ∘ f = k ∧ ∀ j, j ∘ f = k → j = h) ∧ h ∘ β = u ∧ u ∘ γ = h := by
    obtain ⟨u, up, uu⟩ := cp.2 Z k eq
    obtain ⟨h, hf, uh⟩ := cf.2 Z k eq
    have triangle : (h ∘ β) ∘ π = k := by
      change h ∘ (β ∘ π) = k
      rw [b.1, hf]
    have hb := uu (h ∘ β) triangle
    refine ⟨u, h, ⟨up, uu⟩, ⟨hf, uh⟩, hb, ?_⟩
    rw [← hb, Function.comp_assoc, bg]
    rfl
  obtain ⟨u, h, up, hf, hb, ug⟩ := descend
  -- Step 4. Pull the test set back along the triangle.
  have pullback (W : Set Z) : f ⁻¹' (h ⁻¹' W) = k ⁻¹' W := by
    change (h ∘ f) ⁻¹' W = k ⁻¹' W
    rw [hf.1]
  -- Step 4. Read the same equality in both directions using the definition of openness.
  have continuity : Continuous[KernelPair.quotientSpace f, z] h ↔ Continuous k := by
    constructor
    · intro ch
      apply continuous_def.mpr
      intro W hw
      rw [← pullback W]
      exact continuous_def.mp ch W hw
    · intro ck
      apply continuous_def.mpr
      intro W hw
      change IsOpen (f ⁻¹' (h ⁻¹' W))
      rw [pullback W]
      exact continuous_def.mp ck W hw
  -- Step 5. Forget continuity of the Top factor and use uniqueness in Set.
  have agree : Continuous k → ∃ t : S → Z,
      (Continuous[KernelPair.quotientSpace f, z] t ∧ t ∘ f = k) ∧
      (∀ t', Continuous[KernelPair.quotientSpace f, z] t' ∧ t' ∘ f = k → t' = t) ∧
      t = h := by
    intro ck
    obtain ⟨t, ht, ut⟩ := (KernelPair.topCoequaliser f onto).2.2.2.2 Z k ck eq
    exact ⟨t, ht, ut, hf.2 t ht.2⟩
  exact ⟨u, h, up, hf, hb, ug, continuity, agree⟩

end Arche.Lessons.Topology.KernelPairUnderlying
