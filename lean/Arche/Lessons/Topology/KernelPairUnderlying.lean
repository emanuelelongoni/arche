import Arche.Lessons.Category.QuotientSchemes
import Arche.Lessons.Topology.KernelPair

set_option autoImplicit false

namespace Arche.Lessons.Topology.KernelPairUnderlying

open Arche.SetQuotients Arche.Lessons.Category.QuotientSchemes
open scoped _root_.Topology

universe u

/-- top.limits.kernel-pair.underlying.proof. The same pairs and projections in Set and Top. -/
theorem sameData {X S : Type u} [TopologicalSpace X] (f : X → S) :
    KernelPair.Pairs f = Pairs (same f) ∧
    (∀ p : KernelPair.Pairs f, KernelPair.first f p = first (same f) p) ∧
    (∀ p : KernelPair.Pairs f, KernelPair.second f p = second (same f) p) :=
  ⟨rfl, fun _ => rfl, fun _ => rfl⟩

/-- top.limits.kernel-pair.underlying, following top.limits.kernel-pair.underlying.proof.
The two Set descents agree under the comparison, and the quotient topology detects continuity. -/
theorem underlying {X S : Type u} [TopologicalSpace X] (f : X → S)
    (onto : Function.Surjective f) :
    IsCoequaliser (KernelPair.first f) (KernelPair.second f) (project (same f)) ∧
    IsCoequaliser (KernelPair.first f) (KernelPair.second f) f ∧
    ∃ (β : Classes (same f) → S) (γ : S → Classes (same f)),
      (β ∘ project (same f) = f ∧ ∀ β', β' ∘ project (same f) = f → β' = β) ∧
      (γ ∘ f = project (same f) ∧ ∀ γ', γ' ∘ f = project (same f) → γ' = γ) ∧
      γ ∘ β = id ∧ β ∘ γ = id ∧
      ∀ (Z : Type u) [z : TopologicalSpace Z] (k : X → Z), k ∘ KernelPair.first f =
        k ∘ KernelPair.second f →
        ∃ (u : Classes (same f) → Z) (h : S → Z),
          (u ∘ project (same f) = k ∧ ∀ u', u' ∘ project (same f) = k → u' = u) ∧
          (h ∘ f = k ∧ ∀ h', h' ∘ f = k → h' = h) ∧
          h ∘ β = u ∧ u ∘ γ = h ∧
          (Continuous[KernelPair.quotientSpace f, z] h ↔ Continuous k) ∧
          (Continuous k → ∃ t : S → Z,
            (Continuous[KernelPair.quotientSpace f, z] t ∧ t ∘ f = k) ∧
            (∀ t', Continuous[KernelPair.quotientSpace f, z] t' ∧ t' ∘ f = k → t' = t) ∧
            t = h) := by
  let π := project (same f)
  -- Step 1. Apply the class result and check all three scheme clauses.
  have coequalisers : IsCoequaliser (KernelPair.first f) (KernelPair.second f) π ∧
      IsCoequaliser (KernelPair.first f) (KernelPair.second f) f := by
    refine ⟨(kernelPair (same f)).2.2.2, ?_⟩
    have scheme : Scheme (same f) f := ⟨fun _ _ e => e, fun _ _ e => e, onto⟩
    exact ((schemeCoequaliser (KernelPair.first f) (KernelPair.second f) f).2.2
      (same f)).mpr scheme
  obtain ⟨cp, cf⟩ := coequalisers
  -- Step 2. Compare in both directions, then test each coequaliser against itself.
  have compare : ∃ (β : Classes (same f) → S) (γ : S → Classes (same f)),
      (β ∘ π = f ∧ ∀ b, b ∘ π = f → b = β) ∧
      (γ ∘ f = π ∧ ∀ g, g ∘ f = π → g = γ) ∧ γ ∘ β = id ∧ β ∘ γ = id := by
    obtain ⟨β, b, ub⟩ := cp.2 S f cf.1
    obtain ⟨γ, g, ug⟩ := cf.2 _ π cp.1
    refine ⟨β, γ, ⟨b, ub⟩, ⟨g, ug⟩, ?_, ?_⟩
    · apply (cp.2 _ π cp.1).unique _ (show id ∘ π = π from rfl)
      change γ ∘ (β ∘ π) = π
      rw [b, g]
    · apply (cf.2 S f cf.1).unique _ (show id ∘ f = f from rfl)
      change β ∘ (γ ∘ f) = f
      rw [g, b]
  obtain ⟨β, γ, b, g, gb, bg⟩ := compare
  refine ⟨cp, cf, β, γ, b, g, gb, bg, ?_⟩
  intro Z z k eq
  -- Step 3. Descend as functions, with no continuity assumption.
  have descend : ∃ (u : Classes (same f) → Z) (h : S → Z),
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

/-- top.limits.kernel-pair.any-topology. The disputed continuity assertion. -/
def AnyTopology : Prop :=
  ∀ (X S Z : Type) [TopologicalSpace X] (s : TopologicalSpace S) [z : TopologicalSpace Z]
    (f : X → S), Function.Surjective f → Continuous[_, s] f →
    ∀ k : X → Z, Continuous k → k ∘ KernelPair.first f = k ∘ KernelPair.second f →
    ∀ h : S → Z, h ∘ f = k → Continuous[s, z] h

/-- top.limits.kernel-pair.any-topology.witness. The point false represents zero. -/
theorem anyTopologyFails :
    Function.Surjective (id : Bool → Bool) ∧
    Continuous[⊥, ⊤] (id : Bool → Bool) ∧ Continuous[⊥, ⊥] (id : Bool → Bool) ∧
    id ∘ KernelPair.first (id : Bool → Bool) = id ∘ KernelPair.second id ∧
    (∃! h : Bool → Bool, h ∘ id = id) ∧
    (∀ h : Bool → Bool, h ∘ id = id → ¬ Continuous[⊤, ⊥] h) ∧ ¬ AnyTopology := by
  -- Step 1. Every inverse image is open in the discrete source.
  have hypotheses : Function.Surjective (id : Bool → Bool) ∧
      Continuous[⊥, ⊤] (id : Bool → Bool) ∧ Continuous[⊥, ⊥] (id : Bool → Bool) ∧
      id ∘ KernelPair.first (id : Bool → Bool) = id ∘ KernelPair.second id :=
    ⟨fun x => ⟨x, rfl⟩, continuous_def.mpr (fun _ _ => trivial),
      continuous_def.mpr (fun _ _ => trivial), funext fun p => p.property⟩
  -- Step 2. The triangle itself forces the identity.
  have forced : ∀ h : Bool → Bool, h ∘ id = id → h = id := fun _ e => e
  have unique : ∃! h : Bool → Bool, h ∘ id = id := ⟨id, rfl, forced⟩
  -- Step 3. The inverse image contains false and misses true.
  have reject : ∀ h : Bool → Bool, h ∘ id = id → ¬ Continuous[⊤, ⊥] h := by
    intro h eq ch
    rw [forced h eq] at ch
    have op := continuous_def.mp ch {false} (by trivial)
    change IsOpen[⊤] ({false} : Set Bool) at op
    rcases (TopologicalSpace.isOpen_top_iff _).mp op with empty | full
    · have mem : false ∈ ({false} : Set Bool) := rfl
      rw [empty] at mem
      exact mem
    · have mem : true ∈ ({false} : Set Bool) := full.symm ▸ Set.mem_univ true
      exact Bool.noConfusion (show true = false from mem)
  obtain ⟨onto, cf, ck, eq⟩ := hypotheses
  refine ⟨onto, cf, ck, eq, unique, reject, ?_⟩
  intro claim
  obtain ⟨h, factor, _⟩ := unique
  exact reject h factor (@claim Bool Bool Bool ⊥ ⊤ ⊥ id onto cf id ck eq h factor)

end Arche.Lessons.Topology.KernelPairUnderlying
