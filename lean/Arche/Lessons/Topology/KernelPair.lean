import Mathlib.Topology.Constructions

set_option autoImplicit false

namespace Arche.Lessons.Topology.KernelPair

open Set
open scoped _root_.Topology

universe u v w

variable {X : Type u} {S : Type v} [TopologicalSpace X]

/-- x.top.limits.kernel-pair.solution, step 1. Test openness by pulling back along f. -/
@[instance_reducible] def quotientSpace (f : X → S) : TopologicalSpace S where
  IsOpen U := IsOpen (f ⁻¹' U)
  isOpen_univ := by rw [preimage_univ]; exact isOpen_univ
  isOpen_inter U V hu hv := by rw [preimage_inter]; exact hu.inter hv
  isOpen_sUnion A ha := by
    rw [preimage_sUnion]
    exact isOpen_biUnion ha

/-- x.top.limits.kernel-pair. Comparison with Mathlib's coinduced topology. -/
theorem quotientSpace_eq (f : X → S) :
    quotientSpace f = TopologicalSpace.coinduced f inferInstance := by
  rfl

/-- x.top.limits.kernel-pair. The equal-value pairs as a subspace of the product. -/
abbrev Pairs (f : X → S) := {p : X × X // f p.1 = f p.2}

/-- x.top.limits.kernel-pair. The first restricted projection. -/
def first (f : X → S) : Pairs f → X := fun p => p.val.1

/-- x.top.limits.kernel-pair. The second restricted projection. -/
def second (f : X → S) : Pairs f → X := fun p => p.val.2

/-- x.top.limits.kernel-pair. Both requirements for a coequaliser in Top. -/
def IsCoequaliser {R X : Type u} {S : Type v} [TopologicalSpace R] [TopologicalSpace X]
    (s : TopologicalSpace S) (p q : R → X) (f : X → S) : Prop :=
  Continuous p ∧ Continuous q ∧ Continuous[_, s] f ∧ f ∘ p = f ∘ q ∧
  ∀ (Z : Type w) [z : TopologicalSpace Z] (k : X → Z), Continuous k → k ∘ p = k ∘ q →
    ∃! h : S → Z, Continuous[s, z] h ∧ h ∘ f = k

/-- x.top.limits.kernel-pair.solution. A surjection coequalises its two fibre projections
universally when its target carries the quotient topology. -/
theorem topCoequaliser (f : X → S) (onto : Function.Surjective f) :
    IsCoequaliser.{u,v,w} (quotientSpace f) (first f) (second f) f := by
  -- Step 1. Restrict the product projections and unfold the open-set test for f.
  have arrows : Continuous (first f) ∧ Continuous (second f) ∧
      Continuous[_, quotientSpace f] f :=
    ⟨continuous_fst.comp continuous_subtypeVal, continuous_snd.comp continuous_subtypeVal,
      continuous_def.mpr (fun _ hu => hu)⟩
  -- Step 2. Membership supplies the equation pointwise.
  have commutes : f ∘ first f = f ∘ second f := funext fun p => p.property
  refine ⟨arrows.1, arrows.2.1, arrows.2.2, commutes, ?_⟩
  intro Z z k hk eq
  -- Step 3. Evaluate the cofork equation on a pair in one fibre.
  have fibres (x x' : X) (e : f x = f x') : k x = k x' :=
    congrFun eq (⟨(x, x'), e⟩ : Pairs f)
  -- Step 4. The chosen representative gives the same value as any other.
  have descend : ∃ h : S → Z, h ∘ f = k := by
    refine ⟨fun s => k (Classical.choose (onto s)), ?_⟩
    funext x
    exact fibres _ x (Classical.choose_spec (onto (f x)))
  obtain ⟨h, factor⟩ := descend
  -- Step 5. Pull the proposed open set back to X.
  have continuousH : Continuous[quotientSpace f, z] h := by
    apply continuous_def.mpr
    intro W hw
    have pullback : f ⁻¹' (h ⁻¹' W) = k ⁻¹' W := by
      change (h ∘ f) ⁻¹' W = k ⁻¹' W
      rw [factor]
    change IsOpen (f ⁻¹' (h ⁻¹' W))
    rw [pullback]
    exact continuous_def.mp hk W hw
  -- Step 6. Evaluate both triangles over each point, even for an arbitrary rival.
  have unique (h' : S → Z) (factor' : h' ∘ f = k) : h' = h := by
    funext s
    obtain ⟨x, hx⟩ := onto s
    rw [← hx]
    exact (congrFun factor' x).trans (congrFun factor x).symm
  exact ⟨h, ⟨continuousH, factor⟩, fun h' hh' => unique h' hh'.2⟩

end Arche.Lessons.Topology.KernelPair
