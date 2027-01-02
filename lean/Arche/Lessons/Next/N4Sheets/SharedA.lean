import Mathlib.Topology.Covering.Basic
import Mathlib.Data.Set.Card
import Mathlib.Tactic

set_option autoImplicit false

/-! The definition of `top.coverings.covering`, in the form in which a proof uses it: a list of
sheets over an open set gives an evenly covered point in the sense of Mathlib. -/

noncomputable section
namespace Arche.Lessons.Next.N4Sheets.SharedA
open Set Topology

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}

/-- Let `U` be open and `p⁻¹(U)` the union of disjoint open sets `V i`, each of which is mapped
bijectively onto `U` by the continuous open map `p`. Then each point of `U` is evenly covered. There
may be no `V i` at all. -/
theorem evenly {ι : Type*} (cp : Continuous p) (op : IsOpenMap p) {U : Set X} (hU : IsOpen U)
    (V : ι → Set E) (oV : ∀ i, IsOpen (V i)) (inj : ∀ i, InjOn p (V i))
    (img : ∀ i, p '' V i = U) (dis : Pairwise (Function.onFun Disjoint V))
    (all : p ⁻¹' U ⊆ ⋃ i, V i) {x : X} (hx : x ∈ U) :
    IsEvenlyCovered p x (p ⁻¹' {x}) := by
  let : TopologicalSpace ι := ⊥
  let : DiscreteTopology ι := ⟨rfl⟩
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · refine .to_isEvenlyCovered_preimage (.of_preimage_eq_empty ι (hU.mem_nhds hx) ?_)
    simpa using all
  · have sub (i : ι) {W : Set X} (hW : W ⊆ U) : p '' (p ⁻¹' W ∩ V i) = W := by
      rw [image_preimage_inter, img, inter_eq_left.2 hW]
    have : Nonempty E := by
      obtain ⟨e, -, -⟩ : x ∈ p '' V i₀ := (img i₀).symm ▸ hx
      exact ⟨e⟩
    have : Nonempty ι := ⟨i₀⟩
    let t := IsOpen.trivializationDiscrete (f := p) V U hU
      (fun i W hW => ⟨fun h => (h.preimage cp).inter (oV i), fun h => sub i hW ▸ op _ h⟩)
      inj (fun i => (img i).symm.subset) dis all
    exact .to_isEvenlyCovered_preimage (.of_trivialization (t := t) (show x ∈ U from hx))

/-- A map between open subspaces is a local homeomorphism if the map of the whole spaces is one at
each point of the subspace. -/
theorem restrict_local {f : E → X} {A : Set E} {B : Set X} (oA : IsOpen A) (oB : IsOpen B)
    (h : IsLocalHomeomorphOn f A) (g : A → B) (hg : ∀ z, (g z : X) = f z) :
    IsLocalHomeomorph g := by
  have c : Continuous g := by
    refine Continuous.subtype_mk (f := fun z : A => f z) ?_ (fun z => hg z ▸ (g z).2) |>.congr
      fun z => Subtype.ext (hg z).symm
    exact continuousOn_iff_continuous_domRestrict.1 h.continuousOn
  have e : Subtype.val ∘ g = f ∘ (Subtype.val : A → E) := funext hg
  refine IsLocalHomeomorph.of_comp (g := (Subtype.val : B → X)) ?_
    oB.isOpenEmbedding_subtypeVal.isLocalHomeomorph c
  rw [e, isLocalHomeomorph_iff_isLocalHomeomorphOn_univ]
  exact h.comp (isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.1
    oA.isOpenEmbedding_subtypeVal.isLocalHomeomorph) (fun z _ => z.2)

omit [TopologicalSpace E] [TopologicalSpace X] in
/-- If `A = f⁻¹(B)`, the fibres of the restricted map are those of `f`. -/
theorem fibre_card {f : E → X} {A : Set E} {B : Set X} (hA : A = f ⁻¹' B) (g : A → B)
    (hg : ∀ z, (g z : X) = f z) (b : B) : (g ⁻¹' {b}).ncard = (f ⁻¹' {b.1}).ncard := by
  rw [← ncard_image_of_injective _ Subtype.val_injective]
  congr 1
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact (hg w).symm.trans (congrArg Subtype.val hw)
  · intro hz
    have mem : z ∈ A := hA ▸ (show f z ∈ B from (show f z = b from hz) ▸ b.2)
    exact ⟨⟨z, mem⟩, Subtype.ext ((hg _).trans hz), rfl⟩

end Arche.Lessons.Next.N4Sheets.SharedA
