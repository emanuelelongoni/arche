import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Tactic

/-! On a compact space it is enough that the functions tell points apart. -/

open Set Topology

namespace Arche.Lessons.Next.N4Functions.CompactCoordinates

universe u

variable {X : Type u} [t : TopologicalSpace X]

/-- The list of the values at `x` of all functions in `F`. -/
def e (F : Set C(X, unitInterval)) (x : X) : F → unitInterval := fun f => f.1 x

/-- Step 1. Each coordinate of `e` is one of the functions, so `e` is continuous. -/
theorem e_continuous (F : Set C(X, unitInterval)) : Continuous (e F) :=
  continuous_pi fun f => f.1.continuous

/-- Step 1. The map `e` is injective if `F` tells points apart. -/
theorem e_injective {F : Set C(X, unitInterval)} (sep : ∀ x y, x ≠ y → ∃ f ∈ F, f x ≠ f y) :
    Function.Injective (e F) := by
  intro x y h
  by_contra ne
  obtain ⟨f, hf, hne⟩ := sep x y ne
  exact hne (congrFun h ⟨f, hf⟩)

/-- Step 1. The cube is a Hausdorff space: two points differ in some coordinate, and there they
can be separated. -/
theorem cube_hausdorff (I : Type*) : T2Space (I → unitInterval) := by
  refine ⟨fun a b ne => ?_⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.mp ne
  obtain ⟨U, V, hU, hV, aU, bV, dis⟩ := t2_separation hi
  exact ⟨(fun c => c i) ⁻¹' U, (fun c => c i) ⁻¹' V, hU.preimage (continuous_apply i),
    hV.preimage (continuous_apply i), aU, bV, dis.preimage _⟩

/-- Step 1. The continuous bijection from the compact space `X` to the Hausdorff space `e(X)` is a
homeomorphism, so `e` is an embedding. -/
theorem e_embedding [CompactSpace X] {F : Set C(X, unitInterval)}
    (sep : ∀ x y, x ≠ y → ∃ f ∈ F, f x ≠ f y) : IsEmbedding (e F) := by
  have := cube_hausdorff F
  have bij : Function.Bijective (rangeFactorization (e F)) :=
    ⟨fun x y h => e_injective sep (congrArg Subtype.val h), rangeFactorization_surjective⟩
  have cont : Continuous (rangeFactorization (e F)) := (e_continuous F).subtype_mk _
  have homeo : IsHomeomorph (rangeFactorization (e F)) :=
    isHomeomorph_iff_continuous_bijective.mpr ⟨cont, bij⟩
  exact IsEmbedding.subtypeVal.comp homeo.isEmbedding

/-- Step 2. The image is compact, and each point outside has an open neighbourhood that does not
meet it. -/
theorem image_closed [CompactSpace X] (F : Set C(X, unitInterval)) : IsClosed (range (e F)) := by
  have := cube_hausdorff F
  have compact : IsCompact (range (e F)) := isCompact_range (e_continuous F)
  refine isOpen_compl_iff.mp (isOpen_iff_forall_mem_open.mpr fun a ha => ?_)
  obtain ⟨V, U, _, hU, sub, aU, dis⟩ := compact.separation_of_notMem ha
  exact ⟨U, fun b hb hb' => disjoint_left.mp dis (sub hb') hb, hU, aU⟩

/-- Step 2. An open set of `X` is a union of finite intersections of sets `f⁻¹(W)`, with `f ∈ F`
and `W` open in `[0,1]`. -/
theorem open_form {F : Set C(X, unitInterval)} (emb : IsEmbedding (e F)) {U : Set X}
    (hU : IsOpen U) {x : X} (hx : x ∈ U) :
    ∃ (S : Finset F) (W : F → Set unitInterval), (∀ f ∈ S, IsOpen (W f)) ∧
      x ∈ ⋂ f ∈ S, f.1 ⁻¹' W f ∧ ⋂ f ∈ S, f.1 ⁻¹' W f ⊆ U := by
  obtain ⟨V, hV, rfl⟩ := emb.isInducing.isOpen_iff.mp hU
  obtain ⟨S, W, hW, sub⟩ := isOpen_pi_iff.mp hV (e F x) hx
  refine ⟨S, W, fun f hf => (hW f hf).1, mem_iInter₂.mpr fun f hf => (hW f hf).2, fun y hy => ?_⟩
  exact sub fun f hf => mem_iInter₂.mp hy f hf

/-- Certifies `top.functions.compact-coordinates.proof`. Let `X` be compact and let the set `F` of
continuous functions `X → [0,1]` tell points apart. Then `e` is an embedding with closed image. The
functions in `F` are continuous, and every open set of `X` is open in each topology `s` for which
all of them are continuous. And `X` is a Hausdorff space. -/
theorem compact_coordinates [CompactSpace X] (F : Set C(X, unitInterval))
    (sep : ∀ x y, x ≠ y → ∃ f ∈ F, f x ≠ f y) :
    IsEmbedding (e F) ∧ IsClosed (range (e F)) ∧
    ((∀ f ∈ F, Continuous[t, _] (f : X → unitInterval)) ∧
      ∀ s : TopologicalSpace X, (∀ f ∈ F, Continuous[s, _] (f : X → unitInterval)) →
        ∀ U : Set X, IsOpen[t] U → IsOpen[s] U) ∧
    T2Space X := by
  have emb := e_embedding sep
  have form := fun (U : Set X) (hU : IsOpen U) (x : X) (hx : x ∈ U) => open_form emb hU hx
  refine ⟨emb, image_closed F, ⟨fun f _ => f.continuous, fun s hs U hU => ?_⟩, ?_⟩
  · refine (@isOpen_iff_forall_mem_open X s U).mpr fun x hx => ?_
    obtain ⟨S, W, hW, xW, sub⟩ := form U hU x hx
    refine ⟨_, sub, ?_, xW⟩
    exact @isOpen_biInter_finset X F s S _ fun f hf =>
      @IsOpen.preimage X unitInterval s _ _ (hs f.1 f.2) _ (hW f hf)
  · have := cube_hausdorff F
    exact emb.t2Space

end Arche.Lessons.Next.N4Functions.CompactCoordinates
