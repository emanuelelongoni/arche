import Arche.Lessons.First.W4Topology.InitialFinal
import Mathlib.Topology.Instances.Real.Lemmas

set_option autoImplicit false

/-!
Certificate for the claim `m2` of `dev.top.built.initial.every-open-set-has-a-price`, stated in the
section "Known through instruments".
-/

namespace Arche.Developments.DeservedTopology.Claim2

open Set Topology
open Arche.Lessons.First.W4Topology.InitialFinal

universe u v w t

/-- For one function the inverse images of open sets are all the open sets of the coarsest
topology that makes it continuous. -/
theorem isOpen_iff_of_one {X : Type u} {Y : Type v} [TY : TopologicalSpace Y] {f : X → Y}
    {T : TopologicalSpace X} (h : Continuous[T, TY] f)
    (h' : ∀ T' : TopologicalSpace X, Continuous[T', TY] f → Coarser T T') (S : Set X) :
    IsOpen[T] S ↔ ∃ U : Set Y, IsOpen U ∧ S = f ⁻¹' U := by
  constructor
  · intro hS
    obtain ⟨U, hU, e⟩ := h' (TY.induced f) continuous_induced_dom S hS
    exact ⟨U, hU, e.symm⟩
  · rintro ⟨U, hU, rfl⟩
    exact (@continuous_def X Y T TY f).1 h U hU

/-- The usual topology of the plane. It has a name because other topologies on the plane stand beside
it. -/
abbrev plane : TopologicalSpace (ℝ × ℝ) := inferInstance

/-- The usual topology of the plane is the coarsest one for which both coordinates are
continuous. -/
theorem usual_coarsest (T : TopologicalSpace (ℝ × ℝ)) (h₁ : Continuous[T, inferInstance] Prod.fst)
    (h₂ : Continuous[T, inferInstance] Prod.snd) :
    Coarser plane T := by
  have h : T ≤ instTopologicalSpaceProd :=
    le_inf (continuous_iff_le_induced.1 h₁) (continuous_iff_le_induced.1 h₂)
  exact h

/-- Without functions there are no generating sets, and only `∅` and `X` are open. -/
theorem isOpen_of_empty {X : Type u} {I : Type v} [IsEmpty I] {Y : I → Type w}
    [∀ i, TopologicalSpace (Y i)] {f : ∀ i, X → Y i} {σ : TopologicalSpace X}
    (hσ : Generates σ (pulled f)) (U : Set X) : IsOpen[σ] U ↔ U = ∅ ∨ U = univ := by
  constructor
  · intro hU
    exact (TopologicalSpace.isOpen_top_iff U).1 ((initial_coarsest hσ).2 ⊤ isEmptyElim U hU)
  · rintro (rfl | rfl)
    · exact @isOpen_empty X σ
    · exact @isOpen_univ X σ

/-- Certifies the claim. The first two parts speak of the plane: a coarsest topology for which
`(x, y) ↦ x` is continuous exists, its open sets are the sets of all `(x, y)` with `x` in an open
set of the line, and `(0, 0)` and `(0, 1)` lie in the same ones; the coarsest topology for which both
coordinates are continuous is the usual one. The third part is the general construction: the sets
`f_i⁻¹(U)` generate exactly one topology, it is the coarsest one for which all `f_i` are continuous,
and maps into it are tested by the `f_i`. Then the two cases of a part and of a product, and the
empty family. -/
theorem certificate :
    ((∃ T : TopologicalSpace (ℝ × ℝ), Continuous[T, inferInstance] Prod.fst ∧
        ∀ T' : TopologicalSpace (ℝ × ℝ), Continuous[T', inferInstance] Prod.fst → Coarser T T') ∧
      ∀ T : TopologicalSpace (ℝ × ℝ), Continuous[T, inferInstance] Prod.fst →
        (∀ T' : TopologicalSpace (ℝ × ℝ), Continuous[T', inferInstance] Prod.fst → Coarser T T') →
        (∀ S, IsOpen[T] S ↔ ∃ U : Set ℝ, IsOpen U ∧ S = {p | p.1 ∈ U}) ∧
        ∀ S, IsOpen[T] S → ((0, 0) ∈ S ↔ (0, 1) ∈ S)) ∧
    ((Continuous[plane, inferInstance] Prod.fst ∧ Continuous[plane, inferInstance] Prod.snd) ∧
      ∀ T : TopologicalSpace (ℝ × ℝ), Continuous[T, inferInstance] Prod.fst →
        Continuous[T, inferInstance] Prod.snd →
        Coarser plane T) ∧
    (∀ (X : Type u) (I : Type v) (Y : I → Type w) [∀ i, TopologicalSpace (Y i)]
      (f : ∀ i, X → Y i),
      (∃! σ : TopologicalSpace X, Generates σ {S | ∃ i U, IsOpen U ∧ S = f i ⁻¹' U}) ∧
      ∀ σ : TopologicalSpace X, Generates σ {S | ∃ i U, IsOpen U ∧ S = f i ⁻¹' U} →
        (∀ i, Continuous[σ, inferInstance] (f i)) ∧
        (∀ τ : TopologicalSpace X, (∀ i, Continuous[τ, inferInstance] (f i)) → Coarser σ τ) ∧
        ∀ (W : Type t) [TW : TopologicalSpace W] (h : W → X),
          Continuous[TW, σ] h ↔ ∀ i, Continuous (f i ∘ h)) ∧
    (∀ (Z : Type u) [TopologicalSpace Z] (A : Set Z),
      Generates (inferInstance : TopologicalSpace A)
        (pulled fun _ : Unit => (Subtype.val : A → Z))) ∧
    (∀ (J : Type v) (Z : J → Type w) [∀ i, TopologicalSpace (Z i)],
      Generates (inferInstance : TopologicalSpace (∀ i, Z i)) (pulled fun i (x : ∀ i, Z i) => x i)) ∧
    ∀ (X : Type u) (I : Type v) [IsEmpty I] (Y : I → Type w) [∀ i, TopologicalSpace (Y i)]
      (f : ∀ i, X → Y i) (σ : TopologicalSpace X), Generates σ (pulled f) →
      (∀ U, IsOpen[σ] U ↔ U = ∅ ∨ U = univ) ∧
      ∀ (W : Type t) [TW : TopologicalSpace W] (h : W → X), Continuous[TW, σ] h := by
  refine ⟨⟨⟨TopologicalSpace.induced Prod.fst inferInstance, continuous_induced_dom,
      fun T' h => continuous_iff_le_induced.1 h⟩, fun T h h' => ?_⟩,
    ⟨⟨continuous_fst, continuous_snd⟩, usual_coarsest⟩,
    fun X I Y _ f => ⟨existsUnique_generates _, fun σ hσ =>
      ⟨(initial_coarsest hσ).1, (initial_coarsest hσ).2, initial_tests hσ⟩⟩,
    fun _ _ A => subspace_initial A, fun _ Z _ => product_initial Z,
    fun X I _ Y _ f σ hσ => ⟨isOpen_of_empty hσ, fun W _ h => (initial_tests hσ W h).2 isEmptyElim⟩⟩
  have hT := isOpen_iff_of_one h h'
  refine ⟨hT, fun S hS => ?_⟩
  obtain ⟨U, _, rfl⟩ := (hT S).1 hS
  exact Iff.rfl

end Arche.Developments.DeservedTopology.Claim2
