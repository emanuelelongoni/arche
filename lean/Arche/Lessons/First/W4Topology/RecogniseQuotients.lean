import Arche.Lessons.First.W4Topology.HomeomorphismTests
import Arche.Lessons.First.W4Topology.Quotients
import Mathlib.Topology.Compactness.Compact

/-!
# Recognising a glued space

Certifies `top.built.recognise.proof`. The relation `x ∼ x'` if `f x = f x'` is `Setoid.ker f`,
and `X/∼` is its quotient type with Mathlib's topology, in which by definition a set is open if
its inverse image in `X` is open.
-/

namespace Arche.Lessons.First.W4Topology.RecogniseQuotients

open Function Set
open HomeomorphismTests (IsHomeo isHomeo_iff_sets)
open Quotients (IsQuot)

section
variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]

/-- The function that sends a point to its class. -/
def cls (f : X → Z) (x : X) : Quotient (Setoid.ker f) := Quotient.mk _ x

omit [TopologicalSpace Z] in
lemma isQuot_cls (f : X → Z) : IsQuot (cls f) :=
  ⟨Quotient.mk_surjective, fun _ => Iff.rfl⟩

/-- The function `X/∼ → Z` that sends the class of `x` to `f x`. -/
def bar (f : X → Z) : Quotient (Setoid.ker f) → Z := Quotient.lift f fun _ _ h => h

omit [TopologicalSpace X] [TopologicalSpace Z] in
lemma bar_comp (f : X → Z) : bar f ∘ cls f = f := rfl

/-- Step 1: continuity by part (c) of `top.built.quotient-map`. -/
lemma bar_continuous {f : X → Z} (hf : Continuous f) : Continuous (bar f) :=
  Quotients.factor_continuous (isQuot_cls f) hf (bar_comp f)

omit [TopologicalSpace Z] in
/-- Step 1: bijectivity. -/
lemma bar_bijective {f : X → Z} (hs : Surjective f) : Bijective (bar f) := by
  constructor
  · intro a b
    obtain ⟨x, rfl⟩ := (isQuot_cls f).1 a
    obtain ⟨y, rfl⟩ := (isQuot_cls f).1 b
    intro (h : f x = f y)
    exact Quotient.sound h
  · intro z
    obtain ⟨x, rfl⟩ := hs z
    exact ⟨cls f x, rfl⟩

omit [TopologicalSpace Z] in
/-- Step 2: `f ⁻¹' V` is open exactly if the inverse image of `V` in `X/∼` is open. -/
lemma isOpen_preimage_iff (f : X → Z) (V : Set Z) :
    IsOpen (f ⁻¹' V) ↔ IsOpen (bar f ⁻¹' V) := by
  have h : f ⁻¹' V = cls f ⁻¹' (bar f ⁻¹' V) := rfl
  rw [h]
  exact ((isQuot_cls f).2 _).symm

/-- Step 2, the last sentence: for a bijection the condition on the sets `V` says that it is a
homeomorphism. -/
lemma isHomeo_iff_preimage {Y : Type*} [TopologicalSpace Y] {g : Y → Z} (hg : Bijective g) :
    IsHomeo g ↔ ∀ V : Set Z, IsOpen V ↔ IsOpen (g ⁻¹' V) := by
  rw [isHomeo_iff_sets hg]
  constructor
  · intro h V
    rw [h, image_preimage_eq V hg.2]
  · intro h U
    rw [h (g '' U), preimage_image_eq U hg.1]

/-- Step 2. -/
lemma isHomeo_bar_iff {f : X → Z} (hs : Surjective f) : IsHomeo (bar f) ↔ IsQuot f := by
  rw [isHomeo_iff_preimage (bar_bijective hs)]
  constructor
  · intro h
    exact ⟨hs, fun V => (h V).trans (isOpen_preimage_iff f V).symm⟩
  · intro h V
    exact (h.2 V).trans (isOpen_preimage_iff f V)

omit [TopologicalSpace Z] in
/-- Step 3: the space `X/∼` is compact. -/
lemma compact_quotient [CompactSpace X] (f : X → Z) :
    CompactSpace (Quotient (Setoid.ker f)) := by
  refine ⟨isCompact_of_finite_subcover fun {ι} V hV hc => ?_⟩
  have hc' : (univ : Set X) ⊆ ⋃ j, cls f ⁻¹' V j := by
    intro x _
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hc (mem_univ (cls f x)))
    exact mem_iUnion.2 ⟨j, hj⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun j => cls f ⁻¹' V j)
    (fun j => ((isQuot_cls f).2 _).1 (hV j)) hc'
  refine ⟨t, fun a _ => ?_⟩
  obtain ⟨x, rfl⟩ := (isQuot_cls f).1 a
  obtain ⟨j, hj, hx⟩ := mem_iUnion₂.1 (ht (mem_univ x))
  exact mem_iUnion₂.2 ⟨j, hj, hx⟩

/-- Step 3: the theorem on bijections from a compact space to a Hausdorff space applies. -/
lemma isHomeo_bar [CompactSpace X] [T2Space Z] {f : X → Z} (hf : Continuous f)
    (hs : Surjective f) : IsHomeo (bar f) :=
  haveI := compact_quotient f
  HomeomorphismTests.false_bijection.{0, 0, _, _}.2.2 _ _ (bar f) (bar_continuous hf)
    (bar_bijective hs)

end

/-- Certifies `top.built.recognise.proof`: parts (a) and (b). -/
theorem recognise (X Z : Type*) [TopologicalSpace X] [TopologicalSpace Z] (f : X → Z)
    (hf : Continuous f) (hs : Surjective f) :
    (∃ g : Quotient (Setoid.ker f) → Z, (∀ x, g (Quotient.mk _ x) = f x) ∧
      Continuous g ∧ Bijective g ∧ (IsHomeo g ↔ IsQuot f)) ∧
    (CompactSpace X → T2Space Z →
      IsQuot f ∧ ∃ h : Quotient (Setoid.ker f) → Z, IsHomeo h) := by
  refine ⟨⟨bar f, fun _ => rfl, bar_continuous hf, bar_bijective hs, isHomeo_bar_iff hs⟩, ?_⟩
  intro _ _
  have h := isHomeo_bar hf hs
  exact ⟨(isHomeo_bar_iff hs).1 h, bar f, h⟩

end Arche.Lessons.First.W4Topology.RecogniseQuotients
