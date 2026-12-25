import Arche.Lessons.First.W4Topology.Subspaces
import Mathlib.Analysis.Real.Sqrt
import Mathlib.NumberTheory.Real.Irrational

set_option autoImplicit false

namespace Arche.Developments.CutAndJoin.Claim1

/-!
Certificate for the claim `m1` of `dev.top.built.patching.cut-and-join`, stated in the section
"Seen from inside" and its margin notes.

A subset of the part `A` is a `Set A`. Its image under `(↑) : A → X` is the same set, seen in `X`; and
`(↑) ⁻¹' U` is the trace `U ∩ A`, as a subset of `A`. Distances are functions `d : X → X → ℝ` with the
axioms of a metric.
-/

open Set Topology
open Arche.Lessons.First.W4Topology.MetricTopology (IsMetric ball metricTopology)
open Arche.Lessons.First.W4Topology.Subspaces

/-- The set of the rational numbers, as a part of the line. -/
def rationals : Set ℝ := range ((↑) : ℚ → ℝ)

/-- The point `a` touches `B`: every open set around `a` contains a point of `B`. -/
def Touches {X : Type*} [TopologicalSpace X] (a : X) (B : Set X) : Prop :=
  ∀ U : Set X, IsOpen U → a ∈ U → (U ∩ B).Nonempty

theorem touches_iff {X : Type*} [TopologicalSpace X] (A : Set X) (B : Set A) (a : A) :
    Touches a B ↔ Touches (a : X) ((↑) '' B) := by
  constructor
  · intro h U hU ha
    obtain ⟨b, hb, hB⟩ := h _ (isOpen_trace A hU) ha
    exact ⟨b, hb, b, hB, rfl⟩
  · intro h V hV ha
    obtain ⟨U, hU, e⟩ := (isOpen_iff A V).1 hV
    rw [image_eq_iff] at e
    subst e
    obtain ⟨_, hb, b, hB, rfl⟩ := h U hU ha
    exact ⟨b, hb, hB⟩

theorem sqrt_not_rational : √2 ∉ rationals := irrational_sqrt_two

/-- The rational `x` with `x² < 2` are the trace of an open interval. -/
theorem small_eq : {x : rationals | (x : ℝ) ^ 2 < 2} = (↑) ⁻¹' Ioo (-√2) √2 := by
  ext x
  simp only [mem_ofPred_eq, mem_preimage, mem_Ioo]
  exact Real.sq_lt

/-- The other rational numbers are the trace of an open set too, since `√2` and `-√2` are not
rational. -/
theorem large_eq : {x : rationals | (x : ℝ) ^ 2 < 2}ᶜ = (↑) ⁻¹' (Iio (-√2) ∪ Ioi √2) := by
  ext x
  rw [small_eq]
  have h1 : (x : ℝ) ≠ √2 := fun h => sqrt_not_rational (h ▸ x.2)
  have h2 : (x : ℝ) ≠ -√2 := fun h => sqrt_not_rational (by
    obtain ⟨q, hq⟩ := x.2
    exact ⟨-q, by rw [Rat.cast_neg, hq, h, neg_neg]⟩)
  simp only [mem_compl_iff, mem_preimage, mem_Ioo, mem_union, mem_Iio, mem_Ioi, not_and_or, not_lt]
  exact or_congr ⟨fun h => lt_of_le_of_ne h h2, le_of_lt⟩ ⟨fun h => lt_of_le_of_ne h h1.symm, le_of_lt⟩

/-- The claim `m1`. -/
theorem certificate :
    -- the traces are the open sets of a topology, and it is the one that is used for a part
    (∀ (X : Type*) [t : TopologicalSpace X] (A : Set X),
      (∀ V : Set A, IsOpen[subspaceTopology t A] V ↔
        ∃ U : Set X, IsOpen U ∧ ((↑) : A → X) '' V = U ∩ A) ∧
      subspaceTopology t A = instTopologicalSpaceSubtype) ∧
    -- traces of the empty set, the whole, of unions and of intersections
    (∀ (X : Type*) (A : Set X),
      ∅ ∩ A = ∅ ∧ univ ∩ A = A ∧
      (∀ (ι : Type*) (U : ι → Set X), (⋃ i, U i) ∩ A = ⋃ i, U i ∩ A) ∧
      (∀ U U' : Set X, (U ∩ U') ∩ A = (U ∩ A) ∩ (U' ∩ A)) ∧
      ∀ (ι : Type*) [Nonempty ι] (U : ι → Set X), (⋂ i, U i) ∩ A = ⋂ i, U i ∩ A) ∧
    -- the restricted distance: its balls are the traces of the balls, and it gives the same topology
    (∀ (X : Type*) (d : X → X → ℝ), IsMetric d → ∀ A : Set X,
      IsMetric (fun a b : A => d a b) ∧
      (∀ (a : A) (r : ℝ), ((↑) : A → X) '' ball (fun a b : A => d a b) a r = ball d a r ∩ A) ∧
      metricTopology (fun a b : A => d a b) = subspaceTopology (metricTopology d) A) ∧
    -- `[0, 1)` is the trace of `(-1, 1)`; it is open in `[0, 2]` and not in the line
    (Ico (0 : ℝ) 1 = Ioo (-1) 1 ∩ Icc 0 2 ∧
      IsOpen ((↑) ⁻¹' Ico (0 : ℝ) 1 : Set (Icc (0 : ℝ) 2)) ∧ ¬ IsOpen (Ico (0 : ℝ) 1)) ∧
    -- the rational `x` with `x² < 2`
    ({x : rationals | (x : ℝ) ^ 2 < 2} = (↑) ⁻¹' Ioo (-√2) √2 ∧
      {x : rationals | (x : ℝ) ^ 2 < 2}ᶜ = (↑) ⁻¹' (Iio (-√2) ∪ Ioi √2) ∧
      IsOpen {x : rationals | (x : ℝ) ^ 2 < 2} ∧ IsClosed {x : rationals | (x : ℝ) ^ 2 < 2}) ∧
    -- closed sets of a part, and the points that touch a set
    (∀ (X : Type*) [TopologicalSpace X] (A : Set X),
      (∀ C : Set A, IsClosed C ↔ ∃ F : Set X, IsClosed F ∧ ((↑) : A → X) '' C = F ∩ A) ∧
      ∀ (B : Set A) (a : A), Touches a B ↔ Touches (a : X) ((↑) '' B)) ∧
    -- the two cases in which one need not ask "open in what"
    (∀ (X : Type*) [TopologicalSpace X] (A : Set X),
      (IsOpen A → ∀ V : Set A, IsOpen V ↔ IsOpen (((↑) : A → X) '' V)) ∧
      (IsClosed A → ∀ C : Set A, IsClosed C ↔ IsClosed (((↑) : A → X) '' C))) := by
  refine ⟨fun X _ A => ⟨fun _ => Iff.rfl, subspaceTopology_eq A⟩,
    fun X A => ⟨empty_inter A, univ_inter A, fun ι U => iUnion_inter A U,
      fun U U' => inter_inter_distrib_right U U' A, fun ι _ U => iInter_inter A U⟩,
    fun X d hd A => ⟨isMetric_restrict hd A, fun a r => image_trace A (ball d a r),
      restricted_distance hd A⟩,
    false_open_in_part.{0}.1, ⟨small_eq, large_eq, ?_, ?_⟩,
    fun X _ A => ⟨isClosed_iff A, touches_iff A⟩,
    fun X _ A => ⟨isOpen_of_open, isClosed_of_closed⟩⟩
  · rw [small_eq]
    exact isOpen_trace _ isOpen_Ioo
  · rw [← isOpen_compl_iff, large_eq]
    exact isOpen_trace _ (isOpen_Iio.union isOpen_Ioi)

end Arche.Developments.CutAndJoin.Claim1
