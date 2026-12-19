import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Separation.Hausdorff
import Arche.Lessons.Sierpinski

set_option autoImplicit false

namespace Arche.Lessons.Topology.DenseExtension

open Set
open scoped _root_.Topology

universe u v

variable {X : Type u} {Y : Type v}

/-- x.top.sep.dense-extension, definition for steps 1–8. -/
def Extension [TopologicalSpace X] [TopologicalSpace Y] (A : Set X) (f : A → Y)
    (g : X → Y) : Prop := Continuous g ∧ ∀ a : A, g a = f a

/-- x.top.sep.dense-extension.solution, step 1. Separate distinct values. -/
theorem separate [TopologicalSpace Y] [T2Space Y] {y z : Y} (h : y ≠ z) :
    ∃ U V : Set Y, IsOpen U ∧ IsOpen V ∧ y ∈ U ∧ z ∈ V ∧ Disjoint U V :=
  t2_separation h

/-- x.top.sep.dense-extension.solution, step 2. Both inverse images contain x. -/
theorem pullback [TopologicalSpace X] [TopologicalSpace Y] {g h : X → Y}
    {U V : Set Y} {x : X} (hg : Continuous g) (hh : Continuous h)
    (hu : IsOpen U) (hv : IsOpen V) (hx : g x ∈ U) (hy : h x ∈ V) :
    IsOpen (g ⁻¹' U ∩ h ⁻¹' V) ∧ x ∈ g ⁻¹' U ∩ h ⁻¹' V :=
  ⟨(hu.preimage hg).inter (hv.preimage hh), hx, hy⟩

/-- x.top.sep.dense-extension.solution, step 3. Density forces a common value. -/
theorem agree [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {A : Set X} (ha : Dense A) {f : A → Y} {g h : X → Y}
    (hg : Extension A f g) (hh : Extension A f h) : g = h := by
  funext x
  by_contra hn
  obtain ⟨U, V, hu, hv, hx, hy, hd⟩ := separate hn
  obtain ⟨hw, hxw⟩ := pullback hg.1 hh.1 hu hv hx hy
  obtain ⟨a, ⟨hu', hv'⟩, ha'⟩ := dense_iff_inter_open.mp ha _ hw ⟨x, hxw⟩
  let b : A := ⟨a, ha'⟩
  refine disjoint_left.mp hd (show f b ∈ U from ?_) ?_
  · rw [← hg.2 b]
    exact hu'
  · rw [← hh.2 b]
    exact hv'

/-- x.top.sep.dense-extension.solution, step 4. The source pair. -/
def Source : Type := Bool

/-- x.top.sep.dense-extension.solution, step 4. Only true is open as a singleton. -/
instance : TopologicalSpace Source := Arche.Sierpinski.key true

/-- x.top.sep.dense-extension.solution, step 5. The target pair. -/
def Target : Type := Bool

/-- x.top.sep.dense-extension.solution, step 5. Give the pair the indiscrete topology. -/
instance : TopologicalSpace Target := ⊤

/-- x.top.sep.dense-extension.solution, step 4. List the source opens. -/
theorem sourceOpens (U : Set Source) : IsOpen U ↔ U = ∅ ∨ U = {true} ∨ U = univ :=
  Arche.Sierpinski.opens true U

/-- x.top.sep.dense-extension.solution, step 5. List the target opens. -/
theorem targetOpens (U : Set Target) : IsOpen U ↔ U = ∅ ∨ U = univ :=
  TopologicalSpace.isOpen_top_iff U

/-- x.top.sep.dense-extension.solution, step 4. Every nonempty open contains true. -/
theorem openPoint : Dense ({true} : Set Source) := by
  apply dense_iff_inter_open.mpr
  intro U hu hn
  rcases (sourceOpens U).mp hu with rfl | rfl | rfl
  · exact (not_nonempty_empty hn).elim
  · exact ⟨true, rfl, rfl⟩
  · exact ⟨true, mem_univ _, rfl⟩

/-- x.top.sep.dense-extension.solution, step 5. Pull back both target opens. -/
theorem intoTarget {Z : Type u} [TopologicalSpace Z] (k : Z → Target) : Continuous k := by
  apply continuous_def.mpr
  intro U hu
  rcases (targetOpens U).mp hu with rfl | rfl
  · exact isOpen_empty
  · exact isOpen_univ

/-- x.top.sep.dense-extension.solution, step 5. The extensions differ at false. -/
theorem two :
    let f : ({true} : Set Source) → Target := fun _ => true
    let g : Source → Target := fun _ => true
    let h : Source → Target := fun x => x
    Continuous f ∧ Extension _ f g ∧ Extension _ f h ∧ g false ≠ h false :=
  ⟨intoTarget _, ⟨intoTarget _, fun _ => rfl⟩, ⟨intoTarget _, fun a => a.property⟩,
    by intro he; cases he⟩

/-- x.top.sep.dense-extension.solution, step 6. At least one of two points is nonzero. -/
theorem punctured : Dense ({0}ᶜ : Set ℝ) := by
  apply dense_iff_inter_open.mpr
  rintro U hu ⟨x, hx⟩
  obtain ⟨ε, he, hb⟩ := Metric.isOpen_iff.mp hu x hx
  have hy : x + ε / 2 ∈ U := by
    apply hb
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos he)]
    exact half_lt_self he
  by_cases hz : x = 0
  · refine ⟨_, hy, show x + ε / 2 ≠ 0 from ?_⟩
    rw [hz, zero_add]
    exact (half_pos he).ne'
  · exact ⟨x, hx, hz⟩

/-- x.top.sep.dense-extension.solution, step 7. Use true on the positive side. -/
noncomputable def stepFunction (a : ({0}ᶜ : Set ℝ)) : Bool :=
  if a.val < 0 then false else true

/-- x.top.sep.dense-extension.solution, step 7. Take the union of the selected fibres. -/
theorem stepContinuous : Continuous stepFunction := by
  have left : stepFunction ⁻¹' {false} = Subtype.val ⁻¹' Iio (0 : ℝ) := by
    ext a
    simp [stepFunction]
  have right : stepFunction ⁻¹' {true} = Subtype.val ⁻¹' Ioi (0 : ℝ) := by
    ext a
    have hn : a.val ≠ 0 := a.property
    simp [stepFunction, le_iff_lt_or_eq, Ne.symm hn]
  have fibres (b : Bool) : IsOpen (stepFunction ⁻¹' {b}) := by
    cases b
    · rw [left]
      exact isOpen_Iio.preimage continuous_subtypeVal
    · rw [right]
      exact isOpen_Ioi.preimage continuous_subtypeVal
  apply continuous_def.mpr
  intro U _
  have union : stepFunction ⁻¹' U = ⋃ b ∈ U, stepFunction ⁻¹' {b} := by
    ext a
    simp
  rw [union]
  exact isOpen_iUnion fun b => isOpen_iUnion fun _ => fibres b

/-- x.top.sep.dense-extension.solution, step 8. The fibre at zero meets both sides. -/
theorem none : ¬ ∃ g : ℝ → Bool, Extension ({0}ᶜ) stepFunction g := by
  rintro ⟨g, hg, hext⟩
  have hv : IsOpen (g ⁻¹' {g 0}) := (isOpen_discrete _).preimage hg
  obtain ⟨ε, he, hb⟩ := Metric.isOpen_iff.mp hv 0 rfl
  have hp := half_pos he
  have hn := neg_neg_of_pos hp
  let a : ({0}ᶜ : Set ℝ) := ⟨-(ε / 2), hn.ne⟩
  let b : ({0}ᶜ : Set ℝ) := ⟨ε / 2, hp.ne'⟩
  have ha : g a = g 0 := by
    apply hb
    change -(ε / 2) ∈ Metric.ball (0 : ℝ) ε
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos hp]
    exact half_lt_self he
  have hb' : g b = g 0 := by
    apply hb
    change ε / 2 ∈ Metric.ball (0 : ℝ) ε
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hp]
    exact half_lt_self he
  have impossible : false = true := calc
    false = stepFunction a := (ite_eq_left hn).symm
    _ = g a := (hext a).symm
    _ = g 0 := ha
    _ = g b := hb'.symm
    _ = stepFunction b := hext b
    _ = true := ite_eq_right hp.not_gt
  cases impossible

/-- x.top.sep.dense-extension.solution, closing paragraph after step 8. -/
theorem emptyDense [TopologicalSpace X] (h : Dense (∅ : Set X)) : IsEmpty X := by
  constructor
  intro x
  obtain ⟨a, _, ha⟩ := dense_iff_inter_open.mp h univ isOpen_univ ⟨x, mem_univ x⟩
  exact ha

/-- x.top.sep.dense-extension, steps 1–8 and the Hausdorff check in the conclusion. -/
theorem exercise :
    (∀ (X : Type u) (Y : Type v) [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
      (A : Set X), Dense A → ∀ (f : A → Y) (g h : X → Y),
      Extension A f g → Extension A f h → g = h) ∧
    ((∀ U : Set Source, IsOpen U ↔ U = ∅ ∨ U = {true} ∨ U = univ) ∧
      (∀ U : Set Target, IsOpen U ↔ U = ∅ ∨ U = univ) ∧
      ∃ f : ({true} : Set Source) → Target, Dense ({true} : Set Source) ∧ Continuous f ∧
        ∃ g h : Source → Target, Extension _ f g ∧ Extension _ f h ∧
          (∀ x, g x = true) ∧ (∀ x, h x = x) ∧ g ≠ h) ∧
    ((∀ U : Set Bool, IsOpen U) ∧ T2Space Bool ∧
      ∃ f : ({0}ᶜ : Set ℝ) → Bool, Dense ({0}ᶜ : Set ℝ) ∧
        (∀ a, a.val < 0 → f a = false) ∧ (∀ a, 0 < a.val → f a = true) ∧
        Continuous f ∧ ¬ ∃ g : ℝ → Bool, Extension _ f g) := by
  refine ⟨?_, ⟨sourceOpens, targetOpens, ?_⟩, ⟨fun _ => isOpen_discrete _, ?_, ?_⟩⟩
  · intro X Y _ _ _ A ha f g h hg hh
    exact agree ha hg hh
  · obtain ⟨hf, hg, hh, hn⟩ := two
    exact ⟨fun _ => true, openPoint, hf, fun _ => true, fun x => x, hg, hh,
      fun _ => rfl, fun _ => rfl, fun e => hn (congrFun e false)⟩
  · constructor
    intro x y hxy
    exact ⟨{x}, {y}, isOpen_discrete _, isOpen_discrete _, rfl, rfl,
      disjoint_singleton.mpr hxy⟩
  · exact ⟨stepFunction, punctured, fun _ ha => ite_eq_left ha, fun _ ha => ite_eq_right ha.not_gt,
      stepContinuous, none⟩

end Arche.Lessons.Topology.DenseExtension
