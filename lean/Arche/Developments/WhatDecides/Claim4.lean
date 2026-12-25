import Arche.Developments.ThereAndBack.Claim2
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.Instances.Rat
import Mathlib.Topology.Sequences

set_option autoImplicit false

namespace Arche.Developments.WhatDecides.Claim4

open CategoryTheory Filter Topology
open Arche.Lessons.Category.ConcreteCategories Arche.Developments.ThereAndBack.Claim2

universe u

/-!
Certificate for the claim `m4` of `dev.cat.cancel.iso-criteria.what-decides`, the answer to "The fractions
among the real numbers".

`Obj K` is the category whose arrows are the allowed maps between sets with structure, and `f.fn` is the
map of the arrow `f`. `TopCat` is the category of topological spaces and continuous maps. Mathlib's
`f ≫ g` is the prose `g ∘ f`.
-/

/-- A set with a distance. -/
structure MetricOb where
  T : Type u
  [str : MetricSpace T]
attribute [instance] MetricOb.str

/-- Sets with a distance, with the continuous maps. -/
theorem metric : IsConcrete MetricOb.T.{u} fun _ _ f => Continuous f :=
  ⟨fun _ => continuous_id, fun _ _ _ _ _ hf hg => hg.comp hf⟩

/-- The inclusion of the rational numbers in the real numbers, between sets with a distance. -/
def fractions : (⟨⟨ℚ⟩⟩ : Obj metric.{0}) ⟶ ⟨⟨ℝ⟩⟩ :=
  arrow (fun q : ℚ => (q : ℝ)) Rat.continuous_coe_real

/-- The same inclusion between topological spaces. -/
def fractionsTop : TopCat.of ℚ ⟶ TopCat.of ℝ := TopCat.ofHom ⟨fun q => (q : ℝ), Rat.continuous_coe_real⟩

/-- Every real number is the limit of a sequence of rational numbers. -/
theorem sequence (x : ℝ) : ∃ q : ℕ → ℚ, Tendsto (fun n => (q n : ℝ)) atTop (𝓝 x) := by
  obtain ⟨y, hy, lim⟩ := mem_closure_iff_seq_limit.1 (Rat.denseRange_cast (𝕜 := ℝ) x)
  choose q hq using hy
  exact ⟨q, by simpa only [hq] using lim⟩

/-- The argument of the answer: `u(qₙ)` and `v(qₙ)` are the same sequence, and it has at most one limit. -/
theorem decided {Y : Type*} [MetricSpace Y] {u v : ℝ → Y} (hu : Continuous u) (hv : Continuous v)
    (h : ∀ q : ℚ, u q = v q) : u = v := by
  funext x
  obtain ⟨q, lim⟩ := sequence x
  have a : Tendsto (fun n => u (q n)) atTop (𝓝 (u x)) := (hu.tendsto x).comp lim
  have b : Tendsto (fun n => v (q n)) atTop (𝓝 (v x)) := (hv.tendsto x).comp lim
  simp only [h] at a
  exact tendsto_nhds_unique a b

/-- Two points, blue and gold. -/
inductive Colour
  | blue
  | gold

/-- Only the empty set and the whole are open. -/
instance : TopologicalSpace Colour := ⊤

theorem any_continuous {X : Type*} [TopologicalSpace X] (f : X → Colour) : Continuous f :=
  continuous_top

/-- All numbers blue. -/
def allBlue : TopCat.of ℝ ⟶ TopCat.of Colour := TopCat.ofHom ⟨fun _ => .blue, any_continuous _⟩

open Classical in
/-- Only the rational numbers blue, and the others gold. -/
noncomputable def someBlue : TopCat.of ℝ ⟶ TopCat.of Colour :=
  TopCat.ofHom ⟨fun x => if ∃ q : ℚ, (q : ℝ) = x then .blue else .gold, any_continuous _⟩

theorem someBlue_rat (q : ℚ) : someBlue (q : ℝ) = Colour.blue := by
  classical exact ite_eq_left ⟨q, rfl⟩

theorem someBlue_irrational (x : ℝ) (h : ¬ ∃ q : ℚ, (q : ℝ) = x) : someBlue x = Colour.gold := by
  classical exact ite_eq_right h

/-- The claim `m4`. -/
theorem certificate :
    -- continuous maps to a metric space are decided by the rational numbers
    (∀ (Y : Type u) [MetricSpace Y] (f g : ℝ → Y), Continuous f → Continuous g →
      (∀ q : ℚ, f q = g q) → f = g) ∧
    (∀ q : ℚ, fractions.fn q = (q : ℝ)) ∧ Epi fractions ∧
    -- the space with two points in which only the empty set and the whole are open
    (∀ c : Colour, c = .blue ∨ c = .gold) ∧ Colour.blue ≠ .gold ∧
    (∀ U : Set Colour, IsOpen U ↔ U = ∅ ∨ U = Set.univ) ∧
    (∀ (X : Type u) [TopologicalSpace X] (f : X → Colour), Continuous f) ∧
    -- in the category of all topological spaces the inclusion is not epic
    (∀ q : ℚ, fractionsTop q = (q : ℝ)) ∧
    fractionsTop ≫ allBlue = fractionsTop ≫ someBlue ∧ allBlue ≠ someBlue ∧
    ¬ Epi fractionsTop := by
  have same : fractionsTop ≫ allBlue = fractionsTop ≫ someBlue := by
    apply ConcreteCategory.hom_ext
    intro q
    exact (someBlue_rat q).symm
  have ne : allBlue ≠ someBlue := by
    intro h
    have e : allBlue (√2 : ℝ) = someBlue (√2 : ℝ) := by rw [h]
    change Colour.blue = _ at e
    rw [someBlue_irrational _ fun ⟨q, hq⟩ => irrational_sqrt_two ⟨q, hq⟩] at e
    cases e
  refine ⟨fun Y _ f g => decided, fun _ => rfl, ⟨fun a b h => Arrow.eq fun x => ?_⟩,
    fun c => by cases c <;> simp, by simp, TopologicalSpace.isOpen_top_iff,
    fun X _ => any_continuous, fun _ => rfl, same, ne, fun h => ne (h.left_cancellation _ _ same)⟩
  exact congrFun (decided a.adm b.adm fun q => congrFun (congrArg Arrow.fn h) q) x

end Arche.Developments.WhatDecides.Claim4
