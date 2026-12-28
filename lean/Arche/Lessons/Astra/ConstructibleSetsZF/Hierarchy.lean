import Arche.Lessons.Astra.ConstructibleSetsZF.Shared

set_option autoImplicit false
namespace Arche.Lessons.Astra.ConstructibleSetsZF.Hierarchy
noncomputable section

open ZFSet FirstOrder Language Structure
open Arche.Lessons.ModelsOfSetTheory.Reflection
open Arche.Lessons.ModelsOfSetTheory
universe u
open Shared _root_.Order

/-- The definable subsets, using the language with membership and parameters in A. -/
def defs (A : ZFSet.{u}) := A.powerset.sep (Defined A)

lemma mem_defs {x A : ZFSet.{u}} : x ∈ defs A ↔ Defined A x := by
  rw [defs, mem_sep, mem_powerset]
  exact ⟨And.right,fun h => ⟨h.1,h⟩⟩

lemma whole (A : ZFSet.{u}) : Defined A A :=
  ⟨fun _ h => h, Dfb.congr (Dfb.const True) (fun v => iff_true_intro (v 0).2)⟩

lemma old {x A : ZFSet.{u}} (h : A.IsTransitive) (hx : x ∈ A) : Defined A x :=
  ⟨h x hx,Dfb.mem (DfbF.proj 0) (DfbF.const (Set.mem_univ (⟨x,hx⟩ : A)))⟩

/-- At every ordinal take the union of the definable power sets of earlier stages.
No monotonicity of the definable power set operation is required. -/
def L (o : Ordinal.{u}) : ZFSet.{u} :=
  ⋃ a : Set.Iio o, defs (L a)
termination_by o
decreasing_by exact a.property

lemma mem_L {x : ZFSet.{u}} {o : Ordinal.{u}} :
    x ∈ L o ↔ ∃ a < o, Defined (L a) x := by
  rw [L]
  simp [mem_defs]

lemma mono : Monotone L.{u} := by
  intro a b hab x hx
  obtain ⟨c,hc,d⟩ := mem_L.mp hx
  exact mem_L.mpr ⟨c,hc.trans_le hab,d⟩

lemma trans (o : Ordinal.{u}) : (L o).IsTransitive := by
  intro x hx y hy
  obtain ⟨a,ha,d⟩ := mem_L.mp hx
  exact mono ha.le (d.1 hy)

lemma next_L (a : Ordinal.{u}) (x : ZFSet.{u}) : x ∈ L (a+1) ↔ Defined (L a) x := by
  refine ⟨fun h => ?_,fun d => mem_L.mpr ⟨a,lt_add_one a,d⟩⟩
  obtain ⟨b,hb,d⟩ := mem_L.mp h
  rcases (le_of_lt_succ hb).eq_or_lt with rfl|e
  · exact d
  exact old (trans a) (mem_L.mpr ⟨b,e,d⟩)

theorem tower : Tower L.{u} where
  zero := by ext x; simp [mem_L]
  next := next_L
  cont := by
    intro l hl x
    refine ⟨fun h => ?_,fun ⟨a,ha,hx⟩ => mono ha.le hx⟩
    obtain ⟨a,ha,d⟩ := mem_L.mp h
    exact ⟨a+1,hl.succ_lt ha,(next_L a x).mpr d⟩
  tr := trans
  mono := mono
  self a := (next_L _ _).mpr (whole _)
  ne := ⟨⟨L 0,0+1,(next_L _ _).mpr (whole _)⟩⟩


end
end Arche.Lessons.Astra.ConstructibleSetsZF.Hierarchy
