import Arche.Lessons.Astra.TopLimitsOSmallGapsAnalysis2.Climbers

namespace Arche.Lessons.Astra.TopLimitsOSmallGapsAnalysis2.ShortWalk
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.TopLimitsOSmallGapsAnalysis2.Shared
open scoped Classical
variable {a b c d m M x y z u v t : ℝ} {D E H : Finset ℝ} {f g : ℝ → ℝ}
open Arche.Lessons.Astra.TopLimitsOSmallGapsAnalysis2.Pairs
open Arche.Lessons.Astra.TopLimitsOSmallGapsAnalysis2.Counts Arche.Lessons.Astra.TopLimitsOSmallGapsAnalysis2.Route Arche.Lessons.Astra.TopLimitsOSmallGapsAnalysis2.Graph
open Arche.Lessons.Astra.CombWalksOSmallGapsAnalysis1.OddPartner

/-! A walk can have its last vertex at an interior bend. In contrast,
the odd-partner lemma produces a path to the *other odd vertex*. -/

def slope (x : ℝ) := max x (2*x-1)
def cuts : Finset ℝ := {0,1,2}
def levels : Finset ℝ := {0,1,3}

lemma first : Next cuts 0 1 := by
  refine ⟨by simp [cuts], by simp [cuts], by norm_num, ?_⟩
  simp only [cuts,Finset.mem_insert,Finset.mem_singleton]
  rintro z (rfl|rfl|rfl) <;> norm_num

lemma last : Next cuts 1 2 := by
  refine ⟨by simp [cuts], by simp [cuts], by norm_num, ?_⟩
  simp only [cuts,Finset.mem_insert,Finset.mem_singleton]
  rintro z (rfl|rfl|rfl) <;> norm_num

lemma pieces {x y : ℝ} (k : Next cuts x y) : (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2) := by
  have e := k.left
  simp only [cuts,Finset.mem_insert,Finset.mem_singleton] at e
  rcases e with rfl|rfl|rfl
  · exact .inl ⟨rfl,k.unique first⟩
  · exact .inr ⟨rfl,k.unique last⟩
  · have l := k.lt
    have d := k.right
    simp only [cuts,Finset.mem_insert,Finset.mem_singleton] at d
    rcases d with rfl|rfl|rfl <;> linarith

lemma refined : Refined 0 2 slope cuts levels := by
  constructor
  · refine ⟨by simp [cuts],by simp [cuts],?_⟩
    simp only [cuts,Finset.mem_insert,Finset.mem_singleton]
    rintro x (rfl|rfl|rfl) <;> norm_num
  · intro x y k
    rcases pieces k with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨1,0,by norm_num,fun z hz => by
        rw [slope,max_eq_left (by linarith [hz.2])]; ring⟩
    · exact ⟨2,-1,by norm_num,fun z hz => by
        rw [slope,max_eq_right (by linarith [hz.1])]; ring⟩
  · intro x y k
    rcases pieces k with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> left <;>
      refine ⟨by norm_num [slope,levels],by norm_num [slope,levels],
        by norm_num [slope],?_⟩ <;>
      simp only [levels,Finset.mem_insert,Finset.mem_singleton] <;>
      rintro z (rfl|rfl|rfl) <;> norm_num [slope]

lemma valid : ContinuousOn slope (Icc 0 2) ∧ MapsTo slope (Icc 0 2) (Icc 0 3) ∧
    slope 0 = 0 ∧ slope 2 = 3 ∧ Broken 0 2 slope := by
  refine ⟨by unfold slope; fun_prop, ?_, by norm_num [slope], by norm_num [slope],
    cuts,refined.mesh,refined.straight⟩
  intro x hx
  exact ⟨hx.1.trans (le_max_left _ _),max_le (by linarith [hx.2]) (by linarith [hx.2])⟩

abbrev V := Vertex cuts cuts slope slope
def base : V := ⟨(⟨0,first.left⟩,⟨0,first.left⟩),rfl⟩
def bend : V := ⟨(⟨1,first.right⟩,⟨1,first.right⟩),rfl⟩
def summit : V := ⟨(⟨2,last.right⟩,⟨2,last.right⟩),rfl⟩
def R : V → V → Prop := edge

lemma separate (e : Label R) : tail R e ≠ head R e :=
  fun eq => (show slope (fst (tail R e)) < slope (fst (head R e)) from e.2.2.2).ne
    (congrArg (fun z => slope (fst z)) eq)

def G := adjacency (tail R) (head R) separate

lemma stops : bend ≠ summit ∧ ∃ w : G.Walk base bend, w.length = 1 := by
  have step : R base bend := ⟨.inl first,.inl first,
    by change slope 0 < slope 1; norm_num [slope]⟩
  have e : G.Adj base bend := ⟨⟨(base,bend),step⟩,.inl ⟨rfl,rfl⟩⟩
  refine ⟨fun h => ?_,.cons e .nil,rfl⟩
  exact (by norm_num : (1:ℝ) ≠ 2) (congrArg (fun v : V => fst v) h)
end
end Arche.Lessons.Astra.TopLimitsOSmallGapsAnalysis2.ShortWalk
