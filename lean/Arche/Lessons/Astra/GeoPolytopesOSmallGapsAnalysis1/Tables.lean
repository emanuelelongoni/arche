import Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Golden

/-! Finite checks for the coordinate models. Each corner entry records the vertex, its two neighbours in this polygon and the two other polygons across those sides. -/

noncomputable section
namespace Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Tables

open Set Function Module
open scoped Real RealInnerProductSpace EuclideanGeometry
open Arche.Lessons.Polytopes
open Arche.Lessons.Polytopes.Shared Faces Football Sections Shared2 TwoDescriptions
open Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1 Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Geometry FacetList Regular Panels Rims Golden


abbrev Entry (n m : ℕ) := Fin n × Fin n × Fin n × Fin m × Fin m

structure Data (n m : ℕ) where
  pt : Fin n → Triple
  pole : Fin m → Triple
  level : Pair
  rim : Fin m → List (Entry n m)

variable {n m p q : ℕ} {a b : Pair} {s : ℝ} (D : Data n m)

def row (f) := (D.rim f).map Prod.fst

def stepOK (a : Pair) (f : Fin m) (i j : Fin n) (g : Fin m) : Bool :=
  decide (i ≠ j ∧ j ∈ row D f ∧ square (D.pt i) (D.pt j) = a ∧
    g ≠ f ∧ i ∈ row D g ∧ j ∈ row D g)

def ok (a b : Pair) (f : Fin m) (e : Entry n m) : Bool :=
  let (i,j,k,g,l) := e
  decide (j ≠ k ∧ stepOK D a f i j g = true ∧ stepOK D a f i k l = true ∧
    square (D.pt j) (D.pt k) = b)

structure Verified (p q : ℕ) (a b : Pair) : Prop where
  many : 0 < m ∧ 3 ≤ p ∧ p < n ∧ positive D.level = true
  exposed : ∀ i j, i ≠ j →
    positive (minus (product (D.pt i) (D.pt i)) (product (D.pt i) (D.pt j))) = true
  supports : ∀ f i, if i ∈ row D f then product (D.pole f) (D.pt i) = D.level
    else positive (minus D.level (product (D.pole f) (D.pt i))) = true
  lengths : ∀ f, (row D f).Nodup ∧ (row D f).length = p
  separate : ∀ f g, f = g ∨ (row D f).any (fun i => decide (i ∉ row D g)) = true
  count : ∀ i, ((List.finRange m).filter (fun f => decide (i ∈ row D f))).length = q
  sides : ∀ f, (D.rim f).all (ok D a b f) = true

theorem list_card {k : ℕ} {l : List (Fin k)} (h : l.Nodup) :
    {i | i ∈ l}.ncard = l.length := by
  have e : {i | i ∈ l} = (↑l.toFinset : Set (Fin k)) := by ext; simp
  rw [e,ncard_coe_finset,List.toFinset_card_of_nodup h]

def normal (f) := (value D.level)⁻¹ • vec (D.pole f)

variable {D} (v : Verified D p q a b)
include v in
theorem level (f i) : ⟪normal D f,vec (D.pt i)⟫ ≤ 1 ∧
    (⟪normal D f,vec (D.pt i)⟫ = 1 ↔ i ∈ row D f) := by
  have l := positivity_test v.many.2.2.2
  have h := v.supports f i
  rw [normal,real_inner_smul_left,Golden.inner]
  split at h
  · rename_i hi
    rw [h,inv_mul_cancel₀ l.ne']
    exact ⟨le_rfl,iff_of_true rfl hi⟩
  · rename_i hi
    have r := positivity_test h
    rw [value_minus] at r
    have e : (value D.level)⁻¹ * value (product (D.pole f) (D.pt i)) < 1 := by
      rw [inv_mul_lt_iff₀ l,mul_one]; linarith
    exact ⟨e.le,iff_of_false e.ne hi⟩

def layout (v : Verified D p q a b) : Layout n m p where
  x i := vec (D.pt i)
  c := normal D
  row f := {i | i ∈ row D f}
  several := v.many.1
  polygon := v.many.2.1
  proper := v.many.2.2.1
  peak i j d := by
    have h := positivity_test (v.exposed i j d)
    rw [value_minus] at h
    rw [Golden.inner,Golden.inner]
    exact sub_pos.mp h
  bound f i := (level v f i).1
  hit f i := (level v f i).2
  size f := (list_card (v.lengths f).1).trans (v.lengths f).2
  distinct := by
    intro f g h
    rcases v.separate f g with e|e
    · exact e
    obtain ⟨i,hi,ne⟩ := List.any_eq_true.mp e
    exact (of_decide_eq_true ne ((Set.ext_iff.mp h i).mp hi)).elim

theorem column (v : Verified D p q a b) (i : Fin n) :
    {f | i ∈ (layout v).row f}.ncard = q := by
  let l := (List.finRange m).filter (fun f => decide (i ∈ row D f))
  have eq : {f | i ∈ (layout v).row f} = {f | f ∈ l} := by
    ext f
    change i ∈ row D f ↔ f ∈ l
    simp [l,List.mem_finRange]
  rw [eq,list_card ((List.nodup_finRange m).filter _)]
  exact v.count i

theorem links (v : Verified D p q a b) (sa : value a = s ^ 2)
    (sb : value b = chord p s) : Links (layout v) s := by
  have good {f i j g} (h : stepOK D a f i j g = true) : Step (layout v) s f i j := by
    obtain ⟨d,hj,e,dg,h1,h2⟩ := of_decide_eq_true h
    refine ⟨d,hj,?_,g,dg,h1,h2⟩
    exact (Golden.dist_sq _ _).trans ((congrArg value e).trans sa)
  intro f i hi
  change i ∈ (D.rim f).map Prod.fst at hi
  obtain ⟨⟨u,j,k,g,l⟩,mem,e⟩ := List.mem_map.mp hi
  change u = i at e
  subst u
  have ok' := List.all_eq_true.mp (v.sides f) _ mem
  obtain ⟨ne,a1,a2,e⟩ := of_decide_eq_true ok'
  exact ⟨j,k,ne,good a1,good a2,(Golden.dist_sq _ _).trans ((congrArg value e).trans sb)⟩

theorem realize (v : Verified D p q a b) (pos : 0 < s) (sa : value a = s ^ 2)
    (sb : value b = chord p s) : Realizes (range fun i => vec (D.pt i)) p q s :=
  realizes (layout v) pos (links v sa sb) (column v)

end Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Tables
