import Arche.Lessons.Astra.TopCellsLTopologyCategories1.Shared

noncomputable section
namespace Arche.Lessons.Astra.TopCellsLTopologyCategories1.Faces

open Set Topology
open Arche.Lessons.Singular Pairs Chains
open scoped unitInterval Topology.Homotopy
open Shared

universe u v
variable {X : Type u} [TopologicalSpace X] {x : X} {d n k : ℕ}

def sides (J : Set (Fin (d+1))) : Set (Δ (d+1)) := {y | ∃ i ∈ J, y.1 i = 0}

/-- Glue maps on any collection of faces once the values agree on overlaps. -/
theorem paste {Y : Type*} [TopologicalSpace Y] (J : Set (Fin (d+1)))
    (f : Fin (d+1) → C(Δ d,Y))
    (h : ∀ i ∈ J, ∀ j ∈ J, ∀ y : Δ (d+1), ∀ ei : y.1 i = 0, ∀ ej : y.1 j = 0,
      f i (erase i y ei) = f j (erase j y ej)) :
    ∃ b : C(sides J,Y), ∀ i ∈ J, ∀ y : sides J, ∀ e : y.1.1 i = 0,
      b y = f i (erase i y.1 e) := by
  let b (y : sides J) := f y.2.choose (erase _ y.1 y.2.choose_spec.2)
  have he (i) (hi : i ∈ J) (y : sides J) (e : y.1.1 i = 0) :
      b y = f i (erase i y.1 e) := h _ y.2.choose_spec.1 i hi y.1 _ e
  refine ⟨⟨b,?_⟩,he⟩
  let A (i : J) : Set (sides J) := {y | y.1.1 i.1 = 0}
  refine (locallyFinite_of_finite A).continuous (Set.eq_univ_of_forall fun y =>
    Set.mem_iUnion.mpr ⟨⟨_,y.2.choose_spec.1⟩,y.2.choose_spec.2⟩) (fun i => ?_) fun i => ?_
  · exact isClosed_eq ((continuous_apply i.1).comp
      (continuous_subtypeVal.comp continuous_subtypeVal)) continuous_const
  · rw [continuousOn_iff_continuous_domRestrict]
    have eq : (A i).domRestrict b = fun y => f i.1 (erase i.1 y.1.1 y.2) :=
      funext fun y => he i.1 i.2 y.1 y.2
    rw [eq]
    refine (f i.1).continuous.comp (Continuous.subtype_mk ?_ _)
    exact continuous_pi fun j => (continuous_apply (i.val.succAbove j)).comp
      (continuous_subtypeVal.comp (continuous_subtypeVal.comp continuous_subtypeVal))

lemma skip {i j : Fin (d+1)} (h : i ≤ j) (a : Fin d) :
    j.succ.succAbove (i.succAbove a) = i.castSucc.succAbove (j.succAbove a) := by
  simp only [Fin.succAbove]
  split_ifs <;> ext <;> simp only [Fin.lt_def,Fin.le_def,Fin.val_castSucc,Fin.val_succ] at * <;> omega

lemma two_faces {i j : Fin (d+1)} (h : i ≤ j) :
    (face j.succ).comp (face i) = (face i.castSucc).comp (face j) := by
  conv_lhs => rw [face,aff_face]
  conv_rhs => rw [face,aff_face]
  congr 1
  funext a
  exact congrArg corner (skip h a)

/-- Homotopies on simplices, with a time shared by all simplices of a given dimension. -/
abbrev Track (X : Type*) [TopologicalSpace X] (d : ℕ) :=
  C(Δ d,X) → C(Δ d,C(I,X))

def Fits (A : Track X d) (B : Track X (d+1)) :=
  ∀ (φ : C(Δ (d+1),X)) i y, B φ (face i y) = A (φ.comp (face i)) y

def Compatible : ∀ {d : ℕ}, Track X d → Prop
  | 0, _ => True
  | _+1, B => ∃ A, Fits A B

lemma overlap_lt (A : Track X d) (ha : Compatible A)
    (φ : C(Δ (d+1),X)) (i j : Fin (d+1)) (h : i < j)
    (y : Δ (d+1)) (ei : y.1 i = 0) (ej : y.1 j = 0) :
    A (φ.comp (face i)) (erase i y ei) = A (φ.comp (face j)) (erase j y ej) := by
  cases d with
  | zero => omega
  | succ d =>
    obtain ⟨P,hP⟩ := ha
    obtain ⟨i,rfl⟩ : ∃ a : Fin (d+1), i = a.castSucc :=
      ⟨i.castPred (Fin.ne_last_of_lt h), (Fin.castSucc_castPred _ _).symm⟩
    obtain ⟨j,rfl⟩ : ∃ a : Fin (d+1), j = a.succ :=
      ⟨j.pred (Fin.ne_zero_of_lt h), (Fin.succ_pred _ _).symm⟩
    have le := Fin.castSucc_lt_succ_iff.mp h
    have l : (erase i.castSucc y ei).1 j = 0 := by
      change y.1 (i.castSucc.succAbove j) = 0
      rw [Fin.succAbove_castSucc_of_le _ _ le,ej]
    have r : (erase j.succ y ej).1 i = 0 := by
      change y.1 (j.succ.succAbove i) = 0
      rw [Fin.succAbove_succ_of_le _ _ le,ei]
    have e : erase i _ r = erase j _ l :=
      Subtype.ext (funext fun a => congrArg y.1 (skip le a))
    conv_lhs => arg 2; rw [← restore _ _ l]
    conv_rhs => arg 2; rw [← restore _ _ r]
    rw [hP,hP,e,ContinuousMap.comp_assoc,ContinuousMap.comp_assoc,two_faces le]

theorem on_border (A : Track X d) (ha : Compatible A) (φ : C(Δ (d+1),X)) :
    ∃ b : C(rim (d+1),C(I,X)), ∀ (i : Fin (d+1)) y,
      b ⟨face i y,face_mem i y⟩ = A (φ.comp (face i)) y := by
  have E : sides (Set.univ : Set (Fin (d+1))) = rim (d+1) := by
    ext y; simp [sides,rim]
  obtain ⟨b,h⟩ := paste Set.univ (fun i => A (φ.comp (face i))) (by
    intro i _ j _ y ei ej
    rcases lt_trichotomy i j with l | rfl | l
    · exact overlap_lt A ha φ _ _ l y ei ej
    · rfl
    · exact (overlap_lt A ha φ _ _ l y ej ei).symm)
  refine ⟨b.comp (Homeomorph.setCongr E.symm).toContinuousMap,fun i y => ?_⟩
  exact (h i trivial _ (at_miss i y)).trans (congrArg (A _) (erase_face i y))
