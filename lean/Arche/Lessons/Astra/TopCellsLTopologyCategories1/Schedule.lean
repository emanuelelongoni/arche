import Arche.Lessons.Astra.TopCellsLTopologyCategories1.Faces
import Arche.Lessons.Cells.Skeleton

noncomputable section
namespace Arche.Lessons.Astra.TopCellsLTopologyCategories1.Schedule

open Set Topology
open Arche.Lessons.Singular Pairs Chains
open scoped unitInterval Topology.Homotopy
open Shared Faces Arche.Lessons.Cells.Complex

universe u v
variable {X : Type u} [TopologicalSpace X] {x : X} {d n k : ℕ}

/-- The extension lemma for a simplex, transported from the one-ball
step of the homotopy extension theorem. -/
theorem fill (φ : C(Δ (d+1),X)) (b : C(rim (d+1), C(I,X)))
    (hb : ∀ y, b y 0 = φ y.1) :
    ∃ B : C(Δ (d+1),C(I,X)), (∀ y : rim (d+1), B y.1 = b y) ∧ ∀ y, B y 0 = φ y := by
  obtain ⟨θ,h⟩ := ball_chart d
  let c : C(S d,C(I,X)) := ⟨fun z => b ⟨θ z.1,(h _).mpr z.2⟩,by fun_prop⟩
  obtain ⟨G,he,h0⟩ := Arche.Lessons.Cells.Skeleton.fill_ball
    (φ.comp θ.toContinuousMap) c (fun z => hb _)
  refine ⟨G.comp θ.symm.toContinuousMap,fun y => ?_,fun y =>
    (h0 _).trans (congrArg φ (θ.apply_symm_apply y))⟩
  have e : ‖(θ.symm y.1).1‖ = 1 := (h _).mp (by simp [y.2])
  exact (he ⟨_,e⟩).trans (congrArg b (Subtype.ext (θ.apply_symm_apply _)))

def mid (a : ℝ) : ℝ := (1 + a) / 2

lemma mid_lt {a : ℝ} (h : a < 1) : mid a < 1 := by unfold mid; linarith
lemma lt_mid {a : ℝ} (h : a < 1) : a < mid a := by unfold mid; linarith

/-- Leave the clock alone until a. Run the rest of the first homotopy
at double speed, then the second, and stop before time one. -/
theorem append {Y : Type*} [TopologicalSpace Y] [LocallyCompactSpace Y] {f g h : C(Y,X)}
    (F : f.Homotopy g) {Z : Set Y} (G : g.HomotopyRel h Z)
    {a : ℝ} (ha : 0 ≤ a) (la : a < 1)
    (hf : ∀ y ∈ Z, ∀ t : I, a ≤ (t : ℝ) → F (t,y) = g y) :
    ∃ B : C(Y,C(I,X)), (∀ y, B y 0 = f y) ∧
      (∀ y, ∀ t : I, mid (mid a) ≤ (t : ℝ) → B y t = h y) ∧
      (∀ y ∈ Z, ∀ t : I, B y t = F (t,y)) := by
  let b := mid a
  let c := mid b
  have ab : a < b := lt_mid la
  have bc : b < c := lt_mid (mid_lt la)
  let s (t : I) := (t : ℝ) + max ((t : ℝ) - a) 0
  let r (t : I) := ((t : ℝ) - b) / (c - b)
  let U (p : Y × I) := F.extend (s p.2) p.1
  let V (p : Y × I) := G.toHomotopy.extend (r p.2) p.1
  have cu : Continuous U := by unfold U s; fun_prop
  have cv : Continuous V := by unfold V r; fun_prop
  let R (p : Y × I) := if (p.2:ℝ) ≤ b then U p else V p
  have eq (p : Y × I) (e : (p.2:ℝ) = b) : U p = V p := by
    have e1 : 1 ≤ s p.2 := by
      unfold s; rw [e, max_eq_left (sub_nonneg.mpr ab.le)]
      unfold b mid; linarith
    have e2 : r p.2 ≤ 0 := by simp [r,e]
    exact (F.extend_apply_of_one_le e1 _).trans (G.toHomotopy.extend_apply_of_le_zero e2 _).symm
  have cr : Continuous R := by
    apply Continuous.if_le cu cv (by fun_prop) continuous_const
    exact eq
  refine ⟨(⟨R,cr⟩ : C(Y × I,X)).curry,fun y => ?_,fun y t ht => ?_,fun y hy t => ?_⟩
  · have e : s 0 ≤ 0 := by simp [s,ha]
    exact (ite_eq_left (show ((0:I):ℝ) ≤ b from ha.trans ab.le)).trans
      (F.extend_apply_of_le_zero e _)
  · have e : 1 ≤ r t := (one_le_div (sub_pos.mpr bc)).mpr (by change c - b ≤ (t:ℝ) - b; gcongr)
    change R (y,t) = _
    unfold R
    rw [ite_eq_right (not_le.mpr (bc.trans_le ht))]
    exact G.toHomotopy.extend_apply_of_one_le e _
  · change R (y,t) = _
    by_cases ta : (t:ℝ) ≤ a
    · have e : s t = t := by simp [s,max_eq_right (sub_nonpos.mpr ta)]
      simp only [R,ite_eq_left (ta.trans ab.le),U,e,F.extend_apply_coe]
    have at' := (not_le.mp ta).le
    rw [hf y hy t at']
    unfold R
    split
    · have at'' : a ≤ s t := at'.trans (le_add_of_nonneg_right (le_max_right _ _))
      rcases le_total 1 (s t) with m | m
      · exact F.extend_apply_of_one_le m _
      · let u : I := ⟨_,ha.trans at'',m⟩
        exact (F.extend_apply_coe u y).trans (hf _ hy _ at'')
    · unfold V
      exact G.eq_fst (projIcc 0 1 zero_le_one (r t)) hy
