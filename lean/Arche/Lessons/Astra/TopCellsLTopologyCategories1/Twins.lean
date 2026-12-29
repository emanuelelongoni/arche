import Arche.Lessons.Astra.TopCellsLTopologyCategories1.AddPieces

noncomputable section
namespace Arche.Lessons.Astra.TopCellsLTopologyCategories1.Twins

open Set Topology
open Arche.Lessons.Singular Pairs Chains
open scoped unitInterval Topology.Homotopy
open Shared Cones Fans Parts AddPieces

universe u v
variable {X : Type u} [TopologicalSpace X] {x : X} {d n k : ℕ}

/-- Repeating vertex i gives a simplex with exactly two specified
adjacent faces. On all other faces the map factors through the rim. -/
def repeatVertex (i : Fin (n+2)) : C(Δ (n+3),Δ (n+2)) :=
  aff (convex_splx _) (fun j => corner (i.predAbove j))

lemma repeat_first (i : Fin (n+2)) : (repeatVertex i).comp (face i.castSucc) =
    ContinuousMap.id _ := by
  rw [repeatVertex,aff_face]
  simpa only [Function.comp_def,Fin.predAbove_succAbove] using aff_id (n+2)

lemma repeat_second (i : Fin (n+2)) : (repeatVertex i).comp (face i.succ) =
    ContinuousMap.id _ := by
  have e (k) : i.predAbove (i.succ.succAbove k) = k :=
    Fin.succAbove_right_injective (Fin.succ_succAbove_predAbove (Fin.succAbove_ne i.succ k))
  rw [repeatVertex,aff_face]
  simp only [Function.comp_def,e,aff_id]

lemma repeat_only {i : Fin (n+2)} {j k : Fin (n+3)}
    (l : j ≠ i.castSucc) (r : j ≠ i.succ) (e : i.predAbove j = i.predAbove k) : j = k := by
  by_cases a : k = i.castSucc
  · have m : k ≠ i.succ := by rw [a]; exact Fin.castSucc_lt_succ.ne
    exact (Fin.succ_succAbove_predAbove r).symm.trans
      ((congrArg i.succ.succAbove e).trans (Fin.succ_succAbove_predAbove m))
  exact (Fin.succAbove_predAbove l).symm.trans
    ((congrArg i.castSucc.succAbove e).trans (Fin.succAbove_predAbove a))

lemma repeat_other {i : Fin (n+2)} {j : Fin (n+3)}
    (l : j ≠ i.castSucc) (r : j ≠ i.succ) (z : Δ (n+2)) :
    repeatVertex i (face j z) ∈ rim _ := by
  refine ⟨i.predAbove j,?_⟩
  change (((repeatVertex i).comp (face j)) z).1 _ = _
  rw [repeatVertex,aff_face]
  simp only [aff,corner,Function.comp_apply,ContinuousMap.coe_mk,Finset.sum_apply,Pi.smul_apply,
    Pi.single_apply,smul_eq_mul]
  exact Finset.sum_eq_zero fun k _ => by
    rw [ite_eq_right (fun m => Fin.ne_succAbove j k (repeat_only l r m)),mul_zero]

def copies (i : Fin (n+2)) (v : Disk x (n+2)) (k : Fin (n+3)) :=
  if k = i.castSucc ∨ k = i.succ then v else emptyDisk x _

lemma copy_face (i : Fin (n+2)) (v : Disk x (n+2)) (k : Fin (n+3)) :
    (v.1.comp (repeatVertex i)).comp (face k) = (copies i v k).1 := by
  rw [ContinuousMap.comp_assoc,copies]
  split
  · rename_i h
    rcases h with rfl | rfl <;> simp only [repeat_first,repeat_second,ContinuousMap.comp_id]
  · rename_i h
    exact ContinuousMap.ext fun y => v.2 _ (repeat_other (not_or.mp h).1 (not_or.mp h).2 y)

variable (T : Chart (n+1)) (v : Disk x (n+2))

lemma first (i : Fin (n+2)) :
    piClass T (single i.castSucc i.succ v) = piClass T v := by
  have h := adjacent T i.castSucc (copies i v) i.succ _ (copy_face i v)
    (fun k a b => by simp [copies,a,b])
  simpa [copies] using h.symm

lemma second (i : Fin (n+2)) :
    piClass T (single i.succ i.castSucc v) = piClass T v := by
  have h := adjacent T i.succ (copies i v) i.castSucc _ (copy_face i v)
    (fun k a b => by simp [copies,a,b])
  simpa [copies] using h.symm

/-- Two consecutive nonconstant pieces from a repeated vertex cancel.
This determines the orientation signs without making a choice of basis. -/
lemma cancellation (i : Fin (n+2)) (hi : i ≠ 0) :
    symb T (single 0 i.castSucc v) + symb T (single 0 i.succ v) = 0 := by
  have e := relation T 0 (copies i v) _ (copy_face i v)
  have a : (0 : Fin (n+3)) ≠ i.castSucc := fun e => hi (Fin.ext (congrArg (fun z : Fin (n+3) => z.val) e.symm))
  have b : (0 : Fin (n+3)) ≠ i.succ := Ne.symm (Fin.succ_ne_zero i)
  have s : ({i.castSucc,i.succ} : Finset _) ⊆ Finset.univ.erase (0 : Fin (n+3)) := by
    intro k hk
    simp at hk
    rcases hk with rfl | rfl <;> simp [Ne.symm a,Ne.symm b]
  rw [← Finset.sum_subset s (fun k _ m => by
    have q : ¬ (k = i.castSucc ∨ k = i.succ) := by simpa using m
    rw [show copies i v k = emptyDisk x _ from ite_eq_right q,single_empty,symb_null])] at e
  have m : i.castSucc ≠ i.succ := Fin.castSucc_lt_succ.ne
  simpa [copies,a,b,m,symb_null] using e.symm
