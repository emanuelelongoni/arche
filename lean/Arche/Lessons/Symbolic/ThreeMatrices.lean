import Arche.Lessons.Symbolic.Perron
import Arche.Lessons.Symbolic.StrongShift

/-! Three edge shifts with the entropy `ln 2`, of which exactly two are conjugate. -/

open Set Matrix
open Arche.Lessons.Symbolic.Subshift Arche.Lessons.Symbolic.Graph Arche.Lessons.Symbolic.Language
open Arche.Lessons.Symbolic.Perron Arche.Lessons.Symbolic.StrongShift
namespace Arche.Lessons.Symbolic.ThreeMatrices

def K : Matrix (Fin 1) (Fin 1) ℕ := !![2]
def M : Matrix (Fin 2) (Fin 2) ℕ := !![1, 1; 1, 1]
def N : Matrix (Fin 2) (Fin 2) ℕ := !![1, 2; 1, 0]

/-- Step 1: a positive column that the matrix multiplies by `2`. -/
theorem entropies : entropy (edgeShift K) = Real.log 2 ∧ entropy (edgeShift M) = Real.log 2 ∧
    entropy (edgeShift N) = Real.log 2 := by
  refine ⟨((perron K).2 (fun i => ⟨0, by fin_cases i; decide⟩)
      (fun j => ⟨0, by fin_cases j; decide⟩)).2.2.1 2 ![1] ?_ ?_,
    ((perron M).2 (fun i => ⟨0, by fin_cases i <;> decide⟩)
      (fun j => ⟨0, by fin_cases j <;> decide⟩)).2.2.1 2 ![1, 1] ?_ ?_,
    ((perron N).2 (fun i => ⟨0, by fin_cases i <;> decide⟩)
      (fun j => ⟨0, by fin_cases j <;> decide⟩)).2.2.1 2 ![2, 1] ?_ ?_⟩
  · intro i; fin_cases i; simp
  · ext i; fin_cases i; simp [K, mulVec, dotProduct]
  · intro i; fin_cases i <;> simp
  · ext i; fin_cases i <;> norm_num [M, mulVec, dotProduct, Fin.sum_univ_two]
  · intro i; fin_cases i <;> simp
  · ext i; fin_cases i <;> norm_num [N, mulVec, dotProduct, Fin.sum_univ_two]

/-- Step 2: `RS = K` and `SR = M`. -/
theorem firstTwo : Conjugate (edgeShift K) (edgeShift M) :=
  (strongShift K M (Elementary.strong ⟨!![1, 1], !![1; 1], by decide, by decide⟩)).1

/-- Step 3: a conjugacy carries fixed points to fixed points. -/
theorem fixed_eq {A B : Type} {X : Set (Seq A)} {Y : Set (Seq B)} (hX : IsSubshift X)
    (h : Conjugate X Y) :
    {x ∈ X | shift^[1] x = x}.ncard = {y ∈ Y | shift^[1] y = y}.ncard := by
  obtain ⟨φ, hh, hc⟩ := h
  have key (x : X) : shift (φ x).1 = (φ x).1 ↔ shift x.1 = x.1 := by
    rw [← hc x (shift_mem hX x.2)]
    refine ⟨fun e => congrArg Subtype.val (hh.injective (Subtype.ext e)), fun e => ?_⟩
    exact congrArg (fun z => (φ z).1) (Subtype.ext e)
  refine ncard_congr (fun x hx => (φ ⟨x, hx.1⟩).1) (fun x hx => ⟨(φ _).2, (key ⟨x, hx.1⟩).mpr hx.2⟩)
    (fun x y hx hy e => congrArg Subtype.val (hh.injective (Subtype.ext e))) fun y hy => ?_
  obtain ⟨x, e⟩ := hh.surjective ⟨y, hy.1⟩
  have e' : (φ x).1 = y := congrArg Subtype.val e
  exact ⟨x.1, ⟨x.2, (key x).mp (e'.symm ▸ hy.2)⟩, e'⟩

theorem fixedPoints : {x ∈ edgeShift K | shift^[1] x = x}.ncard = 2 ∧
    {x ∈ edgeShift M | shift^[1] x = x}.ncard = 2 ∧
    {x ∈ edgeShift N | shift^[1] x = x}.ncard = 1 := by
  rw [((perron K).1 1 le_rfl).2, ((perron M).1 1 le_rfl).2, ((perron N).1 1 le_rfl).2]
  decide

/-- x.top.symbolic.three-matrices.solution, both parts. -/
theorem threeMatrices :
    (entropy (edgeShift K) = Real.log 2 ∧ entropy (edgeShift M) = Real.log 2 ∧
      entropy (edgeShift N) = Real.log 2) ∧
    Conjugate (edgeShift K) (edgeShift M) ∧
    ¬ Conjugate (edgeShift K) (edgeShift N) ∧ ¬ Conjugate (edgeShift M) (edgeShift N) := by
  obtain ⟨a, b, c⟩ := fixedPoints
  refine ⟨entropies, firstTwo, fun h => ?_, fun h => ?_⟩
  · exact absurd (a.symm.trans ((fixed_eq (walks_isSubshift _ _) h).trans c)) (by decide)
  · exact absurd (b.symm.trans ((fixed_eq (walks_isSubshift _ _) h).trans c)) (by decide)

end Arche.Lessons.Symbolic.ThreeMatrices
