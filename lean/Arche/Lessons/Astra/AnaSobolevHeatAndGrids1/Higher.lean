import Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.Shared
import Arche.Lessons.Multipliers.Weak

/-! Identify the entrywise conclusion with the multi-index definition of H². -/

noncomputable section
namespace Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.Higher

open Set Metric Filter Topology
open _root_.MeasureTheory Arche.Lessons.SobolevSpaces.Basic
open Arche.Lessons.SobolevSpaces.Dirichlet Shared
open scoped Classical ContDiff Gradient RealInnerProductSpace ENNReal
set_option maxHeartbeats 650000
open Arche.Lessons.Multipliers.Weak


variable {U : Set Plane} {F u : Scalar} {g : Vector}

lemma entries (r : Regular U F g) (i j : Fin 2) :
    ∃ a : Scalar, MemLp a 2 (volume.restrict U) ∧ WeakDeriv U i (fun x => g x j) a := by
  obtain ⟨a,b,c,ha,hb,hc,aa,ab,ba,bb,_⟩ := r
  fin_cases i <;> fin_cases j
  · exact ⟨_,ha,aa⟩
  · exact ⟨_,hb,ba⟩
  · exact ⟨_,hb,ab⟩
  · exact ⟨_,hc,bb⟩

lemma higher (h : HasGrad0 U 2 u g) (r : Regular U F g) : H 2 U u := by
  refine ⟨h.fun_mem, fun α k => ?_⟩
  unfold IsWeak pd
  rw [← word_length] at k ⊢
  generalize word α = w at k ⊢
  match w with
  | [] => exact ⟨u,h.fun_mem,fun φ _ => by simp [Dw]⟩
  | [i] =>
    refine ⟨fun x => g x i, memLp_apply h.grad_mem i, fun φ t => ?_⟩
    change (∫ x in U, partial' i φ x • u x) = (-1 : ℝ) ^ 1 • ∫ x in U, φ x • g x i
    simp only [smul_eq_mul, mul_comm (partial' i φ _), mul_comm (φ _), pow_one, neg_one_mul]
    exact h.weak i φ ⟨t.smooth,t.compact,t.sub⟩
  | [i,j] =>
    obtain ⟨a,m,e⟩ := entries r i j
    refine ⟨a,m,fun φ t => ?_⟩
    change (∫ x in U, partial' j (partial' i φ) x • u x) =
      (-1 : ℝ) ^ 2 • ∫ x in U, φ x • a x
    have q : IsTest U φ := ⟨t.smooth,t.compact,t.sub⟩
    simp only [smul_eq_mul, mul_comm (partial' j _ _), mul_comm (φ _),
      h.weak j _ (q.pderiv i), e φ q, neg_neg, neg_sq, one_pow, one_mul]
  | _ :: _ :: _ :: _ => simp at k

end Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.Higher
