import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.NormNum

namespace Arche.Lessons.Astra.ClaimsDevAnaPiecesQuestionTooStiff2.Exact

open Set intervalIntegral

/-- An affine piece through the two true endpoint values. -/
def Piece (u v : ℝ → ℝ) (a b : ℝ) : Prop :=
  v a = u a ∧ v b = u b ∧ ∃ m c : ℝ, EqOn v (fun x => m * x + c) (Icc a b)

/-- Use the characterization of the calculated polygon in
ana.pieces.string-exact (a): on each quarter it is the chord of u. -/
structure Solution (f u v : ℝ → ℝ) : Prop where
  load : ContinuousOn f (Icc 0 1)
  shape : ContDiffOn ℝ 2 u (Icc 0 1)
  equation : ∀ x ∈ Ioo (0 : ℝ) 1, -deriv (deriv u) x = f x
  left : u 0 = 0
  right : u 1 = 0
  first : Piece u v 0 (1/4)
  second : Piece u v (1/4) (1/2)
  third : Piece u v (1/2) (3/4)
  fourth : Piece u v (3/4) 1

private lemma piece_integral {u v : ℝ → ℝ} {a b : ℝ} (h : Piece u v a b)
    (hab : a ≤ b) : (∫ x in a..b, deriv v x) = u b - u a := by
  obtain ⟨ha, hb, m, c, line⟩ := h
  have smooth : ContDiff ℝ 1 (fun x : ℝ => m * x + c) := by fun_prop
  rw [integral_congr_Ioo_of_le hab ((line.mono Ioo_subset_Icc_self).deriv isOpen_Ioo),
    integral_deriv_of_contDiffOn_Icc smooth.contDiffOn hab, ← hb, ← ha,
    line (right_mem_Icc.mpr hab), line (left_mem_Icc.mpr hab)]

/-- A smooth shape with a double zero at every node. The load is minus
its second derivative, and linear interpolation gives the zero polygon. -/
private def bump (x : ℝ) : ℝ :=
  (x * (4*x - 1) * (2*x - 1) * (4*x - 3) * (x - 1)) ^ 2

private lemma zero_piece {a b : ℝ} (ha : bump a = 0) (hb : bump b = 0) :
    Piece bump (fun _ => 0) a b :=
  ⟨ha.symm, hb.symm, 0, 0, fun x _ => by simp⟩

theorem certificate :
    (∀ f u v, Solution f u v →
      v (1/2) = u (1/2) ∧ v (1/4) + v (3/4) = u (1/4) + u (3/4) ∧
      (∫ x in (1/4 : ℝ)..(1/2), deriv v x) = ∫ x in (1/4 : ℝ)..(1/2), deriv u x) ∧
    (∃ f u v, Solution f u v ∧ v (1/3) < u (1/3) ∧
      (∫ x in (0 : ℝ)..1, v x) < ∫ x in (0 : ℝ)..1, u x) := by
  constructor
  · intro f u v h
    refine ⟨h.second.2.1, congrArg₂ (· + ·) h.second.1 h.third.2.1, ?_⟩
    have hs : ContDiffOn ℝ 1 u (Icc (1/4) (1/2)) :=
      (h.shape.of_le (by norm_num)).mono (Icc_subset_Icc (by norm_num) (by norm_num))
    rw [piece_integral h.second (by norm_num), integral_deriv_of_contDiffOn_Icc hs (by norm_num)]
  · have hs : ContDiff ℝ 2 bump := by unfold bump; fun_prop
    have hd : ContDiff ℝ 1 (deriv bump) := hs.deriv'
    have hdd : ContDiff ℝ 0 (deriv (deriv bump)) := hd.deriv'
    have hp : 0 < bump (1/3) := by norm_num [bump]
    refine ⟨fun x => -deriv (deriv bump) x, bump, fun _ => 0, ?_, hp, ?_⟩
    · refine ⟨hdd.continuous.neg.continuousOn, hs.contDiffOn, fun _ _ => rfl, ?_, ?_,
        zero_piece ?_ ?_, zero_piece ?_ ?_, zero_piece ?_ ?_, zero_piece ?_ ?_⟩ <;>
        norm_num [bump]
    · exact integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
        continuousOn_const hs.continuous.continuousOn (fun x _ => sq_nonneg _)
        ⟨1/3, by norm_num, hp⟩

end Arche.Lessons.Astra.ClaimsDevAnaPiecesQuestionTooStiff2.Exact
