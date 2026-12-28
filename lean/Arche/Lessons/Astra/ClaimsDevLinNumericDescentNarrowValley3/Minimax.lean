import Arche.Lessons.Astra.ClaimsDevLinNumericDescentNarrowValley3.Count
import Arche.Lessons.Astra.ClaimsDevLinNumericDescentNarrowValley3.Nodes
namespace Arche.Lessons.Astra.ClaimsDevLinNumericDescentNarrowValley3.Minimax
open Polynomial Polynomial.Chebyshev Set
noncomputable section

def candidate (m L : ℝ) (k : ℕ) : ℝ[X] :=
  C ((T ℝ k).eval ((L+m)/(L-m)))⁻¹ *
    (T ℝ k).comp (C ((L+m)/(L-m)) - C (2/(L-m)) * X)

lemma formula (m L : ℝ) (k : ℕ) (t : ℝ) :
    (candidate m L k).eval t =
    (T ℝ k).eval ((L+m-2*t)/(L-m)) / (T ℝ k).eval ((L+m)/(L-m)) := by
  simp only [candidate, eval_mul, eval_C, eval_comp, eval_sub, eval_X]
  rw [show (L+m)/(L-m) - 2/(L-m)*t = (L+m-2*t)/(L-m) by ring]
  rw [div_eq_mul_inv _ ((T ℝ k).eval _), mul_comm]

lemma degree_bound (m L : ℝ) (k : ℕ) : (candidate m L k).natDegree ≤ k := by
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_comp, natDegree_T, Int.natAbs_natCast]
  refine (Nat.mul_le_mul_left k ?_).trans (Nat.mul_one k).le
  exact (natDegree_sub_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))

lemma attained (m L : ℝ) (hl : m < L) (Q : ℝ[X]) :
    ∃ N : ℝ, IsGreatest ((fun t => |Q.eval t|) '' Icc m L) N := by
  obtain ⟨t,ht,best⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hl.le)
    Q.continuous.abs.continuousOn
  refine ⟨_, ⟨t, ht, rfl⟩, ?_⟩
  rintro _ ⟨u,hu,rfl⟩
  exact best hu

lemma signed_gap {M y : ℝ} (hy : |y| < M) (i : ℕ) :
    0 < (-1:ℝ)^i * ((-1:ℝ)^i * M - y) := by
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hy
  rcases Nat.even_or_odd i with hi | hi
  · rw [hi.neg_one_pow]
    linarith
  · rw [hi.neg_one_pow]
    linarith

theorem certificate {m L : ℝ} {k : ℕ} (hm : 0 < m) (hl : m < L) (hk : 1 ≤ k) :
    let P := candidate m L k
    (∀ t, P.eval t =
      (T ℝ k).eval ((L+m-2*t)/(L-m)) / (T ℝ k).eval ((L+m)/(L-m))) ∧
    P.natDegree ≤ k ∧ P.eval 0 = 1 ∧
    ∃ M : ℝ, IsGreatest ((fun t => |P.eval t|) '' Icc m L) M ∧
      ∀ Q : ℝ[X], Q.natDegree ≤ k → Q.eval 0 = 1 →
        ∃ N : ℝ, IsGreatest ((fun t => |Q.eval t|) '' Icc m L) N ∧ M ≤ N := by
  intro P
  have evalP (t : ℝ) : P.eval t = Nodes.val m L k t := formula m L k t
  obtain ⟨norm, M, _, peak, inside, inc, alt⟩ := Nodes.nodes hm hl hk
  have start := (evalP 0).trans norm
  refine ⟨formula m L k, degree_bound m L k, start, M, ?_, ?_⟩
  · simp only [evalP]
    exact peak
  intro Q deg q0
  obtain ⟨N, best⟩ := attained m L hl Q
  refine ⟨N, best, ?_⟩
  by_contra! low
  refine Count.too_many (P-Q)
    ((natDegree_sub_le _ _).trans (max_le (degree_bound m L k) deg))
    (by rw [eval_sub,start,q0,sub_self]) (Nodes.point m L k)
    (hm.trans_le (inside 0 (Nat.zero_le k)).1) inc ?_
  intro i hi
  rw [eval_sub, evalP, alt i hi]
  exact signed_gap (lt_of_le_of_lt (best.2 ⟨_, inside i hi, rfl⟩) low) i

example (t : ℝ) : (candidate 1 3 1).eval t = 1 - t/2 := by
  rw [formula]
  norm_num
  ring

end
end Arche.Lessons.Astra.ClaimsDevLinNumericDescentNarrowValley3.Minimax
