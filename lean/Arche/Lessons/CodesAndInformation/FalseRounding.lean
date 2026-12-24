import Mathlib
import Arche.Lessons.FiniteChance.SourceCoding

namespace Arche.Lessons.CodesAndInformation.FalseRounding
open Finset Real
open FiniteChance.Space (Law E)
open FiniteChance.Entropy (info two gibbs)
open FiniteChance.SourceCoding (code cost kraft bits)
noncomputable section
def pairCode (x y : List Bool) : Prop := ¬ x <+: y ∧ ¬ y <+: x
def pairCost (x y : List Bool) : ℝ := 9/10 * x.length + 1/10 * y.length

private lemma rounded (p : ℝ) (hp : 0 < p) (n : ℕ) (hn : n ≠ 0)
    (lo : (2 : ℝ) ^ (n-1) < 1 / p) (hi : 1 / p ≤ (2 : ℝ)^n) :
    ⌈logb 2 (1 / p)⌉₊ = n := by
  rw [Nat.ceil_eq_iff hn, lt_logb_iff_rpow_lt (by norm_num) (by positivity),
    logb_le_iff_le_rpow (by norm_num) (by positivity), rpow_natCast, rpow_natCast]
  exact ⟨lo, hi⟩

/-- prob.codes.false-rounding.witness. Realize the two rounded lengths and beat their cost. -/
theorem counterexample :
    (9/10 : ℝ) + 1/10 = 1 ∧
    ⌈logb 2 (1 / (9/10))⌉₊ = 1 ∧ ⌈logb 2 (1 / (1/10))⌉₊ = 4 ∧
    pairCode [false] [true,false,false,false] ∧
    pairCost [false] [true,false,false,false] = 13/10 ∧
    pairCode [false] [true] ∧ pairCost [false] [true] = 1 ∧ (1 : ℝ) < 13/10 := by
  have first := rounded (9/10) (by norm_num) 1 (by decide) (by norm_num) (by norm_num)
  have second := rounded (1/10) (by norm_num) 4 (by decide) (by norm_num) (by norm_num)
  refine ⟨by norm_num, first, second, ?_, ?_, ?_, ?_, by norm_num⟩
  · unfold pairCode
    decide
  · norm_num [pairCost]
  · unfold pairCode
    decide
  · norm_num [pairCost]

open scoped Classical
variable {I : Type}

variable [Fintype I]

/-- prob.codes.false-rounding.witness. The ceiling bound and dyadic optimality. -/
theorem correction (p : Law I) (hp : ∀ i, 0 < p.w i) :
    let l := fun i => ⌈info (p.w i)⌉₊
    (∃ w, code univ l w) ∧ E p (fun i => l i) < E p (fun i => info (p.w i)) + 1 ∧
    ((∀ i, ∃ n, p.w i = cost n) → ∀ k w, code univ k w →
      E p (fun i => l i) ≤ E p (fun i => k i)) := by
  have lower : ∀ l w, code univ l w → E p (fun i => info (p.w i)) ≤ E p (fun i => l i) := by
    intro l w c
    have pos (i) : 0 < cost (l i) := by unfold cost; positivity
    simpa only [bits] using (gibbs p (fun i => cost (l i)) (fun i => (pos i).le)
      ((kraft l).mp ⟨w,c⟩) (fun i _ => pos i)).1
  let l i := ⌈info (p.w i)⌉₊
  have b (i) : cost (l i) ≤ p.w i := by
    have h : info (p.w i) ≤ info (cost (l i)) := by rw [bits]; exact Nat.le_ceil _
    rw [info, info, div_le_div_iff_of_pos_right two, neg_le_neg_iff] at h
    exact (log_le_log_iff (by unfold cost; positivity) (hp i)).mp h
  obtain ⟨w,c⟩ := (kraft l).mpr ((sum_le_sum fun i _ => b i).trans_eq p.total)
  refine ⟨⟨w,c⟩,?_,?_⟩
  rotate_left
  ·
    intro dy k v hv
    apply le_trans _ (lower k v hv)
    apply le_of_eq
    apply sum_congr rfl
    intro i _
    obtain ⟨n,h⟩ := dy i
    simp [h,bits]
  have ne : (univ : Finset I).Nonempty := by
    by_contra! h
    have t := p.total
    rw [h, sum_empty] at t
    norm_num at t
  rw [E, E, ← p.total, ← sum_add_distrib]
  apply sum_lt_sum_of_nonempty ne
  intro i hi
  have a : p.w i ≤ 1 := (single_le_sum (f := p.w) (fun j _ => p.pos j) hi).trans_eq p.total
  have u : 0 ≤ info (p.w i) := div_nonneg (neg_nonneg.mpr (log_nonpos (p.pos i) a)) two.le
  simpa [add_mul] using mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one u) (hp i)

end
end Arche.Lessons.CodesAndInformation.FalseRounding
