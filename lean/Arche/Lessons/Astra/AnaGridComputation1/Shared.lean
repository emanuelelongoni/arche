import Mathlib
namespace Arche.Lessons.Astra.AnaGridComputation1.Shared
open MeasureTheory Set Real Filter Topology
noncomputable section

structure Solution (u : ℝ → ℝ → ℝ) (T M : ℝ) : Prop where
  space : ∀ t ∈ Icc 0 T, ContDiff ℝ 4 (fun x => u x t)
  time : ∀ x, ContDiffOn ℝ 2 (u x) (Icc 0 T)
  law : ∀ x t, t ∈ Icc 0 T →
    HasDerivWithinAt (u x) (iteratedDeriv 2 (fun y => u y t) x) (Icc 0 T) t
  boundX : ∀ x t, t ∈ Icc 0 T → |iteratedDeriv 4 (fun y => u y t) x| ≤ M
  boundT : ∀ x t, t ∈ Ioo 0 T → |iteratedDeriv 2 (u x) t| ≤ M

variable {u : ℝ → ℝ → ℝ} {T M : ℝ}

lemma fourth (f : ℝ → ℝ) (hf : ContDiff ℝ 4 f) (hb : ∀ x, |iteratedDeriv 4 f x| ≤ M)
    (x d : ℝ) (hd : d ≠ 0) :
    |f (x+d) - (f x + d*iteratedDeriv 1 f x + d^2/2*iteratedDeriv 2 f x +
      d^3/6*iteratedDeriv 3 f x)| ≤ M*d^4/24 := by
  have ne : x ≠ x+d := by exact fun h => hd (by linarith)
  obtain ⟨z,_,e⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 3) ne hf.contDiffOn
  have eq (i : ℕ) (hi : i ≤ 4) := iteratedDerivWithin_eq_iteratedDeriv
    (uniqueDiffOn_uIcc ne) (show ContDiffAt ℝ i f x from
      (hf.of_le (by exact_mod_cast hi)).contDiffAt) left_mem_uIcc
  rw [taylorWithinEval_succ _ 2, taylorWithinEval_succ _ 1, taylorWithinEval_succ _ 0,
    taylor_within_zero_eval, eq 1 (by decide), eq 2 (by decide), eq 3 (by decide)] at e
  norm_num [Nat.factorial, smul_eq_mul] at e
  have r : f (x+d) - (f x + d*iteratedDeriv 1 f x + d^2/2*iteratedDeriv 2 f x +
      d^3/6*iteratedDeriv 3 f x) = iteratedDeriv 4 f z*d^4/24 := by rw [iteratedDeriv_one]; linarith
  rw [r, abs_div, abs_mul, abs_of_nonneg (show 0 ≤ d^4 by positivity),
    abs_of_pos (show (0:ℝ) < 24 by norm_num)]
  gcongr
  exact hb z

lemma second (U : Solution u T M) (x t b : ℝ) (ht : t ∈ Icc 0 T) (hb : b ∈ Icc 0 T)
    (ne : t ≠ b) :
    |u x b - (u x t + (b-t)*iteratedDeriv 2 (fun y => u y t) x)| ≤ M*(b-t)^2/2 := by
  have sub := uIcc_subset_Icc ht hb
  obtain ⟨z,hz,e⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) ne
    ((U.time x).mono sub)
  have hz' : z ∈ Ioo 0 T := by
    exact ⟨lt_of_le_of_lt (le_min ht.1 hb.1) hz.1, lt_of_lt_of_le hz.2 (max_le ht.2 hb.2)⟩
  rw [taylorWithinEval_succ _ 0, taylor_within_zero_eval, iteratedDerivWithin_one,
    ((U.law x t ht).mono sub).derivWithin (uniqueDiffOn_uIcc ne _ left_mem_uIcc)] at e
  norm_num [Nat.factorial, smul_eq_mul] at e
  rw [e, abs_div, abs_mul, abs_of_nonneg (show 0 ≤ (b-t)^2 by positivity),
    abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  gcongr
  exact U.boundT x z hz'

lemma residual (U : Solution u T M) (x t b h : ℝ) (hh : 0 < h)
    (ht : t ∈ Icc 0 T) (hb : b ∈ Icc 0 T) (ne : t ≠ b) :
    |u x b - (u x t + (b-t)/h^2*(u (x+h) t - 2*u x t + u (x-h) t))| ≤
    M*(b-t)^2/2 + |b-t| * M*h^2/12 := by
  let f := fun y => u y t
  have aux := fourth f (U.space t ht) (fun y => U.boundX y t ht) x
  have right := abs_le.mp (aux h hh.ne')
  have left := abs_le.mp (aux (-h) (neg_ne_zero.mpr hh.ne'))
  rw [← sub_eq_add_neg] at left
  let r := f (x+h) - 2*f x + f (x-h) - h^2*iteratedDeriv 2 f x
  have er : |r| ≤ M*h^4/12 := by
    unfold r
    apply abs_le.mpr
    constructor <;> linarith
  have et := second U x t b ht hb ne
  have e : u x b - (u x t + (b-t)/h^2*(u (x+h) t - 2*u x t + u (x-h) t)) =
      u x b - (u x t + (b-t)*iteratedDeriv 2 f x) - (b-t)/h^2*r := by
    unfold r f
    field_simp
    ring
  rw [e]
  refine (abs_sub _ _).trans (add_le_add et ?_)
  rw [abs_mul, abs_div, abs_of_pos (sq_pos_of_pos hh)]
  apply (mul_le_mul_of_nonneg_left er (show 0 ≤ |b-t| / h^2 by positivity)).trans
  exact le_of_eq (by field_simp)

end
end Arche.Lessons.Astra.AnaGridComputation1.Shared
