import Mathlib
namespace Arche.Lessons.Astra.ClaimsNearest1.Nonearest
open Set Polynomial
noncomputable section

def f (x : ℝ) := |x - 1/2|
def loss (p : ℝ[X]) := ∫ x in (0:ℝ)..1, (f x - p.eval x)^2

lemma differs (p : ℝ[X]) : ∃ x ∈ Icc (0:ℝ) 1, p.eval x ≠ f x := by
  by_contra! h
  have he : p = C (1/2) - X := by
    apply eq_of_infinite_eval_eq
    apply (Ioo_infinite (by norm_num : (0:ℝ) < 1/2)).mono
    intro x hx
    change p.eval x = _
    rw [h x ⟨hx.1.le,by linarith [hx.2]⟩, f, abs_of_neg (by linarith [hx.2])]
    simp
  specialize h 1 ⟨zero_le_one, le_rfl⟩
  norm_num [he, f] at h

lemma pos (p : ℝ[X]) : 0 < loss p := by
  obtain ⟨x,hx,he⟩ := differs p
  exact intervalIntegral.integral_pos zero_lt_one (by unfold f; fun_prop)
    (fun _ _ => sq_nonneg _) ⟨x,hx,sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm he))⟩

theorem certificate : ¬ ∃ p : ℝ[X], ∀ q : ℝ[X], loss p ≤ loss q := by
  rintro ⟨p,hp⟩
  have h := pos p
  obtain ⟨q,hq⟩ := exists_polynomial_near_of_continuousOn 0 1 f (by unfold f; fun_prop)
    (Real.sqrt (loss p / 2)) (by positivity)
  have hl : loss q ≤ loss p / 2 := by
    calc
      _ ≤ ∫ _x in (0:ℝ)..1, loss p / 2 := by
        apply intervalIntegral.integral_mono_on zero_le_one
          ((show Continuous (fun x => (f x - q.eval x)^2) by unfold f; fun_prop).intervalIntegrable _ _)
          intervalIntegrable_const
        intro x hx
        have ht := hq x hx
        rw [abs_sub_comm] at ht
        nlinarith [Real.sq_sqrt (show 0 ≤ loss p / 2 by positivity), abs_nonneg (f x - q.eval x),
          sq_abs (f x - q.eval x)]
      _ = _ := by simp
  linarith [hp q]
end
end Arche.Lessons.Astra.ClaimsNearest1.Nonearest
#check IntervalIntegrable.congr_uIoo
#check ContinuousOn.intervalIntegrable_of_Icc
#check intervalIntegral.integral_add_adjacent_intervals
#check intervalIntegral.integral_congr_Ioo_of_le
#check IntervalIntegrable.const_mul
#check HasDerivAt.congr_of_eventuallyEq
#check IntervalIntegrable.sub
#check intervalIntegral.integral_add
#check Set.uIoo_of_le
