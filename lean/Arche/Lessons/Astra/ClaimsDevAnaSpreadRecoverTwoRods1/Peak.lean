import Mathlib
open Real Set
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaSpreadRecoverTwoRods1.Peak

def K (x t : ℝ) := exp (-x^2/(4*t)) / √(4*π*t)

theorem certificate {x : ℝ} (hx : x ≠ 0) :
    StrictMonoOn (K x) (Ioc 0 (x^2/2)) ∧ StrictAntiOn (K x) (Ici (x^2/2)) := by
  let L (t : ℝ) := -x^2/(4*t) - log (4*π*t)/2
  have pos (t : ℝ) (ht : 0 < t) : 0 < K x t := by unfold K; positivity
  have eq (t : ℝ) (ht : 0 < t) : log (K x t) = L t := by
    unfold K L
    rw [log_div (exp_pos _).ne' (by positivity),log_exp,log_sqrt (by positivity)]
  have d (t : ℝ) (ht : 0 < t) : HasDerivAt L ((x^2 - 2*t)/(4*t^2)) t := by
    have a := (hasDerivAt_const t (-x^2)).div ((hasDerivAt_id' t).const_mul 4)
      (show 4*t ≠ 0 by positivity)
    have b := (((hasDerivAt_id' t).const_mul (4*π)).log (show 4*π*t ≠ 0 by positivity)).div_const 2
    convert a.sub b using 1
    field_simp
    ring
  have hp : 0 < x^2/2 := by positivity
  have up : StrictMonoOn L (Ioc 0 (x^2/2)) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioc _ _) (fun t ht => (d t ht.1).continuousAt.continuousWithinAt)
    rw [interior_Ioc]
    intro t ht
    rw [(d t ht.1).deriv]
    exact div_pos (by linarith [ht.2]) (by have := ht.1; positivity)
  have down : StrictAntiOn L (Ici (x^2/2)) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici _) (fun t ht => (d t (hp.trans_le ht)).continuousAt.continuousWithinAt)
    rw [interior_Ici]
    intro t ht
    have ht' : x^2/2 < t := ht
    rw [(d t (hp.trans ht')).deriv]
    exact div_neg_of_neg_of_pos (by linarith) (by have := hp.trans ht'; positivity)
  constructor
  · intro t ht s hs h
    rw [← log_lt_log_iff (pos _ ht.1) (pos _ hs.1),eq _ ht.1,eq _ hs.1]
    exact up ht hs h
  · intro t ht s hs h
    have pt := hp.trans_le ht
    have ps := hp.trans_le hs
    rw [← log_lt_log_iff (pos _ ps) (pos _ pt),eq _ ps,eq _ pt]
    exact down ht hs h

end Arche.Lessons.Astra.ClaimsDevAnaSpreadRecoverTwoRods1.Peak
