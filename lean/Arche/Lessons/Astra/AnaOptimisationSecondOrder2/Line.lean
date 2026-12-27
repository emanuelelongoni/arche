import Mathlib

open Filter Set Topology
namespace Arche.Lessons.Astra.AnaOptimisationSecondOrder2.Line

lemma line {f : ℝ → ℝ} {a : ℝ} (d : Differentiable ℝ f)
    (only : ∀ x, deriv f x = 0 → x = a)
    (m : ∀ᶠ x in 𝓝 a, x ≠ a → f a < f x) :
    (∀ x < a, deriv f x < 0) ∧ (∀ x > a, 0 < deriv f x) ∧
    ∀ x ≠ a, f a < f x := by
  have left : ∀ x < a, deriv f x < 0 := by
    rcases hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne (convex_Iio a)
        (fun x _ => (d x).hasDerivAt.hasDerivWithinAt)
        (m := 0) (fun x hx e => (ne_of_lt hx) (only x e)) with h|h
    · exact h
    obtain ⟨x,hx,low⟩ := ((eventually_mem_nhdsWithin (s := Iio a) (a := a)).and
      (m.filter_mono nhdsWithin_le_nhds)).exists
    have l : x < a := hx
    obtain ⟨t,ht,e⟩ := exists_deriv_eq_slope f l d.continuous.continuousOn d.differentiableOn
    have neg := div_neg_of_neg_of_pos (sub_neg.mpr (low l.ne)) (sub_pos.mpr l)
    exact False.elim ((h t ht.2).not_ge (e.trans_lt neg).le)
  have right : ∀ x > a, 0 < deriv f x := by
    rcases hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne (convex_Ioi a)
        (fun x _ => (d x).hasDerivAt.hasDerivWithinAt)
        (m := 0) (fun x hx e => (ne_of_gt hx) (only x e)) with h|h
    · obtain ⟨x,hx,low⟩ := ((eventually_mem_nhdsWithin (s := Ioi a) (a := a)).and
        (m.filter_mono nhdsWithin_le_nhds)).exists
      have l : a < x := hx
      obtain ⟨t,ht,e⟩ := exists_deriv_eq_slope f l d.continuous.continuousOn d.differentiableOn
      have pos := div_pos (sub_pos.mpr (low l.ne')) (sub_pos.mpr l)
      exact False.elim ((h t ht.1).not_ge (pos.trans_eq e.symm).le)
    · exact h
  refine ⟨left,right,fun x ne => ?_⟩
  rcases lt_or_gt_of_ne ne with l|l
  · have dec := strictAntiOn_of_deriv_neg (convex_Iic a) d.continuous.continuousOn
      (fun y hy => left y (by rwa [interior_Iic] at hy))
    exact dec l.le self_mem_Iic l
  · have inc := strictMonoOn_of_deriv_pos (convex_Ici a) d.continuous.continuousOn
      (fun y hy => right y (by rwa [interior_Ici] at hy))
    exact inc self_mem_Ici l.le l

end Arche.Lessons.Astra.AnaOptimisationSecondOrder2.Line
