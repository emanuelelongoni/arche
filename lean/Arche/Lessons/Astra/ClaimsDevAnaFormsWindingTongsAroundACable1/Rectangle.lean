import Mathlib

set_option autoImplicit false
open MeasureTheory Set

namespace Arche.Lessons.Astra.ClaimsDevAnaFormsWindingTongsAroundACable1.Rectangle

/-- Green's identity on the closed rectangle. The four oriented integrals
traverse the bottom, right, top and left edges in that order. -/
theorem certificate {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {U : Set (ℝ × ℝ)} (ho : IsOpen U) (hU : Icc a b ×ˢ Icc c d ⊆ U)
    {P Q : ℝ × ℝ → ℝ} (hp : ContDiffOn ℝ 1 P U) (hq : ContDiffOn ℝ 1 Q U) :
    (∫ x in a..b, P (x,c)) + (∫ y in c..d, Q (b,y)) +
    (∫ x in b..a, P (x,d)) + (∫ y in d..c, Q (a,y)) =
      ∫ z in Icc a b ×ˢ Icc c d, fderiv ℝ Q z (1,0) - fderiv ℝ P z (0,1) := by
  have rect : Icc (a,c) (b,d) = Icc a b ×ˢ Icc c d := by
    ext z
    exact ⟨fun h => ⟨⟨h.1.1,h.2.1⟩,⟨h.1.2,h.2.2⟩⟩,
      fun h => ⟨⟨h.1.1,h.2.1⟩,⟨h.1.2,h.2.2⟩⟩⟩
  have sub : Icc (a,c) (b,d) ⊆ U := rect.symm ▸ hU
  have inside : Ioo a b ×ˢ Ioo c d ⊆ U :=
    fun _ h => hU ⟨Ioo_subset_Icc_self h.1, Ioo_subset_Icc_self h.2⟩
  have cont : ContinuousOn (fun z => fderiv ℝ Q z (1,0) + (-fderiv ℝ P z) (0,1))
      (Icc (a,c) (b,d)) :=
    (((hq.continuousOn_fderiv_of_isOpen ho le_rfl).clm_apply continuousOn_const).add
      ((hp.continuousOn_fderiv_of_isOpen ho le_rfl).neg.clm_apply continuousOn_const)).mono sub
  have eq := integral_divergence_prod_Icc_of_hasFDerivAt_of_le
    Q (fun z => -P z) (fderiv ℝ Q) (fun z => -fderiv ℝ P z) (a,c) (b,d) ⟨hab,hcd⟩
    (hq.continuousOn.mono sub) (hp.continuousOn.neg.mono sub)
    (fun z hz => ((hq.differentiableOn one_ne_zero).differentiableAt (ho.mem_nhds (inside hz))).hasFDerivAt)
    (fun z hz => ((hp.differentiableOn one_ne_zero).differentiableAt (ho.mem_nhds (inside hz))).hasFDerivAt.neg)
    (cont.integrableOn_compact isCompact_Icc)
  simp only [rect, show ∀ x, (-fderiv ℝ P x) (0,1) = -(fderiv ℝ P x (0,1)) from fun _ => rfl, ← sub_eq_add_neg, intervalIntegral.integral_neg] at eq
  rw [eq, intervalIntegral.integral_symm (a := a) (b := b),
    intervalIntegral.integral_symm (a := c) (b := d)]
  ring

end Arche.Lessons.Astra.ClaimsDevAnaFormsWindingTongsAroundACable1.Rectangle
