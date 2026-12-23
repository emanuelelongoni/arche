import Mathlib

noncomputable section
open Set Filter MeasureTheory Metric Function Topology
namespace Arche.Lessons.Contractions.Gronwall

variable {a b t : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [NormedSpace ℝ E] [CompleteSpace E] in
lemma integ {f : ℝ → E} (hf : ContinuousOn f (Icc a b)) (ht : t ∈ Icc a b) :
    IntervalIntegrable f volume a t :=
  ContinuousOn.intervalIntegrable (by
    rw [uIcc_of_le ht.1]
    exact hf.mono (Icc_subset_Icc le_rfl ht.2))

lemma primitive {f : ℝ → E} (hf : ContinuousOn f (Icc a b)) (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun z => ∫ s in a..z, f s) (f t) (Icc a b) t := by
  let h := ht.1.trans ht.2
  let g := fun s => f (projIcc a b h s)
  have cg : Continuous g := hf.comp_continuous (continuous_subtypeVal.comp continuous_projIcc) (fun s => (projIcc a b h s).2)
  have d := intervalIntegral.integral_hasDerivAt_right (cg.intervalIntegrable a t)
    (cg.stronglyMeasurableAtFilter volume _) cg.continuousAt
  have eq : ∀ z ∈ Icc a b, (∫ s in a..z, f s) = ∫ s in a..z, g s := by
    intro z hz
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hz.1]
    intro s hs
    simp [g, projIcc_of_mem h (show s ∈ Icc a b from ⟨hs.1, hs.2.trans hz.2⟩)]
  rw [show f t = g t by simp [g, projIcc_of_mem h ht]]
  exact d.hasDerivWithinAt.congr eq (eq t ht)

lemma recover {x f : ℝ → E} (hf : ContinuousOn f (Icc a b))
    (dx : ∀ s ∈ Icc a b, HasDerivWithinAt x (f s) (Icc a b) s) (ht : t ∈ Icc a b) :
    (∫ s in a..t, f s) = x t - x a := by
  apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1 _ _ (integ hf ht)
  · exact (show ContinuousOn x (Icc a b) from fun s hs =>
      (dx s hs).continuousWithinAt).mono (Icc_subset_Icc le_rfl ht.2)
  · intro s hs
    have hi : s ∈ Ioo a b := ⟨hs.1, hs.2.trans_le ht.2⟩
    exact ((dx s (Ioo_subset_Icc_self hi)).hasDerivAt
      (Icc_mem_nhds hi.1 hi.2)).hasDerivWithinAt

/-- ana.contract.gronwall.proof. The initial bound can have either sign. -/
theorem gronwall {u : ℝ → ℝ} {A L : ℝ} (hu : ContinuousOn u (Icc a b)) (hL : 0 ≤ L)
    (H : ∀ s ∈ Icc a b, u s ≤ A + L * ∫ z in a..s, u z) (ht : t ∈ Icc a b) :
    u t ≤ A * Real.exp (L * (t-a)) := by
  let v := fun s => A + L * ∫ z in a..s, u z
  let w := fun s => v s * Real.exp (-(L * (s-a)))
  have dw : ∀ s ∈ Icc a b, HasDerivWithinAt w
      (L * (u s - v s) * Real.exp (-(L * (s-a)))) (Icc a b) s := by
    intro s hs
    have dv : HasDerivWithinAt v (L * u s) (Icc a b) s :=
      ((primitive hu hs).const_mul L).const_add A
    convert dv.mul ((((hasDerivAt_id' s).sub_const a).const_mul L).neg.exp.hasDerivWithinAt)
      using 1
    simp only [Pi.neg_apply]
    ring
  have anti : AntitoneOn w (Icc a b) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun s =>
      L * (u s - v s) * Real.exp (-(L * (s-a)))) (convex_Icc a b)
      (fun s hs => (dw s hs).continuousWithinAt)
    · exact fun s hs => (dw s (interior_subset hs)).mono interior_subset
    · exact fun s hs => mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hL (sub_nonpos.mpr (H s (interior_subset hs))))
        (Real.exp_pos _).le
  have bound := anti (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1
  simp [w, v, Real.exp_neg, ← div_eq_mul_inv] at bound
  exact (H t ht).trans ((div_le_iff₀ (Real.exp_pos _)).mp bound)

/-- ana.contract.dependence.proof. Integrate the difference and use Grönwall. -/
theorem dependence {D : Set E} {F : ℝ × E → E} {L : ℝ}
    (c : ContinuousOn F (Icc a b ×ˢ D))
    (lip : ∀ s ∈ Icc a b, ∀ p ∈ D, ∀ q ∈ D, ‖F (s,p) - F (s,q)‖ ≤ L * ‖p-q‖)
    {x y : ℝ → E} (mx : MapsTo x (Icc a b) D) (my : MapsTo y (Icc a b) D)
    (dx : ∀ s ∈ Icc a b, HasDerivWithinAt x (F (s,x s)) (Icc a b) s)
    (dy : ∀ s ∈ Icc a b, HasDerivWithinAt y (F (s,y s)) (Icc a b) s)
    (ht : t ∈ Icc a b) : ‖x t-y t‖ ≤ ‖x a-y a‖ * Real.exp (L * (t-a)) := by
  have cx : ContinuousOn x (Icc a b) := fun s hs => (dx s hs).continuousWithinAt
  have cy : ContinuousOn y (Icc a b) := fun s hs => (dy s hs).continuousWithinAt
  let f := fun s => F (s,x s) - F (s,y s)
  have cf : ContinuousOn f (Icc a b) :=
    (c.comp (continuousOn_id.prodMk cx) (fun _ hs => ⟨hs,mx hs⟩)).sub
      (c.comp (continuousOn_id.prodMk cy) (fun _ hs => ⟨hs,my hs⟩))
  by_cases hl : 0 ≤ L
  · apply gronwall (cx.sub cy).norm hl _ ht
    intro s hs
    have eq := recover (x := fun z => x z - y z) cf
      (fun z hz => (dx z hz).sub (dy z hz)) hs
    have h := (intervalIntegral.norm_integral_le_integral_norm (f := f) hs.1).trans
      (intervalIntegral.integral_mono_on hs.1 (integ cf.norm hs)
        (integ (continuousOn_const.mul (cx.sub cy).norm) hs)
        (fun z hz => lip z ⟨hz.1,hz.2.trans hs.2⟩ _ (mx ⟨hz.1,hz.2.trans hs.2⟩)
          _ (my ⟨hz.1,hz.2.trans hs.2⟩)))
    simp only [eq, Pi.mul_apply, intervalIntegral.integral_const_mul] at h
    exact (norm_le_norm_add_norm_sub' (x s-y s) (x a-y a)).trans (add_le_add_right h _)
  · have h := (norm_nonneg _).trans (lip t ht _ (mx ht) _ (my ht))
    have z : x t = y t := by
      by_contra hn
      exact (mul_neg_of_neg_of_pos (lt_of_not_ge hl) (norm_sub_pos_iff.mpr hn)).not_ge h
    rw [z, sub_self, norm_zero]
    positivity

end Arche.Lessons.Contractions.Gronwall
