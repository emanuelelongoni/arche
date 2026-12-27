import Arche.Lessons.Astra.ClaimsDevAnaLaplaceAbelHillFromTimes1.Kernel
open Set MeasureTheory Filter
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaLaplaceAbelHillFromTimes1.Time

def time (g : ℝ) (v : ℝ → ℝ) (h : ℝ) : ℝ :=
  (∫ y in Ioo 0 h, v y / Real.sqrt (h-y)) / Real.sqrt (2*g)

theorem certificate
    {H g : ℝ} (hH : 0 < H) (hg : 0 < g) (s v : ℝ → ℝ)
    (cs : ContinuousOn s (Icc 0 H)) (_s0 : s 0 = 0)
    (d : ∀ x ∈ Ioc 0 H, HasDerivWithinAt s (v x) (Ioc 0 H) x)
    (cv : ContinuousOn v (Ioc 0 H)) (hv : ∀ x ∈ Ioc 0 H, 1 ≤ v x) :
    (∀ h ∈ Ioc 0 H, IntegrableOn (fun y => v y / Real.sqrt (h-y)) (Ioo 0 h) ∧
      Real.sqrt (2*h/g) ≤ time g v h) ∧
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ h ∈ Ioc 0 H, time g v h = c*h := by
  have iv : IntegrableOn v (Icc 0 H) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    exact intervalIntegral.integrableOn_deriv_of_nonneg cs
      (fun x hx => (d x (Ioo_subset_Ioc_self hx)).hasDerivAt (Ioc_mem_nhds hx.1 hx.2))
      (fun x hx => zero_le_one.trans (hv x (Ioo_subset_Ioc_self hx)))
  suffices all : ∀ h ∈ Ioc 0 H, IntegrableOn (fun y => v y / Real.sqrt (h-y)) (Ioo 0 h) ∧
      Real.sqrt (2*h/g) ≤ time g v h by
    refine ⟨all, ?_⟩
    rintro ⟨c,hc,e⟩
    let h := min H (1 / (c^2*g))
    have hh : h ∈ Ioc 0 H := ⟨lt_min hH (by positivity),min_le_left _ _⟩
    have bound := (all h hh).2
    rw [e h hh] at bound
    apply (not_lt_of_ge bound)
    rw [Real.lt_sqrt (mul_nonneg hc.le hh.1.le), lt_div_iff₀ hg]
    have small : h * (c^2*g) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    nlinarith [mul_le_mul_of_nonneg_left small hh.1.le,hh.1]
  intro h hh
  obtain ⟨hp,hH'⟩ := hh
  have iK : IntegrableOn (fun y => 1 / Real.sqrt (h-y)) (Ioo 0 h) := by
    by_contra bad
    have k := Kernel.certificate hp
    rw [integral_undef bad] at k
    exact (show 0 < 2 * Real.sqrt h by positivity).ne k
  have i : IntegrableOn (fun y => v y / Real.sqrt (h-y)) (Ioo 0 h) := by
    have lo : ContinuousOn (fun y => 1 / Real.sqrt (h-y)) (Icc 0 (h/2)) := by
      apply continuousOn_const.div (by fun_prop)
      intro y hy
      exact (Real.sqrt_pos.mpr (sub_pos.mpr (hy.2.trans_lt (half_lt_self hp)))).ne'
    have hi : ContinuousOn v (Icc (h/2) h) :=
      cv.mono (fun y hy => ⟨(half_pos hp).trans_le hy.1,hy.2.trans hH'⟩)
    have ik' : IntegrableOn (fun y => 1 / Real.sqrt (h-y)) (Icc 0 h) := by
      rw [integrableOn_Icc_iff_integrableOn_Ioo]; exact iK
    apply IntegrableOn.mono_set (t := Icc 0 (h/2) ∪ Icc (h/2) h)
    · apply IntegrableOn.union
      · simpa only [div_eq_mul_inv,one_mul] using
          (iv.mono_set (Icc_subset_Icc_right ((half_lt_self hp).le.trans hH'))).mul_continuousOn lo isCompact_Icc
      · simpa only [div_eq_mul_inv,one_mul,mul_comm] using
          (ik'.mono_set (Icc_subset_Icc_left (half_pos hp).le)).mul_continuousOn hi isCompact_Icc
    · intro x hx
      rcases le_total x (h/2) with l|l
      · exact Or.inl ⟨hx.1.le,l⟩
      · exact Or.inr ⟨l,hx.2.le⟩
  refine ⟨i, ?_⟩
  have lower := setIntegral_mono_on iK i measurableSet_Ioo
    (fun y hy => div_le_div_of_nonneg_right (hv y ⟨hy.1,hy.2.le.trans hH'⟩) (Real.sqrt_nonneg _))
  unfold time
  refine le_trans ?_ (div_le_div_of_nonneg_right lower (Real.sqrt_nonneg _))
  rw [Kernel.certificate hp, Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  rw [div_pow, mul_pow,Real.sq_sqrt hp.le,Real.sq_sqrt (by positivity)]
  field_simp
  nlinarith

end Arche.Lessons.Astra.ClaimsDevAnaLaplaceAbelHillFromTimes1.Time
