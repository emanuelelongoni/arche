import Arche.Lessons.Astra.AnaEndsTwoEnds2.OneEnd

namespace Arche.Lessons.Astra.AnaEndsTwoEnds2.BasisTest

open Shared OneEnd Set MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section

variable {P : Coeff} {q w : ℝ → ℝ}

lemma admissible (cq : ContinuousOn q P.I) (l r : BC)
    {φ : ℝ → ℝ} (h : ContDiff ℝ 2 φ)
    (ha : φ =ᶠ[𝓝 P.a] 0) (hb : φ =ᶠ[𝓝 P.b] 0) :
    ∃ f v : F, ContinuousOn f P.I ∧ Adm P (cx q) l r f (cx φ) v := by
  have h' : ContDiff ℝ 1 (deriv φ) := h.deriv'
  have d := h.differentiable (by norm_num)
  have d' := h'.differentiable (by norm_num)
  let v (x : ℝ) := P.p x * deriv φ x
  let f (x : ℝ) := q x * φ x - (P.dp x * deriv φ x + P.p x * deriv (deriv φ) x)
  have cf : ContinuousOn f P.I :=
    (cq.mul h.continuous.continuousOn).sub
      ((P.cp.mul h'.continuous.continuousOn).add
        (P.cont.mul (h'.continuous_deriv le_rfl).continuousOn))
  refine ⟨cx f, cx v, cc cf, ?_, ?_, ?_⟩
  · intro x hx
    constructor
    · simp only [cx,Coeff.r,v,Complex.ofReal_mul,
        inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr (P.pos x hx).ne')]
      exact (d x).hasDerivAt.hasDerivWithinAt.ofReal_comp
    · simp only [cx,f,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_add,
        sub_sub_cancel]
      simpa only [Complex.ofReal_mul,Complex.ofReal_add] using!
        ((P.deriv x hx).mul (d' x).hasDerivAt.hasDerivWithinAt).ofReal_comp
  · simp [BC.holds, cx, v, ha.eq_of_nhds,ha.deriv_eq]
  · simp [BC.holds, cx, v, hb.eq_of_nhds,hb.deriv_eq]

def cutoff (c d : ℝ) (n : ℕ) (x : ℝ) :=
  Real.smoothTransition (n * (x-c)) * Real.smoothTransition (n * (d-x))

lemma smooth (c d : ℝ) (n : ℕ) : ContDiff ℝ 2 (cutoff c d n) := by
  unfold cutoff
  apply ContDiff.mul
  · exact Real.smoothTransition.contDiff.comp (by fun_prop : ContDiff ℝ 2 (fun x : ℝ => n * (x-c)))
  · exact Real.smoothTransition.contDiff.comp (by fun_prop : ContDiff ℝ 2 (fun x : ℝ => n * (d-x)))

lemma bounds (c d : ℝ) (n : ℕ) (x : ℝ) : |cutoff c d n x| ≤ 1 := by
  open Real.smoothTransition in
    exact (abs_of_nonneg (mul_nonneg (nonneg _) (nonneg _))).trans_le
      ((mul_le_mul_of_nonneg_right (le_one _) (nonneg _)).trans (by rw [one_mul]; exact le_one _))

lemma outside (c d : ℝ) (n : ℕ) (x : ℝ) (h : x ∉ Ioo c d) : cutoff c d n x = 0 := by
  rw [mem_Ioo,not_and_or,not_lt,not_lt] at h
  unfold cutoff
  rcases h with h|h
  · rw [Real.smoothTransition.zero_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) (sub_nonpos.mpr h)),zero_mul]
  · rw [Real.smoothTransition.zero_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) (sub_nonpos.mpr h)),mul_zero]

lemma inside {c d x : ℝ} (h : x ∈ Ioo c d) :
    ∀ᶠ n in atTop, cutoff c d n x = 1 := by
  have grow (y : ℝ) (hy : 0 < y) : Tendsto (fun n : ℕ => n * y) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hy
  filter_upwards [(grow (x-c) (sub_pos.mpr h.1)).eventually (eventually_ge_atTop 1),
    (grow (d-x) (sub_pos.mpr h.2)).eventually (eventually_ge_atTop 1)] with n hc hd
  rw [cutoff,Real.smoothTransition.one_of_one_le hc,Real.smoothTransition.one_of_one_le hd,one_mul]


/-- Pass from the compactly supported smooth tests to interval indicators by
dominated convergence. -/
lemma intervals {a b c d : ℝ} {G : F} (hi : IntegrableOn G (Icc a b))
    (ac : a < c) (cd : c < d) (db : d < b)
    (zero : ∀ n, (∫ s in a..b, G s * (cutoff c d n s : ℂ)) = 0) :
    (∫ s in c..d, G s) = 0 := by
  have ab := (ac.trans cd).trans db
  simp_rw [intervalIntegral.integral_of_le ab.le, ← integral_Icc_eq_integral_Ioc] at zero
  have t : Tendsto (fun n => ∫ s in Icc a b, G s * (cutoff c d n s : ℂ))
      atTop (𝓝 (∫ s in Icc a b, (Ioo c d).indicator G s)) := by
    refine tendsto_integral_of_dominated_convergence (fun s => ‖G s‖)
      (fun n => hi.aestronglyMeasurable.mul
        (Complex.continuous_ofReal.comp (smooth c d n).continuous).aestronglyMeasurable)
      hi.norm ?_ ?_
    · intro n
      filter_upwards with s
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_of_le_one_right (norm_nonneg _) (bounds c d n s)
    · filter_upwards with s
      by_cases hs : s ∈ Ioo c d
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [inside hs] with n hn
        simp [hn,hs]
      · simp [outside c d _ s hs,hs]
  have sub : Ioo c d ⊆ Icc a b := fun x hx => ⟨(ac.trans hx.1).le,(hx.2.trans db).le⟩
  simp_rw [zero,integral_indicator measurableSet_Ioo,Measure.restrict_restrict_of_subset sub] at t
  rw [intervalIntegral.integral_of_le cd.le, ← integral_Icc_eq_integral_Ioc,
    integral_Icc_eq_integral_Ioo]
  exact tendsto_nhds_unique t tendsto_const_nhds

lemma differentiate {a b : ℝ} {G : F} (ab : a < b) (hi : IntegrableOn G (Icc a b))
    (zero : ∀ c d, a < c → c < d → d < b → (∫ s in c..d, G s) = 0) :
    G =ᵐ[volume.restrict (Icc a b)] 0 := by
  have d := ((intervalIntegrable_iff_integrableOn_Icc_of_le ab.le).mpr hi).ae_hasDerivAt_integral
  rw [uIcc_of_le ab.le] at d
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
  filter_upwards [ae_restrict_mem measurableSet_Ioo,ae_restrict_of_ae d] with x hx dx
  obtain ⟨c,hc,cx⟩ := exists_between hx.1
  have eq : (fun y => ∫ s in c..y, G s) =ᶠ[𝓝 x] (fun _ => (0 : ℂ)) := by
    filter_upwards [Ioo_mem_nhds cx hx.2] with y hy
    exact zero c y hc hy.1 hy.2
  exact (dx (Ioo_subset_Icc_self hx) c ⟨hc.le,(cx.trans hx.2).le⟩).unique
    ((hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq eq)

theorem total (cq : ContinuousOn q P.I) (cw : ContinuousOn w P.I) (pw : ∀ x ∈ P.I, 0 < w x)
    (l r : BC) (g : Lp ℂ 2 (volume.restrict P.I))
    (orth : ∀ (f u v : F), ContinuousOn f P.I → Adm P (OneEnd.cx q) l r f u v →
      (∫ x in P.a..P.b, g x * (Real.sqrt (w x) : ℂ) * conj (u x)) = 0) : g = 0 := by
  let G : F := fun x => g x * (Real.sqrt (w x) : ℂ)
  have hg : IntegrableOn g P.I := (Lp.memLp g).integrable (by norm_num)
  have hi : IntegrableOn G P.I :=
    hg.mul_continuousOn (Complex.continuous_ofReal.comp_continuousOn cw.sqrt) isCompact_Icc
  have z : G =ᵐ[volume.restrict P.I] 0 := by
    apply differentiate P.lt hi
    intro c d ac cd db
    apply intervals hi ac cd db
    intro n
    have ha : cutoff c d n =ᶠ[𝓝 P.a] 0 := by
      filter_upwards [gt_mem_nhds ac] with x hx
      exact outside c d n x (fun h => hx.not_ge h.1.le)
    have hb : cutoff c d n =ᶠ[𝓝 P.b] 0 := by
      filter_upwards [lt_mem_nhds db] with x hx
      exact outside c d n x (fun h => hx.not_ge h.2.le)
    obtain ⟨f,v,cf,h⟩ := admissible cq l r (smooth c d n) ha hb
    simpa [G,cx] using orth f _ v cf h
  apply Lp.ext
  filter_upwards [z,ae_restrict_mem measurableSet_Icc,Lp.coeFn_zero ℂ 2 (volume.restrict P.I)]
    with x hx hxe h0
  rw [h0,Pi.zero_apply]
  exact (mul_eq_zero.mp hx).resolve_right
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (pw x hxe)).ne')

end
end Arche.Lessons.Astra.AnaEndsTwoEnds2.BasisTest
