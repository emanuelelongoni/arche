import Arche.Lessons.Astra.GeoEight1.Deform

open Complex Set MeasureTheory Filter Topology
open scoped Real
noncomputable section
namespace Arche.Lessons.Astra.GeoEight1.Upper
open Paths Deform

def majorant (D s t : ℝ) := 3 * |D| * (t^2 * Real.exp (-(π*(s-2)) * t))

lemma integrable_majorant (D s : ℝ) (hs : 2 < s) : IntegrableOn (majorant D s) T := by
  have ha := mul_pos Real.pi_pos (sub_pos.mpr hs)
  have he : IntegrableOn (fun t : ℝ => t^2 * Real.exp (-(π*(s-2)) * t)) (Ioi 0) := by
    simpa using integrableOn_rpow_mul_exp_neg_mul_rpow
      (s := 2) (by norm_num) (p := 1) zero_lt_one ha
  exact (he.mono_set (Ioi_subset_Ioi zero_le_one)).const_mul (3 * |D|)

lemma tends (D s : ℝ) (hs : 2 < s) : Tendsto (majorant D s) atTop (𝓝 0) := by
  have ha := mul_pos Real.pi_pos (sub_pos.mpr hs)
  unfold majorant
  simpa using
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 _ ha).const_mul (3 * |D|)

variable {ε : ℂ} {ρ : ℂ → ℂ} {C D : ℝ}

lemma estimate (extra : ∀ z : ℂ, 1 ≤ z.im →
    ‖Phi ε ρ z‖ ≤ D * (1+‖z‖^2) * Real.exp (2*π*z.im))
    (b s : ℝ) {t : ℝ} (ht : 1 ≤ t) (z : ℂ) (hi : z.im = t) (hr : |z.re - b| ≤ 1) :
    ‖integrand ε ρ b s z‖ ≤ majorant D s t := by
  have hzi : (z - b).im = t := by simp [hi]
  have hzz := extra (z - b) (hzi.symm ▸ ht)
  rw [hzi] at hzz
  have hk : ‖Paths.ker (s : ℂ) z‖ = Real.exp (-(π*s)*t) := by
    rw [Paths.ker, norm_exp]
    simp [mul_re,mul_im,hi]
  have hn : 1 + ‖z-b‖^2 ≤ 3 * t^2 := by
    rw [← normSq_eq_norm_sq, normSq_apply, hzi, sub_re, ofReal_re]
    nlinarith [sq_le_sq.mpr (by simpa using hr : |z.re - b| ≤ |(1 : ℝ)|)]
  rw [integrand, norm_mul, hk]
  refine (mul_le_mul_of_nonneg_right hzz (Real.exp_pos _).le).trans ?_
  rw [mul_assoc, ← Real.exp_add, show 2*π*t + -(π*s)*t = -(π*(s-2))*t by ring]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul (le_abs_self D) hn (by positivity) (abs_nonneg D)) (Real.exp_pos _).le).trans ?_
  exact le_of_eq (by unfold majorant; ring)

lemma horizontal {b t : ℝ} (hb : |b| ≤ 1) {z : ℂ}
    (hz : z ∈ segment ℝ (ray t) (b + ray t)) : z.im = t ∧ |z.re - b| ≤ 1 := by
  obtain ⟨a,c,ha,hc,hac,rfl⟩ := hz
  simp [ray,real_smul]
  constructor
  · rw [← add_mul, hac, one_mul]
  · rw [show c*b - b = -(a*b) by linear_combination b * hac, abs_neg, abs_mul, abs_of_nonneg ha]
    exact (mul_le_of_le_one_left (abs_nonneg b) (by linarith)).trans hb

lemma shift (d : Data ε ρ C)
    (extra : ∀ z : ℂ, 1 ≤ z.im →
      ‖Phi ε ρ z‖ ≤ D * (1+‖z‖^2) * Real.exp (2*π*z.im))
    (b s : ℝ) (hb : |b| ≤ 1) (hs : 2 < s) (G : ℂ → ℂ)
    (hG : ∀ z ∈ H, HasDerivAt G (integrand ε ρ b s z) z) :
    IntegrableOn (fun t => I * integrand ε ρ b s (b + ray t)) T ∧
    IntegrableOn (fun t => I * integrand ε ρ b s (ray t)) T ∧
    (∫ t in T, I * integrand ε ρ b s (b + ray t)) -
      (∫ t in T, I * integrand ε ρ b s (ray t)) = G I - G (b+I) := by
  let F := integrand ε ρ b s
  have int (a : ℝ) (ha : |a - b| ≤ 1) : IntegrableOn (fun t => I * F (a + ray t)) T := by
    have hm : MapsTo (fun t => (a : ℂ) + ray t) T H := by
      intro t ht
      simpa [H, ray] using (zero_lt_one.trans (show 1 < t from ht))
    have hc := (analytic d b s).continuousOn.comp
      (show ContinuousOn (fun t => (a : ℂ) + ray t) T by unfold ray; fun_prop) hm
    refine (integrable_majorant D s hs).mono'
      ((continuousOn_const.mul hc).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (1:ℝ)))] with t ht
    rw [norm_mul, norm_I, one_mul]
    exact estimate extra b s (le_of_lt ht) _ (by simp [ray]) (by simpa [ray])
  have ib := int b (by simp)
  have iz : IntegrableOn (fun t => I * F (ray t)) T := by simpa using int 0 (by simpa)
  refine ⟨ib, iz, ?_⟩
  have der (t : ℝ) (ht : t ∈ Ici (1 : ℝ)) :
      HasDerivAt (fun u => G (b + ray u) - G (ray u))
        (I * F (b + ray t) - I * F (ray t)) t := by
    have ht' : 0 < t := zero_lt_one.trans_le ht
    have dr : HasDerivAt ray I t := by
      unfold ray
      simpa only [mul_one] using ((hasDerivAt_id' (t:ℂ)).const_mul I).comp_ofReal
    exact ((hG (b + ray t) (by simpa [H,ray])).scomp t (dr.const_add (b:ℂ))).sub
      ((hG (ray t) (by simpa [H,ray])).scomp t dr)
  have lim : Tendsto (fun u => G (b + ray u) - G (ray u)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun t => majorant D s t * |b|) ?_
      (by simpa using (tends D s hs).mul_const |b|)
    filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
    have h := (convex_segment (ray t) (b + ray t)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (𝕜 := ℂ) (f := G) (f' := F)
      (fun z hz => (hG z (show 0 < z.im by rw [(horizontal hb hz).1]; linarith)).hasDerivWithinAt)
      (fun z hz => estimate extra b s ht _ (horizontal hb hz).1 (horizontal hb hz).2)
      (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
    simpa using h
  have e := integral_Ioi_of_hasDerivAt_of_tendsto' der (ib.sub iz) lim
  rw [← integral_sub ib iz]
  simpa [T, ray, F] using e

end Arche.Lessons.Astra.GeoEight1.Upper
