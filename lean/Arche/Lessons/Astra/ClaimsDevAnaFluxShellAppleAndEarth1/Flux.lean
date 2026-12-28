import Arche.Lessons.Forms.Divergence

namespace Arche.Lessons.Astra.ClaimsDevAnaFluxShellAppleAndEarth1.Flux
open Arche.Lessons.Forms.Divergence
open MeasureTheory Metric Set Real Filter InnerProductSpace
open scoped RealInnerProductSpace Topology
noncomputable section

abbrev Space := E 3

/-- Surface measure on the sphere is obtained by scaling unit area by R².
The direction θ is the outward unit normal at a + Rθ. -/
def outward (F : Space → Space) (a : Space) (R : ℝ) :=
  R^2 * ∫ θ : S 3, ⟪F (a + R • θ.val), θ.val⟫ ∂σ 3

theorem constant (v a : Space) (R : ℝ) (hr : 0 < R) :
    outward (fun _ => v) a R = 0 := by
  have eq : ∀ x : Space, divergence (fun _ => v) x = 0 := by
    intro x
    simp [divergence]
  unfold outward
  rw [← ballFlux a hr (fun _ => v) (fun _ _ => contDiffAt_const)]
  simp [eq]

def stone (x : Space) := (‖x‖^3)⁻¹ • x

set_option maxHeartbeats 600000 in
lemma source {x : Space} (hx : x ≠ 0) : divergence stone x = 0 := by
  have hn := norm_pos_iff.mpr hx
  have d : HasFDerivAt (fun z : Space => ‖z‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
    have g := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt (pow_ne_zero 2 hn.ne')
    simp only [Real.sqrt_sq (norm_nonneg _)] at g
    convert g using 1
    ext v
    simp
    field_simp
  have dd : HasDerivAt (fun r : ℝ => (r^3)⁻¹) (-3 / ‖x‖^4) ‖x‖ := by
    convert ((hasDerivAt_id' ‖x‖).pow 3).inv (pow_ne_zero _ hn.ne') using 1
    norm_num
    field_simp
  have k := (dd.comp_hasFDerivAt x d).smul (hasFDerivAt_id x)
  have e (i : Fin 3) : ⟪fderiv ℝ stone x (b 3 i), b 3 i⟫ =
      (‖x‖^3)⁻¹ + (-3 / ‖x‖^5) * ⟪x,b 3 i⟫^2 := by
    have k2 : HasFDerivAt stone _ x := k
    rw [k2.fderiv]
    simp [inner_add_left,real_inner_smul_left]
    field_simp
  unfold divergence
  simp_rw [e]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, (b 3).sum_sq_inner_left]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  field_simp
  ring

lemma central {r : ℝ} (hr : 0 < r) : outward stone 0 r = 4*π := by
  have area : (σ 3).real univ = 4*π := by
    rw [Measure.toSphere_real_apply_univ, measureReal_def, EuclideanSpace.volume_ball_fin_three]
    simp [E, ENNReal.toReal_ofReal (show 0 ≤ π * 4 / 3 by positivity)]
    ring
  have e (θ : S 3) : ⟪stone (0 + r • θ.val), θ.val⟫ = (r^2)⁻¹ := by
    have ht := mem_sphere_zero_iff_norm.mp θ.property
    rw [zero_add, stone, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, abs_of_pos hr, ht]
    field_simp
  unfold outward
  simp only [e, integral_const, smul_eq_mul, area]
  field_simp

lemma cutoff {r : ℝ} (hr : 0 < r) :
    ∃ G : Space → Space, ContDiff ℝ 1 G ∧ (∀ x, r ≤ ‖x‖ → G x = stone x) ∧
      ∀ x, r ≤ ‖x‖ → divergence G x = 0 := by
  let χ : ContDiffBump (0 : Space) := ⟨r/4, r/2, by positivity, by linarith⟩
  let D := fun x : Space => ‖x‖^2 + χ x
  have pos (x : Space) : 0 < D x := by
    by_cases h : x = 0
    · subst x
      simp [D, χ.one_of_mem_closedBall (mem_closedBall_self χ.rIn_pos.le)]
    exact add_pos_of_pos_of_nonneg (pow_pos (norm_pos_iff.mpr h) _) χ.nonneg
  let G := fun x => (Real.sqrt (D x)^3)⁻¹ • x
  have agree (x : Space) (hx : r/2 < ‖x‖) : G x = stone x := by
    have e : χ x = 0 := χ.zero_of_le_dist (by rw [dist_zero_right]; exact hx.le)
    simp [G, D, e, Real.sqrt_sq (norm_nonneg _), stone]
  refine ⟨G, ?_, fun x hx => agree x (by linarith), ?_⟩
  · have cd : ContDiff ℝ 1 D := (contDiff_norm_sq ℝ).add χ.contDiff
    exact (((cd.sqrt (fun x => (pos x).ne')).pow 3).inv
      (fun x => pow_ne_zero _ (Real.sqrt_pos.mpr (pos x)).ne')).smul contDiff_id
  · intro x hx
    have h : G =ᶠ[𝓝 x] stone := by
      filter_upwards [continuous_norm.continuousAt.eventually (Ioi_mem_nhds
        (show r/2 < ‖x‖ by linarith))] with y hy
      exact agree y hy
    conv => lhs; unfold divergence; rw [h.fderiv_eq]
    exact source (norm_pos_iff.mp (hr.trans_le hx))

lemma reduce {G : Space → Space} {a : Space} {r R : ℝ} (hr : 0 < R)
    (cd : ContDiff ℝ 1 G) (eq : ∀ x, r ≤ ‖x‖ → G x = stone x)
    (h : ∀ x ∈ sphere a R, r ≤ ‖x‖) :
    outward stone a R = ∫ x in ball a R, divergence G x := by
  rw [ballFlux a hr G (fun _ _ => cd.contDiffAt)]
  have he (θ : S 3) : G (a + R • θ.val) = stone (a + R • θ.val) := by
    apply eq
    apply h
    rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, abs_of_pos hr, mem_sphere_zero_iff_norm.mp θ.property, mul_one]
  simp only [outward, he]

theorem certificate :
    (∀ x, x ≠ 0 → divergence stone x = 0) ∧
    ∀ a : Space, ∀ R : ℝ, 0 < R →
    (‖a‖ < R → outward stone a R = 4*π) ∧
    (R < ‖a‖ → outward stone a R = 0) := by
  refine ⟨fun _ h => source h, ?_⟩
  intro a R hr
  constructor
  · intro inside
    let r := R - ‖a‖
    have pos : 0 < r := sub_pos.mpr inside
    obtain ⟨G,cd,eq,hG⟩ := cutoff pos
    have far (x : Space) (hx : R ≤ dist x a) : r ≤ ‖x‖ := by
      rw [dist_eq_norm] at hx
      exact sub_le_iff_le_add.mpr (hx.trans (norm_sub_le x a))
    rw [reduce hr cd eq (fun x hx => far x (mem_sphere.mp hx).ge), ← central pos,
      reduce pos cd eq (fun x hx => (mem_sphere_zero_iff_norm.mp hx).ge)]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx =>
      hG x (far x (not_lt.mp (mt mem_ball.mpr hx))))]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => hG x (not_lt.mp (mt mem_ball_zero_iff.mpr hx)))).symm
  · intro outside
    obtain ⟨G,cd,eq,hG⟩ := cutoff (sub_pos.mpr outside)
    have far (x : Space) (hx : dist x a ≤ R) : ‖a‖ - R ≤ ‖x‖ := by
      rw [dist_comm, dist_eq_norm] at hx
      linarith [norm_sub_norm_le a x]
    rw [reduce hr cd eq (fun x hx => far x (mem_sphere.mp hx).le)]
    exact setIntegral_eq_zero_of_forall_eq_zero (fun x hx => hG x (far x (mem_ball.mp hx).le))

end
end Arche.Lessons.Astra.ClaimsDevAnaFluxShellAppleAndEarth1.Flux
