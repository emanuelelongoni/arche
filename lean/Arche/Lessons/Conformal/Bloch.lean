import Mathlib
import Arche.Lessons.Conformal.Hurwitz

namespace Arche.Lessons.Conformal.Bloch
open Metric Set Complex Real Hurwitz Hurwitz.Argument
open scoped Topology
variable {f : ℂ → ℂ} {a : ℂ} {r : ℝ}

lemma variation (hr : 0 < r) (d : AnalyticOnNhd ℂ f (closedBall a r))
    (b : ∀ z ∈ closedBall a r, ‖f z‖ ≤ 2 * ‖f a‖)
    {v : ℂ} (hv : ‖v-a‖ < r) :
    ‖f v - f a‖ ≤ 2 * ‖v-a‖ * ‖f a‖ / (r - ‖v-a‖) := by
  have D : DiffContOnCl ℂ f (ball a r) :=
    ⟨d.differentiableOn.mono ball_subset_closedBall,
      d.continuousOn.mono closure_ball_subset_closedBall⟩
  let K := fun (x w : ℂ) => (w-x)⁻¹ • f w
  have ci (x : ℂ) (hx : ‖x-a‖ < r) : CircleIntegrable (K x) a r := by
    apply ContinuousOn.circleIntegrable hr.le
    change ContinuousOn ((fun w : ℂ => (w-x)⁻¹) • f) _
    refine ContinuousOn.smul ?_ (d.continuousOn.mono sphere_subset_closedBall)
    apply (continuousOn_id.sub continuousOn_const).inv₀
    intro w hw
    exact sub_ne_zero.mpr fun e => by
      change w = x at e
      subst w
      exact hx.ne (by simpa [mem_sphere,dist_eq_norm] using hw)
  have ha : ‖a-a‖ < r := by simpa
  have eq : f v - f a = (2 * π * I : ℂ)⁻¹ • ∮ w in C(a,r), K v w - K a w := by
    rw [circleIntegral.integral_sub (ci v hv) (ci a ha), smul_sub]
    exact congrArg₂ (· - ·)
      (D.two_pi_i_inv_smul_circleIntegral_sub_inv_smul (mem_ball.mpr (by rw [dist_eq_norm]; exact hv))).symm
      (D.two_pi_i_inv_smul_circleIntegral_sub_inv_smul (mem_ball_self hr)).symm
  rw [eq]
  have hp := sub_pos.mpr hv
  apply le_trans (circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const
    (C := ‖v-a‖ * (2 * ‖f a‖) / (r * (r-‖v-a‖))) hr.le ?_)
  · apply le_of_eq
    field_simp
  intro w hw
  have ew : ‖w-a‖ = r := by simpa [mem_sphere,dist_eq_norm] using hw
  have low : r-‖v-a‖ ≤ ‖w-v‖ := by
    linarith [norm_sub_le_norm_sub_add_norm_sub w v a]
  have n := norm_pos_iff.mp (hp.trans_le low)
  have m := norm_pos_iff.mp (ew.symm ▸ hr : 0 < ‖w-a‖)
  have iden : K v w - K a w = (v-a)*f w / ((w-a)*(w-v)) := by
    simp only [K,smul_eq_mul]
    field_simp
    ring
  rw [iden,norm_div,norm_mul,norm_mul,ew]
  exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (b w (sphere_subset_closedBall hw))
    (norm_nonneg _)) (by positivity) (mul_le_mul_of_nonneg_left low hr.le)

lemma segmentBound (hr : 0 < r) (d : AnalyticOnNhd ℂ f (closedBall a r))
    (b : ∀ z ∈ closedBall a r, ‖deriv f z‖ ≤ 2 * ‖deriv f a‖)
    {z : ℂ} (hz : ‖z-a‖ < r) :
    ‖deriv f a‖ * ‖z-a‖ - ‖z-a‖^2 * ‖deriv f a‖ / (r-‖z-a‖) ≤ ‖f z-f a‖ := by
  let p := fun t : ℝ => a + (t : ℂ)*(z-a)
  let F := fun t => f (p t) - f a - deriv f a * ((t : ℂ)*(z-a))
  let M := ‖z-a‖^2 * ‖deriv f a‖ / (r-‖z-a‖)
  have len (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ‖p t-a‖ = t*‖z-a‖ := by
    simp [p,abs_of_nonneg ht.1]
  have inD (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ‖p t-a‖ < r := by
    rw [len t ht]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ht.2) hz
  let G := fun t => (deriv f (p t) - deriv f a)*(z-a)
  have df (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt F (G t) t := by
    have e := (d (p t) (mem_closedBall.mpr (by rw [dist_eq_norm]; exact (inD t ht).le))).differentiableAt
    have u := (hasDerivAt_id' (t : ℂ)).mul_const (z-a)
    have h := (((e.hasDerivAt.comp (t : ℂ) (u.const_add a)).sub_const (f a)).sub
      (u.const_mul (deriv f a))).comp_ofReal
    unfold G
    rw [sub_mul]
    simp only [one_mul] at h
    exact h
  have est : ‖F 1‖ ≤ 1^2 * M := by
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (fun t ht => (df t ht).continuousAt.continuousWithinAt)
      (f' := G) (fun t ht => (df t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
      (B := fun t => t^2*M) (B' := fun t => 2*t*M) (by simp [F,p])
      (fun t => by simpa using ((hasDerivAt_id' t).pow 2).mul_const M) ?_
      (show (1:ℝ) ∈ Icc 0 1 by simp)
    intro t ht
    have ht' := Ico_subset_Icc_self ht
    have h := variation hr (f := deriv f) (fun x hx => (d x hx).deriv) b (inD t ht')
    rw [len t ht'] at h
    rw [show G t = _ from rfl, norm_mul]
    have tp := ht.1
    have hp := sub_pos.mpr hz
    have hle := mul_le_of_le_one_left (norm_nonneg (z-a)) ht'.2
    apply le_trans (mul_le_mul_of_nonneg_right (h.trans
      (div_le_div_of_nonneg_left (by positivity) hp (by linarith))) (norm_nonneg _))
    unfold M
    exact le_of_eq (by ring)
  simp [F,p,M] at est
  linarith [norm_sub_norm_le (deriv f a * (z-a)) (f z-f a),
    norm_sub_rev (deriv f a * (z-a)) (f z-f a),norm_mul (deriv f a) (z-a)]

lemma cover (hr : 0 < r) (d : AnalyticOnNhd ℂ f (closedBall a r))
    (b : ∀ z ∈ closedBall a r, ‖deriv f z‖ ≤ 2 * ‖deriv f a‖)
    (nz : deriv f a ≠ 0) :
    ball (f a) ((3-2*√2)*r*‖deriv f a‖) ⊆ f '' ball a r := by
  let s := (1-√2/2)*r
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hs : 0 < s := mul_pos (by nlinarith) hr
  have sr : s < r := mul_lt_of_lt_one_left hr (by have := Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2); linarith)
  have k : s - s^2/(r-s) = (3-2*√2)*r := by
    field_simp [sub_pos.mpr sr]
    unfold s
    ring_nf
    simp [sq]
    ring
  intro w hw
  rw [mem_ball,dist_eq_norm] at hw
  let g := fun z => f z - f a
  let h := fun z => f z - w
  have sub := closedBall_subset_closedBall sr.le (x := a)
  have dg : AnalyticOnNhd ℂ g (closedBall a s) :=
    fun z hz => (d z (sub hz)).sub analyticAt_const
  have bd (z : ℂ) (hz : z ∈ sphere a s) : ‖h z - g z‖ < ‖g z‖ := by
    have e : ‖z-a‖ = s := by simpa [mem_sphere,dist_eq_norm] using hz
    have l := segmentBound hr d b (e.trans_lt sr)
    rw [e] at l
    rw [show h z - g z = -(w-f a) by unfold h g; ring,norm_neg]
    apply hw.trans_le
    rw [← k]
    unfold g
    exact le_trans (le_of_eq (by ring)) l
  have eq := compare hs dg (g := h) (fun z hz => (d z (sub hz)).sub analyticAt_const) bd
  have fin := finiteZeros hs.le dg (fun z hz => norm_pos_iff.mp
    ((norm_nonneg _).trans_lt (bd z hz)))
  have ga := dg a (mem_closedBall_self hs.le)
  have za : g a = 0 := sub_self _
  have one := ga.analyticOrderAt_eq_one_of_zero_deriv_ne_zero za
    (by simpa [g,deriv_sub_const] using nz)
  have pos : Argument.count g (closedBall a s) ≠ 0 := by
    rw [Argument.count,dite_eq_left fin]
    have mem : a ∈ fin.toFinset := fin.mem_toFinset.mpr ⟨mem_closedBall_self hs.le,za⟩
    apply ne_of_gt
    apply lt_of_lt_of_le _ (Finset.single_le_sum (f := analyticOrderNatAt g) (fun _ _ => Nat.zero_le _) mem)
    simp [analyticOrderNatAt,one]
  rw [eq] at pos
  obtain ⟨z,hz,ez⟩ := hasZero pos
  exact ⟨z,closedBall_subset_ball sr hz,sub_eq_zero.mp ez⟩


/-- ana.conformal.bloch.proof (a). Maximise the weighted derivative. -/
theorem unitDisc (d : AnalyticOnNhd ℂ f (closedBall 0 1)) (h : deriv f 0 = 1) :
    ∃ c, ball c (1/12) ⊆ f '' ball 0 1 := by
  have D : AnalyticOnNhd ℂ (deriv f) (closedBall 0 1) := fun z hz => (d z hz).deriv
  obtain ⟨p,hp,m⟩ := (isCompact_closedBall (0:ℂ) 1).exists_isMaxOn
    ⟨0,mem_closedBall_self zero_le_one⟩
    (D.continuousOn.norm.mul (continuousOn_const (c := (1:ℝ)) |>.sub continuousOn_id.norm))
  have big : 1 ≤ ‖deriv f p‖ * (1-‖p‖) := by
    simpa [h] using m (mem_closedBall_self zero_le_one)
  have pn : ‖p‖ < 1 := by
    by_contra! e
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (norm_nonneg (deriv f p)) (sub_nonpos.mpr e)]
  have nz : deriv f p ≠ 0 := by intro e; rw [e,norm_zero,zero_mul] at big; linarith
  let t := (1-‖p‖)/2
  have ht : 0 < t := by unfold t; linarith
  have gap (z : ℂ) (hz : z ∈ closedBall p t) : t ≤ 1-‖z‖ := by
    rw [mem_closedBall,dist_eq_norm] at hz
    unfold t at *
    linarith [norm_sub_norm_le z p]
  have sub : closedBall p t ⊆ ball 0 1 := fun z hz => by
    rw [mem_ball,dist_zero_right]; linarith [gap z hz]
  have b (z : ℂ) (hz : z ∈ closedBall p t) : ‖deriv f z‖ ≤ 2*‖deriv f p‖ := by
    apply le_of_mul_le_mul_right _ ht
    apply (mul_le_mul_of_nonneg_left (gap z hz) (norm_nonneg _)).trans
    apply (m (ball_subset_closedBall (sub hz))).trans
    change ‖deriv f p‖ * (1-‖p‖) ≤ _
    unfold t
    exact le_of_eq (by ring)
  refine ⟨f p, (ball_subset_ball ?_).trans ((cover ht
    (d.mono (sub.trans ball_subset_closedBall)) b nz).trans (image_mono (ball_subset_closedBall.trans sub)))⟩
  have k : 1/6 ≤ 3-2*√2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  unfold t
  nlinarith [mul_le_mul k big zero_le_one (by linarith)]

/-- ana.conformal.bloch.proof (b). Rescale about a point with nonzero derivative. -/
theorem entire (d : Differentiable ℂ f) (nc : ¬ ∀ z, f z = f 0) (ρ : ℝ) (hr : 0 < ρ) :
    ∃ c, ball c ρ ⊆ range f := by
  obtain ⟨a,ha⟩ : ∃ a, deriv f a ≠ 0 := by
    by_contra! e
    exact nc fun z => is_const_of_deriv_eq_zero d e z 0
  let R := 12*ρ/‖deriv f a‖
  have hp := norm_pos_iff.mpr ha
  have hR : 0 < R := by unfold R; positivity
  let A := (R:ℂ)*deriv f a
  have hn : ‖A‖ = 12*ρ := by
    rw [show A = _ from rfl,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]
    exact div_mul_cancel₀ _ hp.ne'
  have na := norm_pos_iff.mp (show 0 < ‖A‖ by rw [hn]; positivity)
  let g := fun z : ℂ => f (a + R*z)/A
  have dg : Differentiable ℂ g := by unfold g; fun_prop
  have e : deriv g 0 = 1 := by
    have H := ((d _).hasDerivAt.comp (0:ℂ)
      (((hasDerivAt_id' (0:ℂ)).const_mul (R:ℂ)).const_add a)).div_const A
    apply HasDerivAt.deriv
    simp only [mul_zero,add_zero,mul_one,mul_comm (deriv f a)] at H
    rw [← div_self na] 
    exact H
  obtain ⟨c,hc⟩ := unitDisc (dg.differentiableOn.analyticOnNhd isOpen_univ |>.mono (subset_univ _)) e
  refine ⟨c*A, fun w hw => ?_⟩
  rw [mem_ball,dist_eq_norm] at hw
  have inB : w/A ∈ ball c (1/12) := by
    rw [mem_ball,dist_eq_norm,div_sub' na,mul_comm A c,norm_div,hn,div_lt_iff₀ (by positivity)]
    linarith
  obtain ⟨z,_,hz⟩ := hc inB
  exact ⟨a+R*z,(div_left_inj₀ na).mp hz⟩

/-- ana.conformal.bloch.proof. Both the unit disc and entire function conclusions. -/
theorem bloch :
    (∀ g : ℂ → ℂ, AnalyticOnNhd ℂ g (closedBall 0 1) → deriv g 0 = 1 →
      ∃ c, ball c (1/12) ⊆ g '' ball 0 1) ∧
    (∀ g : ℂ → ℂ, Differentiable ℂ g → (¬ ∀ z, g z = g 0) →
      ∀ ρ : ℝ, 0 < ρ → ∃ c, ball c ρ ⊆ range g) :=
  ⟨fun _ => unitDisc,fun _ => entire⟩

end Arche.Lessons.Conformal.Bloch

