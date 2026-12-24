import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Arche.Lessons.HyperbolicDynamics.Splitting
import Arche.Lessons.HyperbolicDynamics.Global

/-! # The theorem of Hartman and Grobman -/

namespace Arche.Lessons.HyperbolicDynamics.Hartman

open Filter Topology Metric

section Cutoff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The radial retraction to the closed ball of radius `r`. -/
noncomputable def retract (r : ℝ) (x : E) : E := if ‖x‖ ≤ r then x else (r / ‖x‖) • x

theorem norm_retract {r : ℝ} (hr : 0 < r) (x : E) : ‖retract r x‖ ≤ r := by
  unfold retract
  split_ifs with h
  · exact h
  · have : 0 < ‖x‖ := hr.trans (not_le.1 h)
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ this.ne']

theorem retract_lipschitz {r : ℝ} (hr : 0 < r) (x y : E) :
    ‖retract r x - retract r y‖ ≤ 2 * ‖x - y‖ := by
  wlog hxy : ‖y‖ ≤ ‖x‖ generalizing x y with H
  · rw [norm_sub_rev, norm_sub_rev x y]; exact H y x (not_le.1 hxy).le
  have htri : ‖x‖ - ‖y‖ ≤ ‖x - y‖ := norm_sub_norm_le x y
  unfold retract
  by_cases hx : ‖x‖ ≤ r
  · rw [ite_eq_left hx, ite_eq_left (hxy.trans hx)]; linarith [norm_nonneg (x - y)]
  have hx0 : 0 < ‖x‖ := hr.trans (not_le.1 hx)
  have hq : r / ‖x‖ ≤ 1 := (div_le_one hx0).2 (not_le.1 hx).le
  rw [ite_eq_right hx]
  by_cases hy : ‖y‖ ≤ r
  · rw [ite_eq_left hy]
    have e : (r / ‖x‖) • x - y = (x - y) - (1 - r / ‖x‖) • x := by module
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (by linarith), sub_mul, div_mul_cancel₀ _ hx0.ne']
    linarith
  · have hy0 : 0 < ‖y‖ := hr.trans (not_le.1 hy)
    rw [ite_eq_right hy]
    have e : (r / ‖x‖) • x - (r / ‖y‖) • y =
        (r / ‖x‖) • (x - y) - (r / ‖y‖ - r / ‖x‖) • y := by module
    have h2 : 0 ≤ r / ‖y‖ - r / ‖x‖ := sub_nonneg.2 (by gcongr)
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg h2, sub_mul,
      div_mul_cancel₀ _ hy0.ne']
    have h3 : r - r / ‖x‖ * ‖y‖ = r / ‖x‖ * (‖x‖ - ‖y‖) := by field_simp
    rw [h3]
    nlinarith [norm_nonneg (x - y), sub_nonneg.2 hxy]

/-- Step 1: outside a small ball the map is replaced by one that differs from its derivative at
`0` by a bounded map with a small Lipschitz constant. -/
theorem cutoff {U : Set E} (hU : IsOpen U) (h0 : (0 : E) ∈ U) {F : E → E} (hF : ContDiffOn ℝ 1 F U)
    (hF0 : F 0 = 0) {A : E →L[ℝ] E} (hA : HasFDerivAt F A 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, closedBall 0 r ⊆ U ∧ (∀ x ∈ closedBall (0 : E) r, ‖fderiv ℝ F x - A‖ ≤ ε / 2) ∧
      ∃ φ : E → E, (∃ C, ∀ x, ‖φ x‖ ≤ C) ∧ (∀ x y, ‖φ x - φ y‖ ≤ ε * ‖x - y‖) ∧
        ∀ x ∈ closedBall (0 : E) r, F x = A x + φ x := by
  have hc : ContinuousAt (fun x => ‖fderiv ℝ F x - A‖) 0 :=
    (((hF.continuousOn_fderiv_of_isOpen hU le_rfl).continuousAt (hU.mem_nhds h0)).sub
      continuousAt_const).norm
  have hc' : ∀ᶠ x in 𝓝 (0 : E), ‖fderiv ℝ F x - A‖ ≤ ε / 2 := by
    refine hc.eventually_le_const ?_
    simpa [hA.fderiv] using hε
  obtain ⟨r, hr, hrs⟩ := nhds_basis_closedBall.mem_iff.1 (hc'.and (hU.mem_nhds h0))
  have hmv (x) (hx : x ∈ closedBall (0 : E) r) (y) (hy : y ∈ closedBall (0 : E) r) :
      ‖(F x - A x) - (F y - A y)‖ ≤ ε / 2 * ‖x - y‖ := by
    refine (convex_closedBall (0 : E) r).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun x => F x - A x) (f' := fun x => fderiv ℝ F x - A) (fun z hz => ?_)
      (fun z hz => (hrs hz).1) hy hx
    exact (((hF.differentiableOn one_ne_zero).differentiableAt
      (hU.mem_nhds (hrs hz).2)).hasFDerivAt.sub A.hasFDerivAt).hasFDerivWithinAt
  have hm (x : E) : retract r x ∈ closedBall (0 : E) r := by
    simpa using norm_retract hr x
  refine ⟨r, hr, fun x hx => (hrs hx).2, fun x hx => (hrs hx).1,
    fun x => F (retract r x) - A (retract r x), ⟨ε / 2 * r, fun x => ?_⟩, fun x y => ?_,
    fun x hx => ?_⟩
  · have := hmv _ (hm x) 0 (by simpa using hr.le)
    rw [hF0, map_zero, sub_zero, sub_zero, sub_zero] at this
    exact this.trans (by gcongr; exact norm_retract hr x)
  · refine (hmv _ (hm x) _ (hm y)).trans ?_
    nlinarith [retract_lipschitz hr x y]
  · have : retract r x = x := ite_eq_left (by simpa using hx)
    simp only [this]; abel

/-- A continuously differentiable map differs from its linear approximations by terms with a small
Lipschitz constant, uniformly on bounded sets. -/
theorem uniform_approx [FiniteDimensional ℝ E] {f : E → E} {f' : E → E →L[ℝ] E} {R' R : ℝ}
    (hR : R' < R) (hc : ContinuousOn f' (closedBall 0 R))
    (hd : ∀ y ∈ ball (0 : E) R, HasFDerivAt f (f' y) y) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ x ∈ closedBall (0 : E) R', (∀ v, ‖v‖ ≤ δ → ‖f' (x + v) - f' x‖ ≤ η) ∧
      ∀ v v', ‖v‖ ≤ δ → ‖v'‖ ≤ δ → ‖f (x + v) - f (x + v') - f' x (v - v')‖ ≤ η * ‖v - v'‖ := by
  have := FiniteDimensional.proper_real E
  have hu := (isCompact_closedBall (0 : E) R).uniformContinuousOn_of_continuous hc
  obtain ⟨δ₀, h0, h1⟩ := Metric.uniformContinuousOn_iff.1 hu η hη
  refine ⟨min (δ₀ / 2) ((R - R') / 2), lt_min (by linarith) (by linarith), fun x hx => ?_⟩
  rw [mem_closedBall_zero_iff] at hx
  have hb (v : E) (hv : ‖v‖ ≤ min (δ₀ / 2) ((R - R') / 2)) : ‖x + v‖ < R := by
    have := (norm_add_le x v).trans (add_le_add hx (hv.trans (min_le_right _ _)))
    linarith
  have h2 (v : E) (hv : ‖v‖ ≤ min (δ₀ / 2) ((R - R') / 2)) : ‖f' (x + v) - f' x‖ ≤ η := by
    rw [← dist_eq_norm]
    refine (h1 _ (by simpa using (hb v hv).le) x (by simpa using hx.trans hR.le) ?_).le
    rw [dist_eq_norm, add_sub_cancel_left]
    linarith [hv.trans (min_le_left _ _)]
  refine ⟨h2, fun v v' hv hv' => ?_⟩
  have h3 := (convex_closedBall x (min (δ₀ / 2) ((R - R') / 2))).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f := f) (f' := f') (φ := f' x) (C := η) (x := x + v') (y := x + v) (fun z hz => ?_)
    (fun z hz => ?_) (by simpa using hv') (by simpa using hv)
  · simpa using h3
  · rw [mem_closedBall, dist_eq_norm] at hz
    have := hb _ hz
    rw [add_sub_cancel] at this
    exact (hd z (by simpa using this)).hasFDerivWithinAt
  · rw [mem_closedBall, dist_eq_norm] at hz
    simpa using h2 _ hz

end Cutoff

/-- Step 2 for a space whose norm is adapted. -/
theorem hartman_adapted {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {A : E ≃L[ℝ] E} {lam : ℝ} (h : Adapted A lam) {U : Set E} (hU : IsOpen U) (h0 : (0 : E) ∈ U)
    {F : E → E} (hF : ContDiffOn ℝ 1 F U) (hF0 : F 0 = 0)
    (hA : HasFDerivAt F (A : E →L[ℝ] E) 0) :
    ∃ r > 0, ball 0 r ⊆ U ∧ ∃ H : E ≃ₜ E, H 0 = 0 ∧ ∀ x ∈ ball (0 : E) r, H (F x) = A (H x) := by
  set c := ‖(A.symm : E →L[ℝ] E)‖
  have hc : 0 ≤ c := norm_nonneg _
  obtain ⟨ε, hε, h1, h2⟩ : ∃ ε : ℝ, 0 < ε ∧ lam + ε < 1 ∧ ε * c < 1 := by
    refine ⟨min ((1 - lam) / 2) (1 / (c + 1)), lt_min (by linarith [h.lt_one]) (by positivity),
      ?_, ?_⟩
    · linarith [min_le_left ((1 - lam) / 2) (1 / (c + 1)), h.lt_one]
    · calc _ ≤ 1 / (c + 1) * c := by gcongr; exact min_le_right _ _
        _ < 1 := by rw [div_mul_eq_mul_div, div_lt_one (by positivity)]; linarith
  obtain ⟨r, hr, hrU, -, φ, hb, hl, hφ⟩ := cutoff hU h0 hF hF0 hA hε
  obtain ⟨-, -, u, ⟨-, hu⟩, -, hh, -⟩ := Global.global h hε h1 h2 φ (fun _ => 0) hb ⟨0, by simp⟩ hl
    (fun x y => by simp; positivity)
  let H : E ≃ₜ E := hh.homeomorph
  have hH (x) (hx : x ∈ ball (0 : E) r) : H (F x) = A (H x) := by
    have := congrFun hu x
    rw [hφ x (ball_subset_closedBall hx)]
    simpa [H] using this
  refine ⟨r, hr, ball_subset_closedBall.trans hrU, H, ?_, hH⟩
  -- `H 0` is a fixed point of `A`
  have hfix : A (H 0) = H 0 := by rw [← hH 0 (mem_ball_self hr), hF0]
  have hz := h.bound (Equiv.refl Unit) (ε := 0) (δ := 0) le_rfl (by linarith [h.lt_one])
    (fun _ => H 0) (fun _ => 0) ⟨_, fun _ => le_rfl⟩ (by simp) (by simp [hfix]) ()
  simpa using hz

/-- `top.hyperbolic-dynamics.hartman.proof`. The derivative of `F` at `0` is the hyperbolic map `A`,
and `h` is a homeomorphism between the open sets `h.source` and `h.target`. -/
theorem hartman {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set E} (hU : IsOpen U) (h0 : (0 : E) ∈ U) {F : E → E} (hF : ContDiffOn ℝ 1 F U)
    (hF0 : F 0 = 0) {A : E ≃L[ℝ] E} (hA : HasFDerivAt F (A : E →L[ℝ] E) 0) (hyp : Hyperbolic A) :
    ∃ h : OpenPartialHomeomorph E E, h.source ⊆ U ∧ 0 ∈ h.source ∧ h 0 = 0 ∧
      ∀ x ∈ h.source, F x ∈ h.source → h (F x) = A (h x) := by
  obtain ⟨E', i1, i2, i3, e, lam, ha⟩ := Splitting.exists_adapted A hyp
  have : CompleteSpace E' := FiniteDimensional.completeSpace ℝ E'
  have hF' : ContDiffOn ℝ 1 (fun y => e (F (e.symm y))) (e.symm ⁻¹' U) :=
    e.contDiff.comp_contDiffOn (hF.comp e.symm.contDiff.contDiffOn fun x hx => hx)
  have hA' : HasFDerivAt (fun y => e (F (e.symm y)))
      (((e.symm.trans A).trans e : E' ≃L[ℝ] E') : E' →L[ℝ] E') 0 := by
    have h1 : HasFDerivAt F (A : E →L[ℝ] E) (e.symm 0) := by rwa [map_zero]
    exact (e : E →L[ℝ] E').hasFDerivAt.comp 0 (h1.comp 0 (e.symm : E' →L[ℝ] E).hasFDerivAt)
  obtain ⟨r, hr, hrU, H, hH0, hH⟩ := hartman_adapted ha (hU.preimage e.symm.continuous)
    (by simpa using h0) hF' (by simp [hF0]) hA'
  let V : Set E := e ⁻¹' ball 0 r
  have hV : IsOpen V := isOpen_ball.preimage e.continuous
  let K : E ≃ₜ E := (e.toHomeomorph.trans H).trans e.symm.toHomeomorph
  have hK (x : E) : K x = e.symm (H (e x)) := rfl
  refine ⟨K.toOpenPartialHomeomorph.restrOpen V hV, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have : e x ∈ ball (0 : E') r := hx.2
    simpa using hrU this
  · exact ⟨trivial, by simpa [V] using hr⟩
  · change K 0 = 0
    rw [hK, map_zero, hH0, map_zero]
  · intro x hx _
    have := hH (e x) hx.2
    change K (F x) = A (K x)
    rw [hK, hK]
    simp only [e.symm_apply_apply] at this
    rw [this]
    simp

end Arche.Lessons.HyperbolicDynamics.Hartman
