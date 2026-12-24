import Mathlib
open Set Filter Topology Real
namespace Arche.Lessons.Derivatives.Sign

variable {I : Set ℝ} {f : ℝ → ℝ} {x : ℝ}

/-- ana.deriv.sign.proof, step 2. Compare the slopes on both sides before taking the limit. -/
theorem slopeSign (hm : MonotoneOn f I) (hx : x ∈ interior I)
    (hd : DifferentiableAt ℝ f x) : 0 ≤ deriv f x := by
  apply ge_of_tendsto hd.hasDerivAt.tendsto_slope
  filter_upwards [mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hx)] with y hy
  rw [slope_def_field]
  rcases le_total x y with h|h
  · exact div_nonneg (sub_nonneg.mpr (hm (interior_subset hx) hy h)) (sub_nonneg.mpr h)
  · exact div_nonneg_of_nonpos (sub_nonpos.mpr (hm hy (interior_subset hx) h)) (sub_nonpos.mpr h)

/-- ana.deriv.sign.proof. Apply the cited mean value theorem between arbitrary points. -/
theorem sign (hi : I.OrdConnected) (hc : ContinuousOn f I)
    (hd : ∀ t ∈ interior I, DifferentiableAt ℝ f t) :
    ((∀ t ∈ interior I, deriv f t = 0) → ∀ u ∈ I, ∀ v ∈ I, f u = f v) ∧
    ((∀ t ∈ interior I, 0 ≤ deriv f t) ↔ MonotoneOn f I) ∧
    ((∀ t ∈ interior I, 0 < deriv f t) → StrictMonoOn f I) := by
  have chord : ∀ u ∈ I, ∀ v ∈ I, u < v →
      ∃ z ∈ interior I, f v - f u = deriv f z * (v-u) := by
    intro u hu v hv h
    have sub := hi.out hu hv
    have ins : Ioo u v ⊆ interior I := interior_maximal (Ioo_subset_Icc_self.trans sub) isOpen_Ioo
    obtain ⟨z,hz,e⟩ := exists_deriv_eq_slope f h (hc.mono sub)
      (fun t ht => (hd t (ins ht)).differentiableWithinAt)
    exact ⟨z,ins hz,((eq_div_iff (sub_ne_zero.mpr h.ne')).mp e).symm⟩
  refine ⟨?_,⟨?_,fun hm t ht => slopeSign hm ht (hd t ht)⟩,?_⟩
  · intro h
    have eq : ∀ u ∈ I, ∀ v ∈ I, u < v → f u = f v := by
      intro u hu v hv l
      obtain ⟨z,hz,e⟩ := chord u hu v hv l
      rw [h z hz, zero_mul] at e
      exact (sub_eq_zero.mp e).symm
    intro u hu v hv
    rcases lt_trichotomy u v with l|e|l
    · exact eq u hu v hv l
    · rw [e]
    · exact (eq v hv u hu l).symm
  · intro h u hu v hv l
    rcases l.eq_or_lt with e|l
    · exact (congrArg f e).le
    obtain ⟨z,hz,e⟩ := chord u hu v hv l
    exact sub_nonneg.mp (e.symm ▸ mul_nonneg (h z hz) (sub_nonneg.mpr l.le))
  · intro h u hu v hv l
    obtain ⟨z,hz,e⟩ := chord u hu v hv l
    exact sub_pos.mp (e.symm ▸ mul_pos (h z hz) (sub_pos.mpr l))

private lemma wave (c : ℝ) :
    HasDerivAt (fun t : ℝ => t^2 * sin (c/t)) 0 0 := by
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  have ht : Tendsto (fun t : ℝ => |t|) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := {0}ᶜ))).abs
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun t => abs_nonneg _)
  intro t
  simp only [slope_def_field, zero_pow (by decide : 2 ≠ 0),
    zero_mul, sub_zero]
  by_cases h : t = 0
  · simp [h]
  rw [show t^2 * sin (c/t) / t = t * sin (c/t) by field_simp, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)

noncomputable def returning (t : ℝ) := t^2 * sin (π/t)

/-- ana.deriv.false-no-return.witness. Both returns and positive excursions occur in every radius. -/
theorem returns : returning 0 = 0 ∧ HasDerivAt returning 0 0 ∧
    (∀ n : ℕ, 0 < n → returning (1/n) = 0) ∧
    (∀ n : ℕ, returning (2/(4*n+1)) = (2/(4*(n:ℝ)+1))^2) ∧
    ∀ δ : ℝ, 0 < δ → (∃ h ∈ Ioo 0 δ, returning h = returning 0) ∧
      ∃ h ∈ Ioo 0 δ, returning h > returning 0 := by
  have zero : returning 0 = 0 := by simp [returning]
  have ret : ∀ n : ℕ, 0 < n → returning (1/n) = 0 := by
    intro n hn
    simp [returning,mul_comm π, sin_nat_mul_pi]
  have rise : ∀ n : ℕ, returning (2/(4*n+1)) = (2/(4*(n:ℝ)+1))^2 := by
    intro n
    unfold returning
    rw [div_div_eq_mul_div, show π*(4*n+1)/2 = π/2 + n*(2*π) by ring,
      sin_add_nat_mul_two_pi, sin_pi_div_two, mul_one]
  refine ⟨zero,wave π,ret,rise,?_⟩
  intro δ hδ
  obtain ⟨n,hn⟩ := exists_nat_gt (1/δ)
  have np := (one_div_pos.mpr hδ).trans hn
  have big := (div_lt_iff₀ hδ).mp hn
  rw [zero]
  exact ⟨⟨1/n,⟨by positivity,(div_lt_iff₀ np).mpr (by linarith)⟩,ret n (by exact_mod_cast np)⟩,
    ⟨2/(4*n+1),⟨by positivity,(div_lt_iff₀ (by positivity)).mpr (by linarith)⟩,
      by rw [rise]; positivity⟩⟩

noncomputable def ripple (t : ℝ) := t + 2*t^2*sin (1/t)

/-- ana.deriv.false-local-increase.witness. Compute the derivative off zero. -/
theorem rippleAway (hx : x ≠ 0) :
    HasDerivAt ripple (1 + 4*x*sin (1/x) - 2*cos (1/x)) x := by
  have h := hasDerivAt_id' x
  have inv : HasDerivAt (fun t : ℝ => 1/t) (-1/x^2) x := by
    simp only [one_div]; exact h.inv hx
  convert h.add ((((h.pow 2).const_mul 2)).mul inv.sin) using 1
  · rfl
  norm_num
  field_simp
  ring

/-- ana.deriv.false-local-increase.witness. Derivative one at zero, minus one arbitrarily close. -/
theorem ripples : Differentiable ℝ ripple ∧ HasDerivAt ripple 1 0 ∧
    (∀ n : ℕ, 0 < n → deriv ripple (1/(2*π*n)) = -1) ∧
    ∀ δ : ℝ, 0 < δ → ¬ StrictMonoOn ripple (Ioo (-δ) δ) := by
  have zero : HasDerivAt ripple 1 0 := by
    unfold ripple
    simp only [mul_assoc]
    have d := (hasDerivAt_id' (0 : ℝ)).add ((wave 1).const_mul 2)
    rw [mul_zero,add_zero] at d
    exact d
  have diff : Differentiable ℝ ripple := by
    intro t
    by_cases h : t = 0
    · exact h.symm ▸ zero.differentiableAt
    exact (rippleAway h).differentiableAt
  have neg : ∀ n : ℕ, 0 < n → deriv ripple (1/(2*π*n)) = -1 := by
    intro n hn
    have sn := sin_add_nat_mul_two_pi 0 n
    simp only [zero_add,sin_zero] at sn
    rw [(rippleAway (show (1:ℝ)/(2*π*n) ≠ 0 by positivity)).deriv,
      one_div_one_div, mul_comm (2*π) (n:ℝ), sn,cos_nat_mul_two_pi]
    norm_num
  refine ⟨diff,zero,neg,?_⟩
  intro δ hδ hm
  obtain ⟨n,hn⟩ := exists_nat_gt (1/(δ*(2*π)))
  have np : 0 < (n : ℝ) := lt_trans (by positivity) hn
  have big := (div_lt_iff₀ (by positivity)).mp hn
  have hx : 1/(2*π*n) ∈ interior (Ioo (-δ) δ) := by
    rw [isOpen_Ioo.interior_eq]
    exact ⟨lt_trans (neg_neg_of_pos hδ) (by positivity),
      (div_lt_iff₀ (by positivity)).mpr (by linarith)⟩
  have h := slopeSign hm.monotoneOn hx (diff _)
  rw [neg n (by exact_mod_cast np)] at h
  norm_num at h

/-- ana.deriv.sign.proof, remarks. The gap in the domain allows two constants. -/
theorem gap :
    let U := Ioo (0:ℝ) 1 ∪ Ioo 2 3
    let g := fun t : ℝ => if t < 1 then (0:ℝ) else 1
    (∀ t ∈ U, HasDerivAt g 0 t) ∧ ∃ u ∈ U, ∃ v ∈ U, g u ≠ g v := by
  intro U g
  constructor
  · intro t ht
    rcases ht with h|h
    · apply (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq
      filter_upwards [gt_mem_nhds h.2] with z hz
      exact ite_eq_left hz
    · apply (hasDerivAt_const t (1:ℝ)).congr_of_eventuallyEq
      filter_upwards [lt_mem_nhds h.1] with z hz
      exact ite_eq_right (not_lt.mpr ((by norm_num : (1:ℝ) ≤ 2).trans (le_of_lt hz)))
  · exact ⟨1/2,by norm_num [U],5/2,by norm_num [U],by norm_num [g]⟩

/-- ana.deriv.sign.proof, remarks. The strictly increasing cube has a horizontal tangent. -/
theorem cube : StrictMono (fun t : ℝ => t^3) ∧ HasDerivAt (fun t : ℝ => t^3) 0 0 := by
  refine ⟨Odd.strictMono_pow (by decide : Odd 3),?_⟩
  simpa using (hasDerivAt_pow 3 (0:ℝ))

/-- ana.deriv.false-no-return.witness. Nonzero limiting slope excludes returns. -/
theorem noReturn (h : deriv f x ≠ 0) : ∀ᶠ y in 𝓝[≠] x, f y ≠ f x := by
  have hd : DifferentiableAt ℝ f x := by
    by_contra hn
    exact h (deriv_zero_of_not_differentiableAt hn)
  filter_upwards [hd.hasDerivAt.tendsto_slope.eventually (eventually_ne_nhds h)] with y hy
  intro e
  exact hy (by simp [slope_def_field,e])

/-- ana.deriv.false-local-increase.witness. Positive slope compares values with the base point. -/
theorem compareZero (h : 0 < deriv f 0) :
    ∀ᶠ y in 𝓝[≠] (0:ℝ), (y < 0 → f y < f 0) ∧ (0 < y → f 0 < f y) := by
  have hd : DifferentiableAt ℝ f 0 := by
    by_contra hn
    exact h.ne' (deriv_zero_of_not_differentiableAt hn)
  filter_upwards [hd.hasDerivAt.tendsto_slope.eventually (lt_mem_nhds h)] with y hy
  change 0 < slope f 0 y at hy
  rw [slope_def_field,sub_zero] at hy
  constructor
  · intro l
    exact sub_neg.mp (by simpa using (lt_div_iff_of_neg l).mp hy)
  · intro l
    exact sub_pos.mp (by simpa using (lt_div_iff₀ l).mp hy)

/-- ana.deriv.false-local-increase.witness. Continuity preserves strict positivity nearby. -/
theorem continuousSlope (h : 0 < deriv f 0) (hc : ContinuousAt (deriv f) 0) :
    ∃ δ : ℝ, 0 < δ ∧ (∀ t ∈ Ioo (-δ) δ, 0 < deriv f t) ∧ StrictMonoOn f (Ioo (-δ) δ) := by
  obtain ⟨δ,hδ,sub⟩ := Metric.mem_nhds_iff.mp (hc.preimage_mem_nhds (lt_mem_nhds h))
  have pos : ∀ t ∈ Ioo (-δ) δ, 0 < deriv f t := by
    intro t ht
    exact sub (by simpa [Metric.mem_ball, Real.dist_eq, abs_lt] using ht)
  have diff : ∀ t ∈ Ioo (-δ) δ, DifferentiableAt ℝ f t := by
    intro t ht
    by_contra hn
    exact (pos t ht).ne' (deriv_zero_of_not_differentiableAt hn)
  exact ⟨δ,hδ,pos,(sign ordConnected_Ioo (fun t ht => (diff t ht).continuousAt.continuousWithinAt)
    (fun t ht => diff t (interior_subset ht))).2.2 (fun t ht => pos t (interior_subset ht))⟩
end Arche.Lessons.Derivatives.Sign
