import Mathlib

namespace Arche.Lessons.Curves.FalseClosed
open Real MeasureTheory

noncomputable def turn (a : ℝ) := Complex.exp (a * Complex.I)
noncomputable def river (s : ℝ) := ∫ u in (0 : ℝ)..s, turn (sin u)

lemma turn_re (a : ℝ) : (turn a).re = cos a := by
  simp [turn, Complex.exp_mul_I, ← Complex.ofReal_cos]

/-- geo.curves.false-closed.witness. The cosine curvature witness. -/
theorem witness :
    (∀ s, HasDerivAt river (turn (sin s)) s ∧ ‖turn (sin s)‖ = 1 ∧
      HasDerivAt sin (cos s) s) ∧ Function.Periodic cos (2 * π) ∧
    StrictMono (fun s => (river s).re) ∧
    ∀ L, Function.Periodic river L → L = 0 := by
  have hc : Continuous (fun u => turn (sin u)) := by unfold turn; fun_prop
  have hd (s : ℝ) : HasDerivAt river (turn (sin s)) s :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have hm : StrictMono (fun s => (river s).re) := by
    apply strictMono_of_deriv_pos
    intro s
    have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (hd s)
    change 0 < deriv (Complex.reCLM ∘ river) s
    rw [hr.deriv]
    change 0 < (turn (sin s)).re
    rw [turn_re]
    have h := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg (sin s))
      (show 1 ≤ π by linarith [pi_gt_three]) (abs_sin_le_one s)
    rw [cos_abs] at h
    exact lt_of_lt_of_le (cos_pos_of_mem_Ioo ⟨by linarith [pi_gt_three],
      by linarith [pi_gt_three]⟩) h
  refine ⟨fun s => ⟨hd s, by simp [turn, Complex.norm_exp], hasDerivAt_sin s⟩, cos_periodic, hm, ?_⟩
  intro L h
  apply hm.injective
  exact congrArg Complex.re (by simpa using h 0)

/-- geo.curves.false-closed.witness. Translation in the parameter acts by a rigid motion. -/
theorem motion (γ : ℝ → ℂ) (θ κ : ℝ → ℝ) (L : ℝ)
    (hg : ∀ s, HasDerivAt γ (turn (θ s)) s)
    (ht : ∀ s, HasDerivAt θ (κ s) s) (hc : Continuous κ)
    (hp : Function.Periodic κ L) :
    ∃ b : ℂ, ∀ s, γ (s + L) = turn (∫ x in (0 : ℝ)..L, κ x) * γ s + b := by
  let α := ∫ x in (0 : ℝ)..L, κ x
  have ha (s : ℝ) : θ (s + L) = θ s + α := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => ht x) (hc.intervalIntegrable s (s+L))
    rw [hp.intervalIntegral_add_eq s 0, zero_add] at h
    unfold α
    linarith
  let f := fun s => γ (s+L) - turn α * γ s
  have hf (s : ℝ) : HasDerivAt f 0 s := by
    have d := ((hg (s+L)).scomp s ((hasDerivAt_id' s).add_const L)).sub
      ((hg s).const_mul (turn α))
    rw [ha, add_comm (θ s), show turn (α + θ s) = turn α * turn (θ s) by
      simp [turn, add_mul, Complex.exp_add]] at d
    simp only [one_smul, sub_self] at d; exact d
  refine ⟨f 0, fun s => ?_⟩
  have h := is_const_of_deriv_eq_zero (fun x => (hf x).differentiableAt)
    (fun x => (hf x).deriv) s 0
  exact (sub_eq_iff_eq_add'.mp h)

/-- geo.curves.false-closed.witness. Reduced rational turns give rotations of exact order. -/
theorem rational (γ : ℝ → ℂ) (θ κ : ℝ → ℝ) (L : ℝ)
    (hg : ∀ s, HasDerivAt γ (turn (θ s)) s)
    (ht : ∀ s, HasDerivAt θ (κ s) s) (hc : Continuous κ)
    (hp : Function.Periodic κ L) (r : ℚ) (hq : 1 < r.den)
    (hr : (∫ x in (0 : ℝ)..L, κ x) / (2 * π) = r) :
    ∃ c z : ℂ, IsPrimitiveRoot z r.den ∧ (∀ s, γ (s+L) - c = z * (γ s - c)) ∧
      Function.Periodic γ (r.den * L) := by
  let z := turn (∫ x in (0 : ℝ)..L, κ x)
  have hz : IsPrimitiveRoot z r.den := by
    unfold z turn
    rw [(div_eq_iff (by positivity : 2 * π ≠ 0)).mp hr]
    push_cast
    convert Complex.isPrimitiveRoot_exp_rat r using 2
    ring
  obtain ⟨b,hb⟩ := motion γ θ κ L hg ht hc hp
  let c := b / (1-z)
  have he : (1-z)*c = b := mul_div_cancel₀ _ (sub_ne_zero.mpr (hz.ne_one hq).symm)
  have hs (s : ℝ) : γ (s+L) - c = z * (γ s - c) := by
    rw [hb]
    change z * γ s + b - c = _
    linear_combination -he
  refine ⟨c,z,hz,hs,fun s => ?_⟩
  have hi (n : ℕ) : γ (s + n * L) - c = z^n * (γ s - c) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, hs, ih, pow_succ']
      ring
  simpa [hz.pow_eq_one] using hi r.den

end Arche.Lessons.Curves.FalseClosed
