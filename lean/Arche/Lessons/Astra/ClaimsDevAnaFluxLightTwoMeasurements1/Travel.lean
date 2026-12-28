import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaFluxLightTwoMeasurements1.Travel

variable {h k : ℝ → ℝ} {c v : ℝ}

/-- Integrate a relation between the two slopes, fixing the constant outside the bump. -/
private theorem proportional (dh : Differentiable ℝ h) (dk : Differentiable ℝ k)
    {r : ℝ} (hr : h r = 0) (kr : k r = 0) (eq : ∀ x, deriv h x = v * deriv k x)
    (x : ℝ) : h x = v * k x := by
  let f (z : ℝ) := h z - v * k z
  have df : Differentiable ℝ f := dh.sub (dk.const_mul v)
  have dz (z : ℝ) : deriv f z = 0 := by
    exact ((dh z).hasDerivAt.sub ((dk z).hasDerivAt.const_mul v)).deriv.trans
      (sub_eq_zero.mpr (eq z))
  have e := is_const_of_deriv_eq_zero df dz x r
  simpa [f,hr,kr,sub_eq_zero] using e

private theorem temporal (dh : Differentiable ℝ h) (x v : ℝ) :
    deriv (fun t => h (x-v*t)) 0 = -v * deriv h x := by
  have e := ((hasDerivAt_id' (0 : ℝ)).const_mul v).const_sub x
  have d := ((dh _).hasDerivAt.comp (0 : ℝ) e).deriv
  simpa [Function.comp_def, mul_comm] using d

theorem m3 (hc : 0 < c) (hv : 0 < v) (dh : ContDiff ℝ 1 h) (dk : ContDiff ℝ 1 k)
    (far : ∃ R : ℝ, ∀ x, R < |x| → h x = 0 ∧ k x = 0) (nz : h ≠ 0)
    (first : ∀ x t : ℝ, deriv (fun y => h (y-v*t)) x = -deriv (fun s => k (x-v*s)) t)
    (second : ∀ x t : ℝ, deriv (fun y => k (y-v*t)) x =
      -(1/c^2) * deriv (fun s => h (x-v*s)) t) :
    v = c ∧ ∀ x, k x = h x / c := by
  obtain ⟨R,hR⟩ := far
  obtain ⟨hr,kr⟩ := hR (R+1) (lt_of_lt_of_le (by linarith) (le_abs_self _))
  have dh' := dh.differentiable one_ne_zero
  have dk' := dk.differentiable one_ne_zero
  have one (x : ℝ) : deriv h x = v * deriv k x := by
    have e := first x 0
    rw [temporal dk'] at e
    simpa using e
  have two (x : ℝ) : deriv k x = v/c^2 * deriv h x := by
    have e := second x 0
    rw [temporal dh'] at e
    simp only [mul_zero,sub_zero] at e
    rw [e]
    ring
  have hk := proportional dh' dk' hr kr one
  have kh := proportional dk' dh' kr hr two
  obtain ⟨x,hx⟩ := Function.ne_iff.mp nz
  change h x ≠ 0 at hx
  have e : v^2 = c^2 := by
    have he := hk x
    rw [kh] at he
    field_simp at he
    exact he.symm
  have ev := (sq_eq_sq₀ hv.le hc.le).mp e
  refine ⟨ev, fun y => (eq_div_iff hc.ne').mpr ?_⟩
  rw [hk y, ev, mul_comm]

theorem m5 (dh : Differentiable ℝ h) (dk : Differentiable ℝ k)
    (far : ∃ R : ℝ, ∀ x, R < |x| → h x = 0 ∧ k x = 0)
    (first : ∀ x, deriv h x = v * deriv k x) (second : ∀ x, deriv k x = 0) :
    h = 0 ∧ k = 0 := by
  obtain ⟨R,hR⟩ := far
  obtain ⟨hr,kr⟩ := hR (R+1) (lt_of_lt_of_le (by linarith) (le_abs_self _))
  have dz (x : ℝ) : deriv h x = 0 := by rw [first, second, mul_zero]
  exact ⟨funext fun x => (is_const_of_deriv_eq_zero dh dz x _).trans hr,
    funext fun x => (is_const_of_deriv_eq_zero dk second x _).trans kr⟩

end Arche.Lessons.Astra.ClaimsDevAnaFluxLightTwoMeasurements1.Travel
