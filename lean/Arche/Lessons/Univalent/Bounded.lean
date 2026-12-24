import Arche.Lessons.Univalent.Bieberbach

/-! x.ana.univalent.bounded: the second coefficient of a bounded function. -/

open Set Metric Filter Topology Complex
noncomputable section
namespace Arche.Lessons.Univalent.Bounded

open Arche.Lessons.Univalent.Defs

variable {f : ℂ → ℂ} {M : ℝ} {c : ℂ}

/-- Step 1. Composition with the rotated Koebe function of the disc of radius `M`. -/
lemma compose (h : S f) (hM : ∀ z ∈ D, ‖f z‖ < M) (hc : ‖c‖ = 1) :
    S (fun z => f z / (1 - c * f z / M)^2) ∧
    coeff (fun z => f z / (1 - c * f z / M)^2) 2 = coeff f 2 + 2 * c / M := by
  have pos : 0 < M := (norm_nonneg _).trans_lt (hM 0 zero_mem)
  have M0 : (M:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
  have maps : MapsTo (fun z => f z / M) D D := fun z hz => by
    rw [mem_D, norm_div, Complex.norm_real, Real.norm_of_nonneg pos.le, div_lt_one pos]
    exact hM z hz
  have form (z : ℂ) : f z / (1 - c * f z / M)^2 = M * rot c (f z / M) := by
    simp only [rot]
    rw [← mul_div_assoc, ← mul_div_assoc, mul_div_cancel_left₀ _ M0, ← mul_div_assoc]
  have den (z) (hz : z ∈ D) : 1 - c * f z / M ≠ 0 := by
    have := den_ne hc.le (maps hz)
    rwa [← mul_div_assoc] at this
  have diff : DifferentiableOn ℂ (fun z => f z / (1 - c * f z / M)^2) D := by
    simp_rw [form]
    exact ((rot_diff hc.le).comp (h.diff.div_const _) maps).const_mul _
  obtain ⟨q, dq, eq, q0⟩ := h.expand
  have at0 := nhds_D zero_mem
  have cont : ContinuousAt (fun z => q z + (1 + z * q z)^2 * (2 * c / M - c^2 * f z / M^2) /
      (1 - c * f z / M)^2) 0 := by
    have cq := (dq.differentiableAt at0).continuousAt
    have cf := (h.diff.differentiableAt at0).continuousAt
    have ne : (1 - c * f 0 / M)^2 ≠ 0 := pow_ne_zero 2 (den 0 zero_mem)
    have c1 : ContinuousAt (fun z => (1 - c * f z / M)^2) 0 :=
      ((cf.const_mul c).div_const _).const_sub 1 |>.pow 2
    have c2 : ContinuousAt (fun z => (1 + z * q z)^2 * (2 * c / M - c^2 * f z / M^2)) 0 :=
      (((continuousAt_id.mul cq).const_add 1).pow 2).mul
        (((cf.const_mul (c^2)).div_const _).const_sub _)
    have key {u v : ℂ → ℂ} (hu : ContinuousAt u 0) (hv : ContinuousAt v 0) (n : v 0 ≠ 0) :
        ContinuousAt (fun z => q z + u z / v z) 0 := cq.add (hu.div hv n)
    exact key c2 c1 ne
  obtain ⟨r0, r1, r2⟩ := coeff_two_of diff cont (by
    filter_upwards [at0] with z hz
    have := den z hz
    have e2 : z^2 * (1 + z * q z)^2 = f z ^ 2 := by rw [eq z]; ring
    have e3 : z^2 * q z = f z - z := by rw [eq z]; ring
    rw [mul_add, e3, ← mul_div_assoc, ← mul_assoc, e2]
    have : f z / (1 - c * f z / M)^2 =
        f z + f z ^ 2 * (2 * c / M - c^2 * f z / M^2) / (1 - c * f z / M)^2 := by
      rw [div_eq_iff (pow_ne_zero 2 this), add_mul, div_mul_cancel₀ _ (pow_ne_zero 2 this)]
      field_simp
      ring
    rw [this]; ring)
  refine ⟨⟨diff, fun x hx y hy e => ?_, r0, r1⟩, ?_⟩
  · simp only [form] at e
    have := rot_inj hc.le (maps hx) (maps hy) (mul_left_cancel₀ M0 e)
    exact h.inj hx hy ((div_left_inj₀ M0).mp this)
  · rw [r2]; simp [q0, h.zero]

/-- x.ana.univalent.bounded.solution. -/
theorem bounded (h : S f) (hM : ∀ z ∈ D, ‖f z‖ < M) : ‖coeff f 2‖ ≤ 2 * (1 - 1/M) := by
  have pos : 0 < M := (norm_nonneg _).trans_lt (hM 0 zero_mem)
  -- the choice of the rotation
  obtain ⟨c, hc, e⟩ : ∃ c : ℂ, ‖c‖ = 1 ∧ coeff f 2 = ‖coeff f 2‖ * c := by
    rcases eq_or_ne (coeff f 2) 0 with z | nz
    · exact ⟨1, norm_one, by simp [z]⟩
    · have : (‖coeff f 2‖:ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr nz
      exact ⟨coeff f 2 / ‖coeff f 2‖, by simp [nz], by field_simp⟩
  obtain ⟨m, k⟩ := compose h hM hc
  have b := (Bieberbach.bieberbachTwo m).1
  rw [k] at b
  have n : ‖coeff f 2 + 2 * c / M‖ = ‖coeff f 2‖ + 2 / M := by
    have : coeff f 2 + 2 * c / M = ((‖coeff f 2‖ + 2 / M : ℝ) : ℂ) * c := by
      push_cast
      linear_combination e
    rw [this, norm_mul, hc, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [n] at b
  have : 2 * (1 - 1/M) = 2 - 2/M := by ring
  linarith

end Arche.Lessons.Univalent.Bounded
