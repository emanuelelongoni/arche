import Arche.Lessons.Astra.ClaimsIrrational1.Angles

namespace Arche.Lessons.Astra.ClaimsIrrational1.Tetra

open Real InnerProductGeometry
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma height {a b x : E} {s : ℝ} (hab : dist a b = s) (hax : dist x a = s)
    (hbx : dist x b = s) :
    ⟪x - midpoint ℝ a b, b - a⟫ = 0 ∧ ‖x - midpoint ℝ a b‖^2 = 3*s^2/4 := by
  let u := x - midpoint ℝ a b
  let v := (1/2:ℝ) • (b - a)
  have h₁ := norm_add_sq_real u v
  have h₂ := norm_sub_sq_real u v
  have e₁ : u + v = x - a := by
    unfold u v
    rw [midpoint_eq_smul_add, invOf_eq_inv]
    module
  have e₂ : u - v = x - b := by
    unfold u v
    rw [midpoint_eq_smul_add, invOf_eq_inv]
    module
  have ev : ‖v‖ = 1/2*s := by
    unfold v
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), ← dist_eq_norm, dist_comm, hab]
  rw [e₁, ← dist_eq_norm, hax, ev] at h₁
  rw [e₂, ← dist_eq_norm, hbx, ev] at h₂
  have hz : ⟪u,v⟫ = 0 := by linarith
  unfold v at hz
  rw [inner_smul_right] at hz
  change ⟪u, b - a⟫ = 0 ∧ ‖u‖^2 = 3*s^2/4
  constructor <;> linarith

/-- Cut the two triangular faces perpendicular to their common edge ab at its
    midpoint. The rays to c and d measure the interior dihedral angle. -/
theorem certificate (a b c d : E) {s : ℝ} (hs : 0 < s)
    (hab : dist a b = s) (hca : dist c a = s) (hcb : dist c b = s)
    (hda : dist d a = s) (hdb : dist d b = s) (hcd : dist c d = s) :
    let m := midpoint ℝ a b
    let θ := angle (c - m) (d - m)
    ⟪c - m, b - a⟫ = 0 ∧ ⟪d - m, b - a⟫ = 0 ∧ cos θ = 1/3 ∧
      (¬ ∃ q : ℚ, θ = q * (2*π)) ∧
      ∀ (k : ℕ) (l : ℤ), 0 < k → k * θ ≠ l * (2*π) := by
  intro m θ
  obtain ⟨oc,hc⟩ := height hab hca hcb
  obtain ⟨od,hd⟩ := height hab hda hdb
  have same : ‖d-m‖ = ‖c-m‖ :=
    (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp (hd.trans hc.symm)
  have eq := norm_sub_sq_real (c-m) (d-m)
  rw [sub_sub_sub_cancel_right, ← dist_eq_norm, hcd,
    ← cos_angle_mul_norm_mul_norm, same, ← sq] at eq
  have hcos : cos θ = 1/3 := by
    refine mul_right_cancel₀ (show (3:ℝ)*s^2/4 ≠ 0 by positivity) ?_
    change s^2 = ‖c-m‖^2 - 2 * (cos θ * ‖c-m‖^2) + ‖c-m‖^2 at eq
    rw [hc] at eq
    linarith
  have irr : ¬ ∃ q : ℚ, θ = q * (2*π) := by
    intro rat
    have h := Angles.certificate θ rat ⟨1/3, by rw [hcos]; norm_num⟩
    norm_num [hcos] at h
  refine ⟨oc, od, hcos, irr, ?_⟩
  intro k l hk h
  apply irr
  refine ⟨l / k, ?_⟩
  have kn : (k:ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
  linarith

end Arche.Lessons.Astra.ClaimsIrrational1.Tetra
