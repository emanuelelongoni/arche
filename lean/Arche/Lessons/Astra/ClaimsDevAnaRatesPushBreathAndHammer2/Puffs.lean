import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevAnaRatesPushBreathAndHammer2.Puffs
open Complex Real
noncomputable section

/-- The phase arrow with velocity as the real axis and position as the
imaginary axis. Between puffs it rotates by θ, then the puff adds a. -/
def arrow (θ : ℝ) (a : ℂ) : ℕ → ℂ
  | 0 => 0
  | k+1 => Complex.exp (θ * I) * arrow θ a k + a

theorem chains (a : ℂ) (ha : ‖a‖ = 1) :
    ‖arrow (2*π) a 8‖ = 8 ∧ arrow (π/2) a 4 = 0 ∧
    ‖arrow (π/2) a 8‖ = 0 ∧ ‖arrow π a 7‖ = 1 := by
  have full : Complex.exp (((2*π : ℝ) : ℂ) * I) = 1 := by
    push_cast
    exact Complex.exp_two_pi_mul_I
  have quarter : Complex.exp (((π/2 : ℝ) : ℂ) * I) = I := by
    push_cast
    exact Complex.exp_pi_div_two_mul_I
  have eight : arrow (2*π) a 8 = 8*a := by
    simp only [arrow, full]
    ring
  have four : arrow (π/2) a 4 = 0 := by
    simp only [arrow, quarter]
    linear_combination (I*a+a) * Complex.I_sq
  have twice : arrow (π/2) a 8 = 0 := by
    rw [arrow, arrow, arrow, arrow, four, quarter]
    linear_combination (I*a+a) * Complex.I_sq
  have seven : arrow π a 7 = a := by
    simp only [arrow, Complex.exp_pi_mul_I]
    ring
  rw [eight, twice, seven, norm_mul, ha, norm_zero]
  norm_num [four]

theorem three_in_a_turn (a : ℂ) (k : ℕ) : arrow (2*π/3) a (3*k) = 0 := by
  let r := Complex.exp (((2*π/3 : ℝ) : ℂ) * I)
  have cube : r^3 = 1 := by
    unfold r
    rw [← Complex.exp_natCast_mul]
    convert Complex.exp_two_pi_mul_I using 2
    push_cast
    ring
  have ne : r ≠ 1 := by
    have h := Real.sin_pos_of_pos_of_lt_pi (show 0 < 2*π/3 by positivity)
      (by linarith [Real.pi_pos])
    intro eq
    have him := congrArg Complex.im eq
    simp only [r, Complex.exp_ofReal_mul_I_im, Complex.one_im] at him
    exact h.ne' him
  have triangle : r^2+r+1=0 := by
    apply (mul_eq_zero.mp (show (r-1)*(r^2+r+1)=0 by linear_combination cube)).resolve_left
    exact sub_ne_zero.mpr ne
  induction k with
  | zero => simp [arrow]
  | succ k ih =>
    rw [Nat.mul_succ, arrow, arrow, arrow, ih]
    change r * (r * (r * 0 + a) + a) + a = 0
    linear_combination a*triangle

/-- Use squared phase radius so that comparison needs no choice of phase. -/
def radiusSq (w x v : ℝ) := x^2 + (v/w)^2

theorem where_to_push {w R u : ℝ} (hw : 0 < w) (hR : 0 < R) (hu : 0 < u) :
    (∀ v : ℝ, (v+u)^2-v^2 = 2*u*v+u^2) ∧
    radiusSq w 0 (w*R) = R^2 ∧
    (∀ x v, radiusSq w x v = R^2 →
      radiusSq w x (v+u) ≤ radiusSq w 0 (w*R+u) ∧
      (radiusSq w x (v+u) = radiusSq w 0 (w*R+u) ↔ x = 0 ∧ v = w*R)) ∧
    radiusSq w (-R) u = R^2 + (u/w)^2 ∧ radiusSq w R u = R^2 + (u/w)^2 ∧
    (u < 2*w*R → radiusSq w 0 (-w*R+u) < R^2) := by
  have start : radiusSq w 0 (w*R) = R^2 := by simp [radiusSq, hw.ne']
  refine ⟨fun v => by ring, start, ?_, by simp [radiusSq], rfl, ?_⟩
  · intro x v h
    have bound : v/w ≤ R := by
      unfold radiusSq at h
      nlinarith [sq_nonneg x]
    have ub : v ≤ w*R := by rw [mul_comm]; exact (div_le_iff₀ hw).mp bound
    have diff : radiusSq w 0 (w*R+u) - radiusSq w x (v+u) =
        (2*u/w^2) * (w*R-v) := by
      unfold radiusSq at h ⊢
      field_simp at h ⊢
      nlinarith
    have pos : 0 < 2*u/w^2 := by positivity
    refine ⟨sub_nonneg.mp (diff.symm ▸ mul_nonneg pos.le (sub_nonneg.mpr ub)), ?_⟩
    constructor
    · intro eq
      rw [eq, sub_self] at diff
      have ev := (sub_eq_zero.mp ((mul_eq_zero.mp diff.symm).resolve_left pos.ne')).symm
      refine ⟨?_, ev⟩
      rw [ev] at h
      simp [radiusSq, hw.ne'] at h
      exact h
    · rintro ⟨rfl,rfl⟩
      rfl
  · intro small
    unfold radiusSq
    field_simp
    nlinarith [mul_pos hu (sub_pos.mpr small)]

end
end Arche.Lessons.Astra.ClaimsDevAnaRatesPushBreathAndHammer2.Puffs
