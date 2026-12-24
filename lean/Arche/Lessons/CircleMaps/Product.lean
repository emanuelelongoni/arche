import Arche.Lessons.CircleMaps.Continuity

/-! Two lifts with rotation number zero whose composition has a positive rotation number. -/

namespace Arche.Lessons.CircleMaps.Product
open Real Shared
noncomputable section

lemma sin_shift (x : ℝ) : sin (π * (x+1)) ^ 2 = sin (π * x) ^ 2 := by
  rw [mul_add, mul_one, sin_add_pi, neg_sq]

lemma cos_shift (x : ℝ) : cos (π * (x+1)) ^ 2 = cos (π * x) ^ 2 := by
  rw [mul_add, mul_one, cos_add_pi, neg_sq]

lemma small (x : ℝ) : |π / 4 * sin (2 * (π * x))| < 1 := by
  rw [abs_mul, abs_of_pos (by positivity)]
  have := abs_sin_le_one (2 * (π * x))
  nlinarith [pi_lt_four, pi_pos]

/-- The derivative of `x + sin²(πx)/4` is `1 + (π/4) sin 2πx`. -/
lemma sin_deriv (x : ℝ) :
    HasDerivAt (fun x => x + 1/4 * sin (π * x) ^ 2) (1 + π / 4 * sin (2 * (π * x))) x := by
  have h := (hasDerivAt_id x).add
    ((((hasDerivAt_id x).const_mul π).sin.pow 2).const_mul (1/4 : ℝ))
  exact h.congr_deriv (by rw [sin_two_mul]; simp; ring)

lemma cos_deriv (x : ℝ) :
    HasDerivAt (fun x => x + 1/4 * cos (π * x) ^ 2) (1 - π / 4 * sin (2 * (π * x))) x := by
  have h := (hasDerivAt_id x).add
    ((((hasDerivAt_id x).const_mul π).cos.pow 2).const_mul (1/4 : ℝ))
  exact h.congr_deriv (by rw [sin_two_mul]; simp; ring)

/-- The first lift, `x + sin²(πx)/4`. -/
def F : Lift := Lift.of (fun x => x + 1/4 * sin (π * x) ^ 2) (by fun_prop)
  (strictMono_of_hasDerivAt_pos sin_deriv fun x => by linarith [(abs_lt.mp (small x)).1])
  (fun x => by rw [sin_shift]; ring)

/-- The second lift, `x + cos²(πx)/4`. -/
def G : Lift := Lift.of (fun x => x + 1/4 * cos (π * x) ^ 2) (by fun_prop)
  (strictMono_of_hasDerivAt_pos cos_deriv fun x => by linarith [(abs_lt.mp (small x)).2])
  (fun x => by rw [cos_shift]; ring)

/-- x.top.circle-maps.product.solution -/
theorem product : ∃ F G : Lift,
    (∀ x, F x = x + 1/4 * sin (π * x) ^ 2) ∧ (∀ x, G x = x + 1/4 * cos (π * x) ^ 2) ∧
    F.rho = 0 ∧ G.rho = 0 ∧ 0 < (F * G).rho := by
  have fF (x : ℝ) : F x = x + 1/4 * sin (π * x) ^ 2 := rfl
  have fG (x : ℝ) : G x = x + 1/4 * cos (π * x) ^ 2 := rfl
  refine ⟨F, G, fF, fG, F.rho_of_fixed (x := 0) (by simp [fF]),
    G.rho_of_fixed (x := 1/2) (by rw [fG, mul_one_div, cos_pi_div_two]; norm_num), ?_⟩
  -- Step 2
  have move (x : ℝ) : x < F (G x) := by
    have hF (y : ℝ) : y ≤ F y := by rw [fF]; nlinarith [sq_nonneg (sin (π * y))]
    by_cases h : cos (π * x) = 0
    · have e : G x = x := by rw [fG, h]; ring
      have s : sin (π * x) ^ 2 = 1 := by
        have := sin_sq_add_cos_sq (π * x)
        rw [h] at this
        linarith
      rw [e, fF, s]
      linarith
    · have : x < G x := by rw [fG]; have := sq_pos_of_ne_zero h; linarith
      exact this.trans_le (hF _)
  have := ((Continuity.continuity (F * G) G).1 1 0 le_rfl).1.mpr (fun x => by simpa using move x)
  simpa using this

end
end Arche.Lessons.CircleMaps.Product
