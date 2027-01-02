import Mathlib
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaRatesTravelTimeTheLastFriday1.Tangent
open Real Set

def life (a : ℝ) := Ioo (-π/2 - arctan a) (π/2 - arctan a)
def path (a t : ℝ) := tan (t + arctan a)

theorem maximal (a : ℝ) :
    0 ∈ life a ∧ path a 0 = a ∧
    (∀ t ∈ life a, HasDerivAt (path a) (1 + (path a t)^2) t) ∧
    (π/2 - arctan a) - (-π/2 - arctan a) = π ∧
    ∀ (I : Set ℝ), Convex ℝ I → 0 ∈ I → ∀ x : ℝ → ℝ, x 0 = a →
      (∀ t ∈ I, HasDerivWithinAt x (1+(x t)^2) I t) →
      I ⊆ life a ∧ EqOn x (path a) I := by
  refine ⟨?_,by simp [path],?_,by ring,?_⟩
  · exact ⟨by linarith [neg_pi_div_two_lt_arctan a],by linarith [arctan_lt_pi_div_two a]⟩
  · intro t ht
    obtain ⟨p,q⟩ := ht
    have hc : cos (t + arctan a) ≠ 0 :=
      (cos_pos_of_mem_Ioo (x := t + arctan a) ⟨by linarith, by linarith⟩).ne'
    have h := (hasDerivAt_tan hc).comp t ((hasDerivAt_id' t).add_const (arctan a))
    rw [mul_one,div_eq_iff (pow_ne_zero 2 hc) |>.mpr
      (one_add_tan_sq_mul_cos_sq_eq_one hc).symm] at h
    exact h
  intro I hI hi x hx hd
  let g (t : ℝ) := arctan (x t) - t
  have dg (t) (ht : t ∈ I) : HasDerivWithinAt g 0 I t := by
    have he := ((hd t ht).arctan).sub ((hasDerivAt_id' t).hasDerivWithinAt)
    rw [div_mul_cancel₀ _ (by positivity),sub_self] at he
    exact he
  have cont : ContinuousOn g I := fun t ht => (dg t ht).continuousWithinAt
  have diff : DifferentiableOn ℝ g (interior I) :=
    (show DifferentiableOn ℝ g I from fun t ht =>
      (dg t ht).differentiableWithinAt).mono interior_subset
  have dd (t) (ht : t ∈ interior I) : deriv g t = 0 :=
    ((dg _ (interior_subset ht)).hasDerivAt (mem_interior_iff_mem_nhds.mp ht)).deriv
  have m := monotoneOn_of_deriv_nonneg hI cont diff (fun t ht => (dd t ht).ge)
  have n := antitoneOn_of_deriv_nonpos hI cont diff (fun t ht => (dd t ht).le)
  have e (t) (ht : t ∈ I) : arctan (x t) = t + arctan a := by
    have eq : g t = g 0 := by
      rcases le_total t 0 with p|p
      · exact le_antisymm (m ht hi p) (n ht hi p)
      exact le_antisymm (n hi ht p) (m hi ht p)
    unfold g at eq
    rw [hx] at eq
    linarith
  constructor
  · intro t ht
    exact ⟨by linarith [e t ht,neg_pi_div_two_lt_arctan (x t)],
      by linarith [e t ht,arctan_lt_pi_div_two (x t)]⟩
  · intro t ht
    rw [path,← e t ht,tan_arctan]

end Arche.Lessons.Astra.ClaimsDevAnaRatesTravelTimeTheLastFriday1.Tangent

