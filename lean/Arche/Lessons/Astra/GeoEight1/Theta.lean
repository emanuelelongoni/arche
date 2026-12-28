import Arche.Lessons.Astra.GeoEight1.Identities

open Complex
open scoped Real
open Arche.Lessons.ModularForms.FourSquaresTheta

noncomputable section
namespace Arche.Lessons.Astra.GeoEight1.Theta
open Level
open Paths (ray)

lemma real_gt {t : ℝ} (ht : 0 < t) : ∃ a : ℝ, θ (ray t) = ↑a ∧ 1 < a := by
  let p := Real.exp (-(π * t))
  have hp : 0 < p := Real.exp_pos _
  have ep : cexp (π * I * ray t) = ↑p := by
    rw [ray, ← mul_assoc, mul_assoc (π : ℂ), I_mul_I]
    simp [p]
  have h := square_summable _ (Complex.exp_ne_zero _) (pnorm (z := ray t) (by simpa [ray]))
  rw [ep, norm_real, Real.norm_of_nonneg hp.le] at h
  refine ⟨∑' n : ℤ, p ^ (n ^ 2).toNat, ?_, ?_⟩
  · simp [θ, ep, ofReal_tsum]
  · have he := h.sum_le_tsum ({0, 1} : Finset ℤ) (fun n _ => pow_nonneg hp.le _)
    norm_num at he
    linarith

/-- Pair the two theta series before taking fourth powers.
Their sum picks out twice the even part of the series. -/
lemma vw {t : ℝ} (ht : 0 < t) : ∃ v w : ℝ, V (ray t) = ↑v ∧ W (ray t) = ↑w ∧
    0 < v ∧ 0 < w ∧ 2 < v + w := by
  obtain ⟨a,ha,ha'⟩ := real_gt ht
  obtain ⟨c,hc,hc'⟩ := real_gt (show 0 < 4 * t by positivity)
  have he : θ (ray t + 1) = ↑(2*c-a) := by
    rw [θ_one (by simpa [ray]), show 4 * ray t = ray (4 * t) by
      unfold ray; push_cast; ring, hc, ha]
    push_cast; rfl
  have hn : 2*c - a ≠ 0 := by
    intro e
    apply θ_ne (z := ray t + 1) (by simpa [ray])
    rw [he, e, ofReal_zero]
  refine ⟨a^4, (2*c-a)^4, by simp [V, ha], by simp [W, V, he], ?_, ?_, ?_⟩
  · exact pow_pos (by linarith) _
  · positivity
  · have e : a^4 + (2*c-a)^4 = 2*c^4 + 12 * (c*(a-c))^2 + 2 * ((a-c)^2)^2 := by ring
    rw [e]
    nlinarith [one_lt_pow₀ hc' (by decide : (4 : ℕ) ≠ 0),
      sq_nonneg (c*(a-c)), sq_nonneg ((a-c)^2)]

theorem positive {t : ℝ} (ht : 0 < t) :
    ∃ u v w : ℝ, U (ray t) = ↑u ∧ V (ray t) = ↑v ∧ W (ray t) = ↑w ∧
      0 < u ∧ 0 < v ∧ 0 < w ∧ 2 < v + w := by
  obtain ⟨v,w,hv,hw,hv',hw',hvw⟩ := vw ht
  obtain ⟨_,u,_,hu,_,hu',_⟩ := vw (inv_pos.mpr ht)
  have ei : Paths.invS (ray t) = ray t⁻¹ := by
    unfold ray Paths.invS
    rw [ofReal_inv, div_eq_mul_inv, mul_inv, inv_I]
    ring
  have he := Identities.invW (ray t) (by simpa [Paths.H,ray])
  rw [ei,hu,show -(ray t)^2 = (t:ℂ)^2 by simp [ray,mul_pow]] at he
  refine ⟨u / t^2, v, w, ?_, hv, hw, by positivity, hv', hw', hvw⟩
  rw [ofReal_div, ofReal_pow, eq_div_iff (by positivity), mul_comm, ← he]

end Arche.Lessons.Astra.GeoEight1.Theta
