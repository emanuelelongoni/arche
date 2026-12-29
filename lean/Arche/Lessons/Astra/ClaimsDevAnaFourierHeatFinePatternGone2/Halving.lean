import Arche.Lessons.FourierSeries.Heat

namespace Arche.Lessons.Astra.ClaimsDevAnaFourierHeatFinePatternGone2.Halving

open Real Arche.Lessons.FourierSeries.Heat
noncomputable section

def profile (a b c x : ℝ) := a + b * cos (2 * π * x) + c * cos (4 * π * x)

def temp (x t : ℝ) :=
  profile 5 (8 * exp (-4 * π^2 * t)) (64 * exp (-16 * π^2 * t)) x

lemma solves : Sol temp := by
  refine ⟨by unfold temp profile; fun_prop, ?_, ?_⟩
  · intro t _ x
    simp only [temp, profile]
    rw [show 2 * π * (x + 1) = 2 * π * x + 2 * π by ring,
      show 4 * π * (x + 1) = 4 * π * x + 2 * π + 2 * π by ring]
    simp only [cos_add_two_pi]
  intro t _
  let b := 8 * exp (-4 * π^2 * t)
  let c := 64 * exp (-16 * π^2 * t)
  refine ⟨fun x => -b * (2 * π) * sin (2 * π * x) + -c * (4 * π) * sin (4 * π * x),
    fun x => ?_⟩
  have d₂ := (hasDerivAt_id' x).const_mul (2 * π)
  have d₄ := (hasDerivAt_id' x).const_mul (4 * π)
  constructor
  · refine (((d₂.cos.const_mul b).const_add 5).add (d₄.cos.const_mul c)).congr_deriv ?_
    ring
  · have dx := (d₂.sin.const_mul (-b * (2 * π))).add (d₄.sin.const_mul (-c * (4 * π)))
    refine ⟨_, dx, ?_⟩
    have dt₂ := (((hasDerivAt_id' t).const_mul (-4 * π^2)).exp.const_mul 8).mul_const
      (cos (2 * π * x))
    have dt₄ := (((hasDerivAt_id' t).const_mul (-16 * π^2)).exp.const_mul 64).mul_const
      (cos (4 * π * x))
    refine ((dt₂.const_add 5).add dt₄).congr_deriv ?_
    unfold b c
    ring

lemma unique {a b c A B C : ℝ} (h : ∀ x, profile a b c x = profile A B C x) :
    a = A ∧ b = B ∧ c = C := by
  have e := h 0
  have f := h (1/2)
  have g := h (1/4)
  simp [profile] at e
  simp only [profile, show 2 * π * (1/2) = π by ring,
    show 4 * π * (1/2) = 2 * π by ring, cos_pi, cos_two_pi] at f
  simp only [profile, show 2 * π * (1/4) = π/2 by ring,
    show 4 * π * (1/4) = π by ring, cos_pi_div_two, cos_pi] at g
  exact ⟨by linarith, by linarith, by linarith⟩

theorem certificate :
    Sol temp ∧ (∀ x, temp x 0 = profile 5 8 64 x) ∧
    (∀ u, Sol u → (∀ x, u x 0 = profile 5 8 64 x) →
      (∃ T > 0, ∀ x, u x T = profile 5 4 4 x) ∧
      ∀ T ≥ 0, ∀ a b c, (∀ x, u x T = profile a b c x) → b = 4 →
        exp (-4 * π^2 * T) = 1/2 ∧ exp (-16 * π^2 * T) = 1/16 ∧
        a = 5 ∧ b = 4 ∧ c = 4) := by
  have start (x : ℝ) : temp x 0 = profile 5 8 64 x := by simp [temp]
  refine ⟨solves, start, fun u hu hi => ?_⟩
  have eq (t : ℝ) (ht : 0 ≤ t) (x : ℝ) : u x t = temp x t := by
    have b := contract (minus hu solves) (M := 0) (fun y => by simp [hi, start]) x t ht
    exact sub_eq_zero.mp (abs_nonpos_iff.mp b)
  have fourth (t : ℝ) : exp (-16 * π^2 * t) = exp (-4 * π^2 * t)^4 := by
    rw [← exp_natCast_mul]
    norm_num
    ring_nf
  constructor
  · let T := log 2 / (4 * π^2)
    have ht : 0 < T := by unfold T; positivity
    have half : exp (-4 * π^2 * T) = 1/2 := by
      rw [show -4 * π^2 * T = -log 2 by unfold T; field_simp, exp_neg, exp_log (by norm_num)]
      norm_num
    refine ⟨T, ht, fun x => ?_⟩
    rw [eq T ht.le, temp, fourth, half]
    norm_num
  · intro T ht a b c h hb
    obtain ⟨ha, hb', hc⟩ := unique (A := 5) (B := 8 * exp (-4 * π^2 * T))
      (C := 64 * exp (-16 * π^2 * T)) (fun x => (h x).symm.trans (eq T ht x))
    have half : exp (-4 * π^2 * T) = 1/2 := by linarith
    have sixteenth : exp (-16 * π^2 * T) = 1/16 := by rw [fourth, half]; norm_num
    exact ⟨half, sixteenth, ha, hb, by linarith⟩

end
end Arche.Lessons.Astra.ClaimsDevAnaFourierHeatFinePatternGone2.Halving
