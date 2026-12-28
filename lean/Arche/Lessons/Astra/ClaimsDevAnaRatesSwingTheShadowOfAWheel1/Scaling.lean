import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaRatesSwingTheShadowOfAWheel1.Scaling

/-- Position and velocity on a free-flight arc, with height increasing upwards. -/
def Arc (g a b : ℝ) (x v : ℝ → ℝ) : Prop :=
  x 0 = a ∧ v 0 = b ∧ (∀ t, HasDerivAt x (v t) t) ∧ (∀ t, HasDerivAt v (-g) t)

private lemma exists_arc (g a b : ℝ) : ∃ x v, Arc g a b x v := by
  refine ⟨fun t => a + b*t - g/2*t^2, fun t => b - g*t, by simp, by simp, ?_, ?_⟩
  · intro t
    convert (((hasDerivAt_id' t).const_mul b).const_add a).sub
      (((hasDerivAt_id' t).pow 2).const_mul (g/2)) using 1
    ring
  · intro t
    simpa using ((hasDerivAt_id' t).const_mul g).const_sub b

private lemma arc_eq {g a b : ℝ} {x v : ℝ → ℝ} (h : Arc g a b x v) (t : ℝ) :
    x t = a + b*t - g/2*t^2 ∧ v t = b - g*t := by
  have dv (s : ℝ) : HasDerivAt (fun r => v r + g*r) 0 s := by
    simpa using! (h.2.2.2 s).add ((hasDerivAt_id' s).const_mul g)
  have vs (s : ℝ) : v s = b - g*s := by
    have e := is_const_of_deriv_eq_zero (fun r => (dv r).differentiableAt)
      (fun r => (dv r).deriv) s 0
    simp [h.2.1] at e
    linarith
  have dx (s : ℝ) : HasDerivAt (fun r => x r - b*r + g/2*r^2) 0 s := by
    convert ((h.2.2.1 s).sub ((hasDerivAt_id' s).const_mul b)).add
      (((hasDerivAt_id' s).pow 2).const_mul (g/2)) using 1
    rw [vs]
    ring
  have e := is_const_of_deriv_eq_zero (fun r => (dx r).differentiableAt)
    (fun r => (dx r).deriv) t 0
  simp [h.1] at e
  exact ⟨by linarith, vs t⟩

def fall (h g : ℝ) := Real.sqrt (2*h/g)

/-- The return leg begins at the floor with the incoming velocity reversed. -/
theorem scaling :
    (∀ x v : ℝ → ℝ, (∀ t, HasDerivAt x (v t) t) →
      (∀ t, HasDerivAt v (-4 * x t ^ 3) t) → ∀ r : ℝ, 0 < r →
      let y := fun t => r * x (r*t)
      let u := fun t => r^2 * v (r*t)
      (∀ t, HasDerivAt y (u t) t) ∧ (∀ t, HasDerivAt u (-4 * y t ^ 3) t) ∧
      (∀ T, Function.Periodic x T ↔ Function.Periodic y (T/r))) ∧
    (∀ h g : ℝ, 0 < h → 0 < g →
      let τ := fall h g
      0 < τ ∧ (∃ x v, Arc g h 0 x v) ∧
      (∀ x v, Arc g h 0 x v →
        x τ = 0 ∧ v τ = -g*τ ∧ (∀ t, 0 ≤ t → t < τ → 0 < x t) ∧
        (∃ y u, Arc g 0 (-v τ) y u) ∧
        ∀ y u, Arc g 0 (-v τ) y u →
          y τ = h ∧ u τ = 0 ∧ (∀ t, 0 ≤ t → t < τ → y t < h ∧ 0 < u t) ∧
          τ + τ = 2 * Real.sqrt (2*h/g)) ∧
      2 * fall (h/4) g = (2 * τ)/2) := by
  constructor
  · intro x v hx hv r hr y u
    refine ⟨?_, ?_, fun T => ⟨?_, ?_⟩⟩
    · intro t
      unfold y u
      convert! ((hx (r*t)).comp t ((hasDerivAt_id' t).const_mul r)).const_mul r using 1
      ring
    · intro t
      unfold y u
      convert! ((hv (r*t)).comp t ((hasDerivAt_id' t).const_mul r)).const_mul (r^2) using 1
      ring
    · intro hp t
      unfold y
      rw [mul_add, mul_div_cancel₀ _ hr.ne', hp (r*t)]
    · intro hp t
      have e := hp (t/r)
      unfold y at e
      rw [mul_add, mul_div_cancel₀ _ hr.ne', mul_div_cancel₀ _ hr.ne'] at e
      exact mul_left_cancel₀ hr.ne' e
  · intro h g hh hg τ
    have ht : 0 < τ := Real.sqrt_pos.2 (by positivity)
    have he : g*τ^2 = 2*h := by
      unfold τ fall
      rw [Real.sq_sqrt (by positivity), mul_div_cancel₀ _ hg.ne']
    refine ⟨ht, exists_arc _ _ _, ?_, ?_⟩
    · intro x v hc
      have hfall := arc_eq hc τ
      have vel : v τ = -g*τ := by rw [hfall.2]; ring
      refine ⟨by rw [hfall.1]; linarith, vel, ?_, exists_arc _ _ _, ?_⟩
      · intro t h0 hlt
        rw [(arc_eq hc t).1]
        have hsq : t^2 < τ^2 := by nlinarith
        linarith [mul_lt_mul_of_pos_left hsq hg]
      · intro y u hd
        have hret := arc_eq hd τ
        rw [vel] at hret
        refine ⟨by rw [hret.1]; linarith, by rw [hret.2]; ring, ?_, by exact (two_mul τ).symm⟩
        intro t _ hlt
        rw [(arc_eq hd t).1, (arc_eq hd t).2, vel]
        constructor
        · linarith [mul_pos hg (sq_pos_of_pos (sub_pos.mpr hlt))]
        · linarith [mul_lt_mul_of_pos_left hlt hg]
    · have hq : fall (h/4) g = τ/2 := by
        unfold fall
        rw [show 2*(h/4)/g = (2*h/g)/4 by ring, Real.sqrt_div (by positivity)]
        norm_num [τ, fall]
      rw [hq]
      ring

end Arche.Lessons.Astra.ClaimsDevAnaRatesSwingTheShadowOfAWheel1.Scaling
