import Mathlib

set_option autoImplicit false
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevPhysForceTwoPicturesBallInTheAir2.Hill

open Real

def Motion (x : ℝ → ℝ) : Prop :=
  ∃ v : ℝ → ℝ, ∀ t, HasDerivAt x (v t) t ∧ HasDerivAt v (x t) t

def path (a b t : ℝ) := a * exp t + b * exp (-t)

lemma modes (x : ℝ → ℝ) : Motion x ↔ ∃ a b, x = path a b := by
  constructor
  · rintro ⟨v,h⟩
    have fixed (f : ℝ → ℝ) (d : ∀ t, HasDerivAt f 0 t) (t : ℝ) : f t = f 0 :=
      is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt) (fun s => (d s).deriv) t 0
    refine ⟨(x 0 + v 0)/2, (x 0 - v 0)/2, ?_⟩
    funext t
    have plus := fixed (fun s => (x s + v s) * exp (-s)) (fun s => by
      convert ((h s).1.add (h s).2).mul (hasDerivAt_id' s).neg.exp using 1
      simp only [Pi.add_apply]
      ring) t
    have minus := fixed (fun s => (x s - v s) * exp s) (fun s => by
      convert ((h s).1.sub (h s).2).mul (hasDerivAt_exp s) using 1
      simp only [Pi.sub_apply]
      ring) t
    simp only [neg_zero, exp_zero, mul_one] at plus minus
    unfold path
    rw [← plus, ← minus, exp_neg]
    field_simp
    ring
  · rintro ⟨a,b,rfl⟩
    refine ⟨fun t => a * exp t - b * exp (-t), fun t => ?_⟩
    have da := (hasDerivAt_exp t).const_mul a
    have db := (hasDerivAt_id' t).neg.exp.const_mul b
    unfold path
    constructor
    · convert da.add db using 1
      simp only [Pi.neg_apply]
      ring
    · convert da.sub db using 1
      simp only [Pi.neg_apply]
      ring

lemma coefficients (x₁ x₂ T : ℝ) (hT : 0 < T) :
    exp T ≠ exp (-T) ∧ ∃! p : ℝ × ℝ,
      p.1 + p.2 = x₁ ∧ p.1 * exp T + p.2 * exp (-T) = x₂ := by
  have ne : exp T ≠ exp (-T) := (exp_lt_exp.mpr (show -T < T by linarith)).ne'
  let a := (x₂ - x₁ * exp (-T)) / (exp T - exp (-T))
  have ea : a * (exp T - exp (-T)) = x₂ - x₁ * exp (-T) :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr ne)
  refine ⟨ne, (a,x₁-a), ⟨by dsimp; ring, by dsimp only; linarith⟩, ?_⟩
  rintro ⟨u,v⟩ ⟨hs,he⟩
  dsimp only at hs he
  have hu : u = a := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr ne)
    rw [ea]
    linear_combination he - exp (-T) * hs
  exact Prod.ext hu (show v = x₁-a by linarith)

theorem one_motion (x₁ x₂ T : ℝ) (hT : 0 < T) :
    ∃! x : ℝ → ℝ, Motion x ∧ x 0 = x₁ ∧ x T = x₂ := by
  obtain ⟨⟨a,b⟩,⟨hs,he⟩,unique⟩ := (coefficients x₁ x₂ T hT).2
  refine ⟨path a b, ⟨(modes _).mpr ⟨a,b,rfl⟩, by simpa [path] using hs,he⟩, ?_⟩
  rintro x ⟨hx,h0,hend⟩
  obtain ⟨u,v,rfl⟩ := (modes _).mp hx
  have e := unique (u,v) ⟨by simpa [path] using h0,hend⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  rfl

end Arche.Lessons.Astra.ClaimsDevPhysForceTwoPicturesBallInTheAir2.Hill
