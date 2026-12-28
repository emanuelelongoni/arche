import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaOdeStabilityWorseBeforeBetter4.Euler

open Filter Topology Real

abbrev V := ℝ × ℝ × ℝ

noncomputable def field (I₁ I₂ I₃ : ℝ) (v : V) : V :=
  ((I₂-I₃)/I₁ * (v.2.1*v.2.2), (I₃-I₁)/I₂ * (v.2.2*v.1), (I₁-I₂)/I₃ * (v.1*v.2.1))

/-- At an equilibrium p, L is the derivative of the field and S gives
the acceleration of every local solution of the linearised system. -/
def AtAxis (F : V → V) (p : V) (L S : V → V) : Prop :=
  F p = 0 ∧ DifferentiableAt ℝ F p ∧ (∀ v, fderiv ℝ F p v = L v) ∧
    ∀ (x : ℝ → V) (t : ℝ), (∀ᶠ s in 𝓝 t, HasDerivAt x (L (x s)) s) →
      HasDerivAt (deriv x) (S (x t)) t

private lemma axis {F : V → V} {p : V} {L S : V → V}
    (hp : F p = 0) (hd : DifferentiableAt ℝ F p) (hl : ∀ v, fderiv ℝ F p v = L v)
    (hs : ∀ v, L (L v) = S v) : AtAxis F p L S := by
  refine ⟨hp, hd, hl, ?_⟩
  intro x t hx
  have ht := (fderiv ℝ F p).hasFDerivAt.comp_hasDerivAt t hx.self_of_nhds
  rw [hl, hs] at ht
  apply ht.congr_of_eventuallyEq
  filter_upwards [hx] with s h
  rw [h.deriv, Function.comp_apply, hl]

private lemma differential (I₁ I₂ I₃ : ℝ) (p : V) (v : V) :
    fderiv ℝ (field I₁ I₂ I₃) p v =
      ((I₂-I₃)/I₁ * (p.2.1*v.2.2 + p.2.2*v.2.1),
       (I₃-I₁)/I₂ * (p.2.2*v.1 + p.1*v.2.2),
       (I₁-I₂)/I₃ * (p.1*v.2.1 + p.2.1*v.1)) := by
  have h := hasFDerivAt_id (𝕜 := ℝ) p
  have a := h.fst
  have b := h.snd.fst
  have c := h.snd.snd
  have d := ((b.mul c).const_mul ((I₂-I₃)/I₁)).prodMk
    (((c.mul a).const_mul ((I₃-I₁)/I₂)).prodMk ((a.mul b).const_mul ((I₁-I₂)/I₃)))
  exact DFunLike.congr_fun d.fderiv v

theorem certificate {I₁ I₂ I₃ w : ℝ} (hi : 0 < I₁) (h₁ : I₁ < I₂)
    (h₂ : I₂ < I₃) (hw : w ≠ 0) :
    ∃ l m n : ℝ, 0 < l ∧ 0 < m ∧ 0 < n ∧
      l^2 = w^2*(I₂-I₁)*(I₃-I₂)/(I₁*I₃) ∧
      m^2 = w^2*(I₃-I₁)*(I₂-I₁)/(I₂*I₃) ∧
      n^2 = w^2*(I₃-I₂)*(I₃-I₁)/(I₁*I₂) ∧
      AtAxis (field I₁ I₂ I₃) (0,w,0)
        (fun v => ((I₂-I₃)*w*v.2.2/I₁, 0, (I₁-I₂)*w*v.1/I₃))
        (fun v => (l^2*v.1, 0, l^2*v.2.2)) ∧
      AtAxis (field I₁ I₂ I₃) (w,0,0)
        (fun v => (0, (I₃-I₁)*w*v.2.2/I₂, (I₁-I₂)*w*v.2.1/I₃))
        (fun v => (0, -(m^2)*v.2.1, -(m^2)*v.2.2)) ∧
      AtAxis (field I₁ I₂ I₃) (0,0,w)
        (fun v => ((I₂-I₃)*w*v.2.1/I₁, (I₃-I₁)*w*v.1/I₂, 0))
        (fun v => (-(n^2)*v.1, -(n^2)*v.2.1, 0)) := by
  have hj := hi.trans h₁
  have hk := hj.trans h₂
  have h₃ := h₁.trans h₂
  have hl : 0 < w^2*(I₂-I₁)*(I₃-I₂)/(I₁*I₃) := by positivity
  have hm : 0 < w^2*(I₃-I₁)*(I₂-I₁)/(I₂*I₃) := by positivity
  have hn : 0 < w^2*(I₃-I₂)*(I₃-I₁)/(I₁*I₂) := by positivity
  have hd (p : V) : DifferentiableAt ℝ (field I₁ I₂ I₃) p := by unfold field; fun_prop
  refine ⟨_, _, _, sqrt_pos.mpr hl, sqrt_pos.mpr hm, sqrt_pos.mpr hn, sq_sqrt hl.le,
    sq_sqrt hm.le, sq_sqrt hn.le, ?_, ?_, ?_⟩
  all_goals
    apply axis (by simp [field]) (hd _)
    · intro v; rw [differential]; simp; constructor <;> ring
    · intro v
      simp [sq_sqrt, hl.le, hm.le, hn.le]
      constructor <;> ring

end Arche.Lessons.Astra.ClaimsDevAnaOdeStabilityWorseBeforeBetter4.Euler
