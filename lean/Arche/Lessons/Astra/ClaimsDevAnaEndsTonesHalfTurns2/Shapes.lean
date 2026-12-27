import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaEndsTonesHalfTurns2.Shapes
open Real Set
noncomputable section
abbrev C := ℝ → ℂ
variable {a b : ℝ} {A B u v r s : C}

/-- First order form with v the flux p u'. -/
def Shot (a b : ℝ) (A B u v : C) := ∀ x ∈ Icc a b,
    HasDerivWithinAt u (A x * v x) (Icc a b) x ∧
    HasDerivWithinAt v (B x * u x) (Icc a b) x

lemma zero (ha : ContinuousOn A (Icc a b)) (hb : ContinuousOn B (Icc a b))
    (hu : Shot a b A B u v) (h0 : u a = 0) (h1 : v a = 0) :
    ∀ x ∈ Icc a b, u x = 0 := by
  let f := fun x => (u x,v x)
  let d := fun x => (A x*v x,B x*u x)
  have df (x) (hx : x ∈ Icc a b) : HasDerivWithinAt f (d x) (Icc a b) x :=
    (hu x hx).1.prodMk (hu x hx).2
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (ha.prodMk hb)
  have bound (x) (hx : x ∈ Ico a b) : ‖d x‖ ≤ M * ‖f x‖ := by
    have h := hM x (Ico_subset_Icc_self hx)
    rw [Prod.norm_def] at h
    simp only [d,f,Prod.norm_def,norm_mul]
    have hm := (norm_nonneg (A x)).trans (le_trans (le_max_left _ _) h)
    exact max_le
      (mul_le_mul ((le_max_left _ _).trans h) (le_max_right _ _) (norm_nonneg _) hm)
      (mul_le_mul ((le_max_right _ _).trans h) (le_max_left _ _) (norm_nonneg _) hm)
  have h := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (show ContinuousOn f (Icc a b) from fun x hx => (df x hx).continuousWithinAt)
    (fun x hx => (df x (Ico_subset_Icc_self hx)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hx)) (show f a = 0 from Prod.ext h0 h1) bound
  exact fun x hx => congrArg Prod.fst (h x hx)

lemma shot_sub (hu : Shot a b A B u v) (hr : Shot a b A B r s) (c : ℂ) :
    Shot a b A B (fun x => r x - c * u x) (fun x => s x - c * v x) := by
  intro x hx
  constructor
  · convert! (hr x hx).1.sub ((hu x hx).1.const_mul c) using 1
    ring
  · convert! (hr x hx).2.sub ((hu x hx).2.const_mul c) using 1
    ring

def Simple : Prop := ∀ (a b : ℝ) (p q w : ℝ → ℝ) (l : ℂ),
    ContinuousOn p (Icc a b) → (∀ x ∈ Icc a b, 0 < p x) →
    ContinuousOn q (Icc a b) → ContinuousOn w (Icc a b) →
    ∀ (u v r s : C), Shot a b (fun x => (p x : ℂ)⁻¹) (fun x => q x - l*w x) u v →
      Shot a b (fun x => (p x : ℂ)⁻¹) (fun x => q x - l*w x) r s →
      u a = 0 → r a = 0 → (∃ x ∈ Icc a b, u x ≠ 0) →
      ∃ c : ℂ, ∀ x ∈ Icc a b, r x = c * u x

lemma simple : Simple := by
  intro a b p q w l cp hp cq cw u v r s hu hr u0 r0 ne
  have ca : ContinuousOn (fun x => (p x : ℂ)⁻¹) (Icc a b) :=
    (Complex.continuous_ofReal.comp_continuousOn cp).inv₀
      (fun x hx => Complex.ofReal_ne_zero.mpr (hp x hx).ne')
  have cb : ContinuousOn (fun x => (q x : ℂ) - l*w x) (Icc a b) := by fun_prop
  obtain ⟨x,hx,hn⟩ := ne
  have vn : v a ≠ 0 := fun h => hn (zero ca cb hu u0 h x hx)
  refine ⟨s a / v a, fun y hy => sub_eq_zero.mp ?_⟩
  exact zero ca cb (shot_sub hu hr (s a/v a)) (by simp [u0,r0]) (by simp [vn]) y hy

