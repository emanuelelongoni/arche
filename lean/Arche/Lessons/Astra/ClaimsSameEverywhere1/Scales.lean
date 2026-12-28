import Mathlib

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsSameEverywhere1.Scales
noncomputable section

theorem pendulum (F : ℝ → ℝ → ℝ → ℝ)
    (h : ∀ a b c l m g : ℝ, 0 < a → 0 < b → 0 < c → 0 < l → 0 < m → 0 < g →
      c * F l m g = F (a*l) (b*m) (a/c^2*g))
    (l m g : ℝ) (hl : 0 < l) (hm : 0 < m) (hg : 0 < g) :
    F l m g = F 1 1 1 * Real.sqrt (l/g) := by
  have e := h l m (Real.sqrt (l/g)) 1 1 1 hl hm (by positivity)
    one_pos one_pos one_pos
  rw [Real.sq_sqrt (by positivity),mul_one,mul_one,mul_one,
    show l / (l / g) = g by field_simp, mul_comm] at e
  exact e.symm

def affineLaw (M : ℝ → ℝ → ℝ) :=
  ∀ a b x y : ℝ, 0 < a → M (a*x+b) (a*y+b) = a*M x y+b

theorem temperature (M : ℝ → ℝ → ℝ) (h : affineLaw M) (x y : ℝ) :
    (x ≤ y → M x y = x + (y-x)*M 0 1) ∧ (y ≤ x → M x y = y + (x-y)*M 1 0) := by
  have d : M x x = x := by
    have e := h 2 (-x) x x (by norm_num)
    rw [show 2*x + -x = x by ring] at e
    linarith
  rcases lt_trichotomy x y with p|rfl|p
  · refine ⟨fun _ => ?_,fun q => (p.not_ge q).elim⟩
    simpa [add_comm x] using h (y-x) x 0 1 (sub_pos.mpr p)
  · simp [d]
  · refine ⟨fun q => (p.not_ge q).elim,fun _ => ?_⟩
    simpa [add_comm y] using h (x-y) y 1 0 (sub_pos.mpr p)

private lemma fixed (x : ℝ) (h : ∀ f : ℝ → ℝ, StrictMono f → f 0 = 0 → f 1 = 1 → f x = x) :
    x = 0 ∨ x = 1 := by
  have cube := Odd.strictMono_pow (R := ℝ) (show Odd 3 by decide)
  have e := h _ cube (by norm_num) (by norm_num)
  have d := h (fun t => 1-(1-t)^3)
    (fun _ _ lt => sub_lt_sub_left (cube (sub_lt_sub_left lt 1)) 1)
    (by norm_num) (by norm_num)
  have z : x * (x-1) = 0 := by linear_combination (1/3)*e - (1/3)*d
  simpa [sub_eq_zero] using z

theorem increasing (M : ℝ → ℝ → ℝ)
    (h : ∀ f : ℝ → ℝ, StrictMono f → ∀ x y, M (f x) (f y) = f (M x y)) :
    M = min ∨ M = max ∨ M = (fun x _ => x) ∨ M = (fun _ y => y) := by
  have law : affineLaw M := fun a b x y ha => h (fun t => a*t+b)
    (fun _ _ lt => add_lt_add_left (mul_lt_mul_of_pos_left lt ha) _) x y
  have e := temperature M law
  have fixedPair (x y : ℝ) (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) :
      M x y = 0 ∨ M x y = 1 := by
    apply fixed
    intro f hf a b
    rw [← h f hf, show f x = x by rcases hx with rfl|rfl <;> assumption,
      show f y = y by rcases hy with rfl|rfl <;> assumption]
  rcases fixedPair 0 1 (.inl rfl) (.inr rfl) with a|a <;>
    rcases fixedPair 1 0 (.inr rfl) (.inl rfl) with b|b
  · left; funext x y; rcases le_total x y with p|p
    · simpa [a,min_eq_left p] using (e x y).1 p
    · simpa [b,min_eq_right p] using (e x y).2 p
  · right; right; left; funext x y; rcases le_total x y with p|p
    · simpa [a] using (e x y).1 p
    · simpa [b] using (e x y).2 p
  · right; right; right; funext x y; rcases le_total x y with p|p
    · simpa [a] using (e x y).1 p
    · simpa [b] using (e x y).2 p
  · right; left; funext x y; rcases le_total x y with p|p
    · simpa [a,max_eq_right p] using (e x y).1 p
    · simpa [b,max_eq_left p] using (e x y).2 p

/-- Only cyclic symmetry and the translations are needed. -/
theorem three (M : ℝ → ℝ → ℝ → ℝ)
    (rotate : ∀ x y z, M x y z = M y z x)
    (add : ∀ x y z u v w, M (x+u) (y+v) (z+w) = M x y z + M u v w)
    (changes : ∀ a b x y z : ℝ, a ≠ 0 →
      M (a*x+b) (a*y+b) (a*z+b) = a*M x y z + b)
    (x y z : ℝ) : M x y z = (x+y+z)/3 := by
  have zero : M 0 0 0 = 0 := by
    have e := add 0 0 0 0 0 0
    simp only [add_zero] at e
    linarith
  have diag (t : ℝ) : M t t t = t := by
    simpa [zero] using changes 1 t 0 0 0 one_ne_zero
  have e := add (x+y) (y+z) (z+x) z x y
  rw [add x y z y z x,← rotate y z x,← rotate x y z,
    show y+z+x = x+y+z by ring, show z+x+y = x+y+z by ring,diag] at e
  linarith

theorem basket {V : Type*} [AddCommGroup V] [Module ℝ V]
    (β : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (inv : ∀ (g : V ≃ₗ[ℝ] V) (x y : V), β (g x) (g y) = β x y) : β = 0 := by
  ext x y
  let u := Units.mk0 (2:ℝ) (by norm_num)
  have e := inv (LinearEquiv.smulOfUnit u) x y
  change β ((2:ℝ) • x) ((2:ℝ) • y) = β x y at e
  rw [map_smul,LinearMap.smul_apply,map_smul,smul_eq_mul,smul_eq_mul] at e
  change β x y = 0
  linarith

end
end Arche.Lessons.Astra.ClaimsSameEverywhere1.Scales
