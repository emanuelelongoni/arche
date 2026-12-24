import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

/-!
# Sectional curvatures determine the tensor

A real form in four variables with the symmetries of curvature is determined by its values
`R x y y x`.
-/

namespace Arche.Lessons.Riemannian.Sectional

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A real function of four vectors that is linear in each variable and has the symmetries of
the curvature tensor. -/
structure IsCurvatureForm (R : V → V → V → V → ℝ) : Prop where
  lin₁ : ∀ y z w, IsLinearMap ℝ fun x => R x y z w
  lin₂ : ∀ x z w, IsLinearMap ℝ fun y => R x y z w
  lin₃ : ∀ x y w, IsLinearMap ℝ fun z => R x y z w
  lin₄ : ∀ x y z, IsLinearMap ℝ fun w => R x y z w
  swap₁₂ : ∀ x y z w, R x y z w = -R y x z w
  swap₃₄ : ∀ x y z w, R x y z w = -R x y w z
  cyclic : ∀ x y z w, R x y z w + R y z x w + R z x y w = 0

variable {R R' : V → V → V → V → ℝ}

/-- Step 1. Add the cyclic sum, written four times. -/
theorem pair_symm (h : IsCurvatureForm R) (x y z w : V) : R x y z w = R z w x y := by
  -- the claim with the names of the prose
  have key : ∀ x y z w, R z x y w = R y w z x := by
    intro x y z w
    have e₁ := h.cyclic x y z w
    have e₂ := h.cyclic y z w x
    have e₃ := h.cyclic z w x y
    have e₄ := h.cyclic w x y z
    -- the four pairs that cancel
    have c₁ := h.swap₃₄ x y z w
    have c₂ := h.swap₃₄ y z x w
    have c₃ := h.swap₃₄ z w y x
    have c₄ := h.swap₃₄ w x z y
    -- the sign is changed twice
    have d₁ : R x z w y = R z x y w := by rw [h.swap₁₂, h.swap₃₄, neg_neg]
    have d₂ : R y w x z = R w y z x := by rw [h.swap₁₂, h.swap₃₄, neg_neg]
    have s : 2 * R z x y w + 2 * R w y z x = 0 := by linarith
    have t := h.swap₁₂ w y z x
    linarith
  exact key y z x w

/-- Step 2, first half: insert `x + z`. -/
theorem zero_middle (h : IsCurvatureForm R) (h0 : ∀ x y, R x y y x = 0) (x y z : V) :
    R x y y z = 0 := by
  have e := h0 (x + z) y
  rw [(h.lin₁ y y (x + z)).map_add, (h.lin₄ x y y).map_add, (h.lin₄ z y y).map_add,
    h0 x y, h0 z y] at e
  have f : R z y y x = R x y y z := by
    rw [pair_symm h z y y x, h.swap₁₂, h.swap₃₄, neg_neg]
  linarith

/-- Step 2: a form that vanishes on planes is zero. -/
theorem eq_zero_of_planes (h : IsCurvatureForm R) (h0 : ∀ x y, R x y y x = 0) (x y z w : V) :
    R x y z w = 0 := by
  -- insert `y + w`: the form changes sign if the second and third variable are exchanged
  have sw : ∀ x y w z, R x y w z = -R x w y z := by
    intro x y w z
    have e := zero_middle h h0 x (y + w) z
    rw [(h.lin₂ x (y + w) z).map_add, (h.lin₃ x y z).map_add, (h.lin₃ x w z).map_add,
      zero_middle h h0 x y z, zero_middle h h0 x w z] at e
    linarith
  -- so the three terms of the cyclic sum are equal
  have r₁ : R y z x w = R x y z w := by rw [sw y z x w, h.swap₁₂ y x z w, neg_neg]
  have r₂ : R z x y w = R x y z w := by rw [h.swap₁₂ z x y w, sw x z y w, neg_neg]
  have e := h.cyclic x y z w
  linarith

private theorem linear_sub {f g : V → ℝ} (hf : IsLinearMap ℝ f) (hg : IsLinearMap ℝ g) :
    IsLinearMap ℝ fun x => f x - g x :=
  ⟨fun a b => by rw [hf.map_add, hg.map_add]; ring,
    fun c a => by rw [hf.map_smul, hg.map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring⟩

/-- The difference of two forms with the symmetries has them too. -/
theorem IsCurvatureForm.sub (h : IsCurvatureForm R) (h' : IsCurvatureForm R') :
    IsCurvatureForm fun x y z w => R x y z w - R' x y z w where
  lin₁ y z w := linear_sub (h.lin₁ y z w) (h'.lin₁ y z w)
  lin₂ x z w := linear_sub (h.lin₂ x z w) (h'.lin₂ x z w)
  lin₃ x y w := linear_sub (h.lin₃ x y w) (h'.lin₃ x y w)
  lin₄ x y z := linear_sub (h.lin₄ x y z) (h'.lin₄ x y z)
  swap₁₂ x y z w := by linarith [h.swap₁₂ x y z w, h'.swap₁₂ x y z w]
  swap₃₄ x y z w := by linarith [h.swap₃₄ x y z w, h'.swap₃₄ x y z w]
  cyclic x y z w := by linarith [h.cyclic x y z w, h'.cyclic x y z w]

/-- Step 3. Two forms with equal values on planes are equal. -/
theorem eq_of_planes (h : IsCurvatureForm R) (h' : IsCurvatureForm R')
    (e : ∀ x y, R x y y x = R' x y y x) : R = R' := by
  funext x y z w
  exact sub_eq_zero.mp
    (eq_zero_of_planes (h.sub h') (fun x y => sub_eq_zero.mpr (e x y)) x y z w)

/-- The form of constant curvature `κ`. -/
noncomputable def constForm (κ : ℝ) (x y z w : V) : ℝ :=
  κ * (inner ℝ y z * inner ℝ x w - inner ℝ x z * inner ℝ y w)

/-- Step 4: the form of constant curvature has the symmetries. -/
theorem isCurvatureForm_constForm (κ : ℝ) : IsCurvatureForm (constForm (V := V) κ) where
  lin₁ y z w := ⟨fun a b => by simp only [constForm, inner_add_left]; ring,
    fun c a => by simp only [constForm, real_inner_smul_left, smul_eq_mul]; ring⟩
  lin₂ x z w := ⟨fun a b => by simp only [constForm, inner_add_left]; ring,
    fun c a => by simp only [constForm, real_inner_smul_left, smul_eq_mul]; ring⟩
  lin₃ x y w := ⟨fun a b => by simp only [constForm, inner_add_right]; ring,
    fun c a => by simp only [constForm, real_inner_smul_right, smul_eq_mul]; ring⟩
  lin₄ x y z := ⟨fun a b => by simp only [constForm, inner_add_right]; ring,
    fun c a => by simp only [constForm, real_inner_smul_right, smul_eq_mul]; ring⟩
  swap₁₂ x y z w := by simp only [constForm]; ring
  swap₃₄ x y z w := by simp only [constForm]; ring
  cyclic x y z w := by
    simp only [constForm, real_inner_comm z x, real_inner_comm y x, real_inner_comm z y]; ring

/-- Certifies `geo.riemannian.sectional.proof`: a form with the symmetries of curvature
(a) is symmetric under the exchange of the two pairs, (b) is zero if it vanishes on planes, and
is determined by its values on planes, and (c) is the standard form if these values are
constant. -/
theorem sectional (h : IsCurvatureForm R) :
    (∀ x y z w, R x y z w = R z w x y) ∧
    ((∀ x y, R x y y x = 0) → ∀ x y z w, R x y z w = 0) ∧
    (∀ R' : V → V → V → V → ℝ, IsCurvatureForm R' →
      (∀ x y, R x y y x = R' x y y x) → R = R') ∧
    (∀ κ : ℝ, (∀ x y : V, R x y y x = κ * (‖x‖ ^ 2 * ‖y‖ ^ 2 - inner ℝ x y ^ 2)) →
      ∀ x y z w, R x y z w =
        κ * (inner ℝ y z * inner ℝ x w - inner ℝ x z * inner ℝ y w)) := by
  refine ⟨pair_symm h, eq_zero_of_planes h, fun R' h' e => eq_of_planes h h' e, ?_⟩
  intro κ hκ x y z w
  have e : R = constForm κ := by
    refine eq_of_planes h (isCurvatureForm_constForm κ) fun x y => ?_
    rw [hκ, constForm, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      real_inner_comm x y]
    ring
  rw [e, constForm]

end Arche.Lessons.Riemannian.Sectional
