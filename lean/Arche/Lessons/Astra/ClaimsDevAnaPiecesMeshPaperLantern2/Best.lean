import Mathlib

set_option autoImplicit false
open Set
open scoped RealInnerProductSpace
noncomputable section

namespace Arche.Lessons.Astra.ClaimsDevAnaPiecesMeshPaperLantern2.Best

/-- Apply this in the energy inner product ∫ ∇u · ∇v. The only property of
the nodal interpolant used in the estimate is that it belongs to V. -/
def Nearest : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (V : Submodule ℝ H) (load : H → ℝ) (u uV : H), uV ∈ V →
    (∀ v ∈ V, ⟪u,v⟫ = load v) → (∀ v ∈ V, ⟪uV,v⟫ = load v) →
    ∀ w ∈ V, ‖u-uV‖ ≤ ‖u-w‖ ∧ (‖u-uV‖ = ‖u-w‖ ↔ w = uV)

lemma nearest : Nearest := by
  intro H _ _ V load u uV hv hu hV w hw
  have orth : ⟪u-uV,uV-w⟫ = 0 := by
    rw [inner_sub_left, hu _ (V.sub_mem hv hw), hV _ (V.sub_mem hv hw), sub_self]
  have p := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ orth
  rw [sub_add_sub_cancel] at p
  refine ⟨by nlinarith [sq_nonneg ‖uV-w‖, norm_nonneg (u-w)], ?_⟩
  constructor
  · intro h
    have hz : ‖uV-w‖ = 0 := by nlinarith
    exact (sub_eq_zero.mp (norm_eq_zero.mp hz)).symm
  · rintro rfl
    rfl

/- A square with four triangles, each joining one side to the centre.
The charts are signed coordinate permutations of 0 ≤ x ≤ 1, |y| ≤ x.
Thus they preserve area and slope inner products. -/
def chart (swap neg : Bool) (x y : ℝ) : ℝ × ℝ :=
  let s := if neg then -x else x
  if swap then (y,s) else (s,y)
def exactU (p : ℝ × ℝ) := (1-p.1^2)*(1-p.2^2)
def tent (a : ℝ) (p : ℝ × ℝ) := a*(1-max |p.1| |p.2|)
def u (x y : ℝ) := (1-x^2)*(1-y^2)
def v (a x _ : ℝ) := a*(1-x)
def load (x y : ℝ) := 4-2*x^2-2*y^2

def Trial (w : ℝ × ℝ → ℝ) : Prop :=
  Continuous w ∧ ∀ i j : Bool,
    (∀ y : ℝ, |y| ≤ 1 → w (chart i j 1 y) = 0) ∧
    ∃ a b c : ℝ, ∀ x y : ℝ, |y| ≤ x → x ≤ 1 → w (chart i j x y) = a+b*x+c*y

lemma restrict (i j : Bool) (x y : ℝ) (h : |y| ≤ x) :
    exactU (chart i j x y) = u x y ∧
    ∀ a, tent a (chart i j x y) = v a x y := by
  have hx : 0 ≤ x := (abs_nonneg _).trans h
  cases i <;> cases j <;> simp [chart, exactU, tent, u, v, abs_of_nonneg hx,
    max_eq_left h, max_eq_right h, mul_comm]

lemma space (a : ℝ) : Trial (tent a) := by
  refine ⟨by unfold tent; fun_prop, fun i j => ⟨?_, a,-a,0,?_⟩⟩
  · intro y h
    rw [(restrict i j _ _ h).2, v]
    ring
  · intro x y h _
    rw [(restrict i j _ _ h).2, v]
    ring

lemma one_dof (w : ℝ × ℝ → ℝ) (hw : Trial w) (i j : Bool)
    (x y : ℝ) (h : |y| ≤ x) (h1 : x ≤ 1) :
    w (chart i j x y) = v (w (0,0)) x y := by
  obtain ⟨hb,a,b,c,he⟩ := hw.2 i j
  have hz : chart i j 0 0 = (0,0) := by cases i <;> cases j <;> simp [chart]
  have ha := he 0 0 (by norm_num) (by norm_num)
  rw [hz] at ha
  have h0 := he 1 0 (by norm_num) le_rfl
  have h2 := he 1 1 (by norm_num) le_rfl
  rw [hb 0 (by norm_num)] at h0
  rw [hb 1 (by norm_num)] at h2
  rw [he x y h h1, v, ha, show b = -a by linarith, show c = 0 by linarith]
  ring

def dx (f : ℝ → ℝ → ℝ) (x y : ℝ) := deriv (fun s => f s y) x
def dy (f : ℝ → ℝ → ℝ) (x y : ℝ) := deriv (f x) y

lemma ux (x y : ℝ) : dx u x y = -2*x*(1-y^2) := by
  unfold dx u
  rw [deriv_mul_const, deriv_const_sub, deriv_pow]
  norm_num; ring
lemma uy (x y : ℝ) : dy u x y = -2*y*(1-x^2) := by
  unfold dy u
  rw [deriv_const_mul _ (by fun_prop), deriv_const_sub, deriv_pow]
  norm_num; ring
lemma vx (a x y : ℝ) : dx (v a) x y = -a := by
  unfold dx v
  rw [deriv_const_mul _ (by fun_prop), deriv_const_sub, deriv_id'']
  ring
lemma vy (a x y : ℝ) : dy (v a) x y = 0 := by simp [dy,v]

lemma pde (x y : ℝ) : -dx (dx u) x y - dy (dy u) x y = load x y := by
  unfold dx dy
  change -deriv (fun s => dx u s y) x - deriv (dy u x) y = _
  simp_rw [ux, show dy u x = fun t => -2*t*(1-x^2) from funext (uy x)]
  simp [load, deriv_mul_const, deriv_const_mul]
  <;> ring
