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
    have hz : ‖uV-w‖ = 0 := by rw [h] at p; exact sq_eq_zero_iff.mp (by linarith)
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
  rw [deriv_mul_const (by fun_prop), deriv_const_sub, (hasDerivAt_pow 2 x).deriv]
  norm_num
lemma uy (x y : ℝ) : dy u x y = -2*y*(1-x^2) := by
  unfold dy u
  rw [deriv_const_mul _ (by fun_prop), deriv_const_sub, (hasDerivAt_pow 2 y).deriv]
  norm_num; ring
lemma vx (a x y : ℝ) : dx (v a) x y = -a := by
  unfold dx v
  rw [deriv_const_mul _ (by fun_prop), deriv_const_sub, deriv_id'']
  ring
lemma vy (a x y : ℝ) : dy (v a) x y = 0 := by unfold dy v; simp

lemma pde (x y : ℝ) : -dx (dx u) x y - dy (dy u) x y = load x y := by
  unfold dx dy
  change -deriv (fun s => dx u s y) x - deriv (dy u x) y = _
  simp_rw [ux, show dy u x = fun t => -2*t*(1-x^2) from funext (uy x)]
  simp [load]
  ring

/-- Integrate a common chart expression over the four congruent triangles. -/
def total (f : ℝ → ℝ → ℝ) : ℝ :=
  4 * ∫ x in (0:ℝ)..1, ∫ y in -x..x, f x y

def stiffness (f : ℝ → ℝ → ℝ) (b : ℝ) :=
  total fun x y => dx f x y * dx (v b) x y + dy f x y * dy (v b) x y
def rhs (b : ℝ) := total fun x y => load x y * v b x y
def errorSq (a : ℝ) :=
  total fun x y => (dx u x y - dx (v a) x y)^2 + (dy u x y - dy (v a) x y)^2

private lemma horizontal (x a b c : ℝ) :
    (∫ y in -x..x, a + b*y^2 + c*y^4) = 2*a*x + (2*b/3)*x^3 + (2*c/5)*x^5 := by
  simp (disch := apply Continuous.intervalIntegrable; fun_prop) only [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, integral_pow, smul_eq_mul]
  ring

lemma force (b : ℝ) : rhs b = 64*b/15 := by
  have slice (x : ℝ) : (∫ y in -x..x, load x y * v b x y) =
      (8*b)*x^1 + (-8*b)*x^2 + (-16*b/3)*x^3 + (16*b/3)*x^4 := by
    have e (y : ℝ) : load x y * v b x y =
        ((4-2*x^2)*b*(1-x)) + (-2*b*(1-x))*y^2 + 0*y^4 := by unfold load v; ring
    simp_rw [e, horizontal]
    ring
  unfold rhs total
  simp_rw [slice]
  simp (disch := apply Continuous.intervalIntegrable; fun_prop) only [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
    integral_pow]
  norm_num
  ring

lemma pairing (b : ℝ) : stiffness u b = 64*b/15 := by
  have slice (x : ℝ) : (∫ y in -x..x, dx u x y * dx (v b) x y + dy u x y * dy (v b) x y) =
      (4*b)*x^2 + (-4*b/3)*x^4 := by
    have e (y : ℝ) : dx u x y * dx (v b) x y + dy u x y * dy (v b) x y =
        (2*x*b) + (-2*x*b)*y^2 + 0*y^4 := by rw [ux,vx,vy]; ring
    simp_rw [e, horizontal]
    ring
  unfold stiffness total
  simp_rw [slice]
  simp (disch := apply Continuous.intervalIntegrable; fun_prop) only [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
    integral_pow]
  norm_num
  ring

lemma stiff (a b : ℝ) : stiffness (v a) b = 4*a*b := by
  unfold stiffness total
  simp only [vx,vy,mul_zero,add_zero,intervalIntegral.integral_const,smul_eq_mul]
  simp_rw [sub_neg_eq_add, ← two_mul, mul_assoc]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const, integral_id]
  ring

lemma err (a : ℝ) : errorSq a = 4*a^2 - 128*a/15 + 256/45 := by
  have slice (x : ℝ) : (∫ y in -x..x, (dx u x y - dx (v a) x y)^2 + (dy u x y - dy (v a) x y)^2) =
      (2*a^2)*x^1 + (-8*a)*x^2 + (32/3)*x^3 + (8*a/3)*x^4 + (-32/3)*x^5 + (64/15)*x^7 := by
    have e (y : ℝ) : (dx u x y - dx (v a) x y)^2 + (dy u x y - dy (v a) x y)^2 =
        (a-2*x)^2 + (4*a*x+4*x^4-16*x^2+4)*y^2 + (4*x^2)*y^4 := by
      rw [ux,uy,vx,vy]; ring
    simp_rw [e, horizontal]
    ring
  unfold errorSq total
  simp_rw [slice]
  simp (disch := apply Continuous.intervalIntegrable; fun_prop) only [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
    integral_pow]
  norm_num
  ring

lemma cover (p : ℝ × ℝ) (hp : max |p.1| |p.2| ≤ 1) :
    ∃ (i j : Bool) (x y : ℝ), |y| ≤ x ∧ x ≤ 1 ∧ chart i j x y = p := by
  rcases le_total |p.2| |p.1| with h | h
  · rcases le_total 0 p.1 with h1 | h1
    · exact ⟨false,false,|p.1|,p.2,h,(max_le_iff.mp hp).1,by simp [chart,abs_of_nonneg h1]⟩
    · exact ⟨false,true,|p.1|,p.2,h,(max_le_iff.mp hp).1,by simp [chart,abs_of_nonpos h1]⟩
  · rcases le_total 0 p.2 with h2 | h2
    · exact ⟨true,false,|p.2|,p.1,h,(max_le_iff.mp hp).2,by simp [chart,abs_of_nonneg h2]⟩
    · exact ⟨true,true,|p.2|,p.1,h,(max_le_iff.mp hp).2,by simp [chart,abs_of_nonpos h2]⟩

lemma preserve (i j : Bool) (x y s t : ℝ) :
    ((chart i j x y).1 - (chart i j s t).1)^2 +
    ((chart i j x y).2 - (chart i j s t).2)^2 = (x-s)^2 + (y-t)^2 := by
  cases i <;> cases j <;> simp [chart] <;> ring

def answers (a : ℝ) : Prop := ∀ b : ℝ, stiffness (v a) b = rhs b

def Example : Prop :=
  (∀ p : ℝ × ℝ, max |p.1| |p.2| ≤ 1 →
    ∃ (i j : Bool) (x y : ℝ), |y| ≤ x ∧ x ≤ 1 ∧ chart i j x y = p) ∧
  (∀ (i j : Bool) (x y s t : ℝ), ((chart i j x y).1 - (chart i j s t).1)^2 +
    ((chart i j x y).2 - (chart i j s t).2)^2 = (x-s)^2 + (y-t)^2) ∧
  (∀ (i j : Bool) (x y : ℝ), |y| ≤ x → exactU (chart i j x y) = u x y ∧
    ∀ a, tent a (chart i j x y) = v a x y) ∧
  (∀ a, Trial (tent a)) ∧
  (∀ w, Trial w → ∀ i j x y, |y| ≤ x → x ≤ 1 → w (chart i j x y) = v (w (0,0)) x y) ∧
  (∀ x y, -dx (dx u) x y - dy (dy u) x y = load x y) ∧
  (∀ b, stiffness u b = rhs b) ∧
  (∀ p : ℝ × ℝ, max |p.1| |p.2| = 1 → exactU p = 0 ∧ tent 1 p = 0) ∧
  exactU (0,0) = tent 1 (0,0) ∧
  (∀ a, answers a ↔ a = 16/15) ∧
  tent (16/15) (0,0) ≠ tent 1 (0,0) ∧
  errorSq (16/15) < errorSq 1 ∧ ¬ answers 1

/-- why-enough. The third option is the projection inequality.
The four-triangle example simultaneously rules out the other three. -/
theorem certificate : Nearest ∧ Example := by
  refine ⟨nearest,cover,preserve,restrict,space,one_dof,pde,?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun b => (pairing b).trans (force b).symm
  · intro p hp
    have hz (x : ℝ) (hx : |x| = 1) : 1-x^2 = 0 := by rw [← sq_abs, hx]; norm_num
    constructor
    · rcases le_total |p.1| |p.2| with h | h
      · rw [max_eq_right h] at hp
        rw [exactU, hz _ hp, mul_zero]
      · rw [max_eq_left h] at hp
        rw [exactU, hz _ hp, zero_mul]
    · simp [tent,hp]
  · norm_num [exactU,tent]
  · intro a
    constructor
    · intro h
      have hh := h 1
      rw [stiff,force] at hh
      linarith
    · rintro rfl b
      rw [stiff,force]
      ring
  · norm_num [tent]
  · norm_num [err]
  · intro h
    have hh := h 1
    norm_num [stiff,force] at hh

end Arche.Lessons.Astra.ClaimsDevAnaPiecesMeshPaperLantern2.Best
