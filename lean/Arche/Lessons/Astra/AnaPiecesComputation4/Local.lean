import Mathlib

set_option autoImplicit false
noncomputable section

namespace Arche.Lessons.Astra.AnaPiecesComputation4.Local

/-- Coordinates measured from the right angle, with the two legs as axes. -/
def aff (h a b c x y : ℝ) := a + (b-a)/h*x + (c-a)/h*y

def tri (h : ℝ) (f : ℝ → ℝ → ℝ) :=
  ∫ x in (0:ℝ)..h, ∫ y in (0:ℝ)..(h-x), f x y

def gradient (f : ℝ → ℝ → ℝ) (x y : ℝ) :=
  (deriv (fun t => f t y) x, deriv (f x) y)

def dot (p q : ℝ × ℝ) := p.1*q.1 + p.2*q.2

def stiff (h a b c d e f : ℝ) :=
  tri h fun x y => dot (gradient (aff h a b c) x y) (gradient (aff h d e f) x y)

def lenSq (h a b c : ℝ) :=
  dot (gradient (aff h a b c) 0 0) (gradient (aff h a b c) 0 0)

lemma nodal (h a b c : ℝ) (hh : 0 < h) :
    aff h a b c 0 0 = a ∧ aff h a b c h 0 = b ∧ aff h a b c 0 h = c := by
  simp [aff, div_mul_cancel₀ _ hh.ne']

lemma unique (h a b c : ℝ) (hh : 0 < h) (d e f : ℝ)
    (h0 : d + e*0 + f*0 = a) (h1 : d + e*h + f*0 = b) (h2 : d + e*0 + f*h = c) :
    ∀ x y, d+e*x+f*y = aff h a b c x y := by
  intro x y
  rw [aff, ← h0, ← h1, ← h2]
  field_simp
  ring

lemma grad (h a b c x y : ℝ) :
    gradient (aff h a b c) x y = ((b-a)/h,(c-a)/h) := by
  unfold gradient aff
  simp

lemma constant (h a : ℝ) : tri h (fun _ _ => a) = h^2/2*a := by
  unfold tri
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_sub
    (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_const, integral_id]
  simp only [smul_eq_mul]
  ring

lemma area (h : ℝ) : tri h (fun _ _ => 1) = h^2/2 := by rw [constant, mul_one]

lemma load (h a b c : ℝ) (hh : 0 < h) : tri h (aff h a b c) = h^2/6*(a+b+c) := by
  have slice (x : ℝ) : (∫ y in (0:ℝ)..(h-x), aff h a b c x y) =
      (a*h + (c-a)*h/2) + (b-a-c)*x^1 + ((c+a-2*b)/(2*h))*x^2 := by
    unfold aff
    rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id,
      smul_eq_mul]
    field_simp
    ring
  unfold tri
  simp_rw [slice]
  simp (disch := apply Continuous.intervalIntegrable; fun_prop) only
    [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
     intervalIntegral.integral_const, integral_pow, smul_eq_mul]
  norm_num
  field_simp
  ring

lemma pair (h a b c d e f : ℝ) (hh : 0 < h) :
    stiff h a b c d e f = ((b-a)*(e-d)+(c-a)*(f-d))/2 := by
  unfold stiff
  simp_rw [grad]
  rw [constant, dot]
  dsimp
  field_simp

lemma lengths (h : ℝ) (hh : 0 < h) :
    lenSq h 1 0 0 = 2/h^2 ∧ lenSq h 0 1 0 = 1/h^2 ∧ lenSq h 0 0 1 = 1/h^2 := by
  simp only [lenSq, grad, dot]
  refine ⟨?_,?_,?_⟩ <;> field_simp <;> ring

lemma slopes (h : ℝ) (hh : 0 < h) :
    Real.sqrt (lenSq h 1 0 0) = Real.sqrt 2 / h ∧
    Real.sqrt (lenSq h 0 1 0) = 1/h ∧ Real.sqrt (lenSq h 0 0 1) = 1/h := by
  obtain ⟨a,b,c⟩ := lengths h hh
  rw [a,b,c,Real.sqrt_div (by norm_num),Real.sqrt_div (by norm_num),Real.sqrt_sq hh.le,
    Real.sqrt_one]
  exact ⟨rfl,rfl,rfl⟩

def Result : Prop := ∀ h : ℝ, 0 < h →
  tri h (fun _ _ => 1) = h^2/2 ∧
  (∀ a b c, aff h a b c 0 0 = a ∧ aff h a b c h 0 = b ∧ aff h a b c 0 h = c) ∧
  (∀ a b c d e f : ℝ, d+e*0+f*0 = a → d+e*h+f*0 = b → d+e*0+f*h = c →
    ∀ x y, d+e*x+f*y = aff h a b c x y) ∧
  (∀ a b c x y, gradient (aff h a b c) x y = ((b-a)/h,(c-a)/h)) ∧
  (∀ a b c, tri h (aff h a b c) = h^2/6*(a+b+c)) ∧
  (∀ a b c d e f, stiff h a b c d e f = ((b-a)*(e-d)+(c-a)*(f-d))/2) ∧
  (lenSq h 1 0 0 = 2/h^2 ∧ lenSq h 0 1 0 = 1/h^2 ∧ lenSq h 0 0 1 = 1/h^2) ∧
  (Real.sqrt (lenSq h 1 0 0) = Real.sqrt 2 / h ∧
    Real.sqrt (lenSq h 0 1 0) = 1/h ∧ Real.sqrt (lenSq h 0 0 1) = 1/h)

theorem localRule : Result := fun h hh =>
  ⟨area h, fun a b c => nodal h a b c hh, fun a b c => unique h a b c hh, grad h,
    fun a b c => load h a b c hh, fun a b c d e f => pair h a b c d e f hh,
    lengths h hh, slopes h hh⟩

end Arche.Lessons.Astra.AnaPiecesComputation4.Local
