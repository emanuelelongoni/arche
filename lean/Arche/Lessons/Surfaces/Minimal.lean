import Mathlib

namespace Arche.Lessons.Surfaces.Minimal
open Real
noncomputable section

-- Coordinatewise partial derivatives.
abbrev Vec := ℝ × ℝ × ℝ
abbrev Param := ℝ → ℝ → Vec
def du (f : Param) : Param := fun u v =>
  (deriv (fun t => (f t v).1) u, deriv (fun t => (f t v).2.1) u,
   deriv (fun t => (f t v).2.2) u)
def dv (f : Param) : Param := fun u v =>
  (deriv (fun t => (f u t).1) v, deriv (fun t => (f u t).2.1) v,
   deriv (fun t => (f u t).2.2) v)

def X : Param := fun u v => (cosh v * cos u, cosh v * sin u, v)
def Y : Param := fun u v => (sinh v * sin u, -(sinh v * cos u), u)

def dot (a b : Vec) := a.1*b.1 + a.2.1*b.2.1 + a.2.2*b.2.2
def cross (a b : Vec) : Vec :=
  (a.2.1*b.2.2-a.2.2*b.2.1, a.2.2*b.1-a.1*b.2.2, a.1*b.2.1-a.2.1*b.1)
def normal (f : Param) (u v : ℝ) : Vec :=
  let w := cross (du f u v) (dv f u v)
  (√(dot w w))⁻¹ • w

def first (f : Param) (u v : ℝ) : Vec :=
  (dot (du f u v) (du f u v), dot (du f u v) (dv f u v), dot (dv f u v) (dv f u v))
def second (f : Param) (u v : ℝ) : Vec :=
  let n := normal f u v
  (dot (du (du f) u v) n, dot (dv (du f) u v) n, dot (dv (dv f) u v) n)

def mean (f : Param) (u v : ℝ) :=
  let g := first f u v
  let b := second f u v
  (g.1*b.2.2 - 2*g.2.1*b.2.1 + g.2.2*b.1) / (2*(g.1*g.2.2-g.2.1^2))

macro "partials" : tactic => `(tactic|
  simp [du, dv, X, Y, deriv_const_mul, deriv_mul_const, deriv_neg])

lemma xu (u v : ℝ) : du X u v = (cosh v * -sin u, cosh v * cos u, 0) := by
  partials
lemma yu (u v : ℝ) : du Y u v = (sinh v * cos u, sinh v * sin u, 1) := by
  partials
lemma yvv (u v : ℝ) : dv (dv Y) u v = (sinh v * sin u, -(sinh v * cos u), 0) := by
  partials

def W (u v : ℝ) : Vec := (cosh v*cos u, cosh v*sin u, -(cosh v*sinh v))
def N (u v : ℝ) : Vec := (cos u/cosh v, sin u/cosh v, -sinh v/cosh v)

lemma normalized (u v : ℝ) :
    (√(dot (W u v) (W u v)))⁻¹ • W u v = N u v := by
  have sq : dot (W u v) (W u v) = (cosh v ^ 2)^2 := by
    unfold dot W
    dsimp
    linear_combination cosh v ^ 2 * sin_sq_add_cos_sq u -
      cosh v ^ 2 * cosh_sq_sub_sinh_sq v
  rw [sq, sqrt_sq (sq_nonneg _)]
  have hp := cosh_pos v
  ext <;> simp [W, N] <;> field_simp

lemma firstX (u v : ℝ) : first X u v = (cosh v ^ 2, 0, cosh v ^ 2) := by
  have ht := sin_sq_add_cos_sq u
  have hh := cosh_sq_sub_sinh_sq v
  unfold first dot
  partials
  grind

lemma normalX (u v : ℝ) : normal X u v = N u v := by
  have ht := sin_sq_add_cos_sq u
  have w : cross (du X u v) (dv X u v) = W u v := by
    unfold cross W
    partials
    grind
  unfold normal
  rw [w]
  exact normalized u v

lemma secondX (u v : ℝ) : second X u v = (-1, 0, 1) := by
  have ht := sin_sq_add_cos_sq u
  have hp := cosh_pos v
  unfold second
  rw [normalX]
  unfold N dot
  ext <;> partials <;> field_simp <;> grind

lemma firstY (u v : ℝ) : first Y u v = (cosh v ^ 2, 0, cosh v ^ 2) := by
  have ht := sin_sq_add_cos_sq u
  have hh := cosh_sq_sub_sinh_sq v
  unfold first dot
  partials
  grind

lemma normalY (u v : ℝ) : normal Y u v = N u v := by
  have ht := sin_sq_add_cos_sq u
  have w : cross (du Y u v) (dv Y u v) = W u v := by
    unfold cross W
    partials
    grind
  unfold normal
  rw [w]
  exact normalized u v

lemma secondY (u v : ℝ) : second Y u v = (0, 1, 0) := by
  have ht := sin_sq_add_cos_sq u
  have hp := cosh_pos v
  unfold second
  rw [normalY]
  unfold N dot
  ext <;> partials <;> field_simp <;> grind

/-- geo.surfaces.minimal.proof, step 3. -/
theorem examples (u v : ℝ) :
    mean X u v = 0 ∧ mean Y u v = 0 ∧ first X u v = first Y u v ∧
    0 < (first X u v).1 * (first X u v).2.2 - (first X u v).2.1 ^ 2 := by
  simp [mean, firstX, firstY, secondX, secondY]
  positivity

-- In tangent coordinates the linear term in each metric entry comes
-- from the shape operator. The two normal slopes enter only quadratically.
def entry (a b c : ℝ) (s : ℝ) := a + s*b + s^2*c

lemma slope (a b c : ℝ) : HasDerivAt (entry a b c) b 0 := by
  unfold entry
  simpa using (((hasDerivAt_id' (0:ℝ)).mul_const b).const_add a |>.fun_add
    (((hasDerivAt_id' (0:ℝ)).pow 2).mul_const c))

/-- geo.surfaces.minimal.proof, step 1 from the expanded metric entries. -/
theorem density (E F G L M P h a b c : ℝ) (reg : 0 < E*G-F^2) :
    HasDerivAt (fun s => √(entry E (-2*h*L) a s * entry G (-2*h*P) c s -
      entry F (-2*h*M) b s ^ 2))
      (-2*h*((E*P-2*F*M+G*L)/(2*(E*G-F^2)))*√(E*G-F^2)) 0 := by
  have dE := slope E (-2*h*L) a
  have dF := slope F (-2*h*M) b
  have dG := slope G (-2*h*P) c
  have d := (dE.mul dG).sub (dF.pow 2)
  have nz : entry E (-2*h*L) a 0 * entry G (-2*h*P) c 0 -
      entry F (-2*h*M) b 0 ^ 2 ≠ 0 := by simpa [entry] using reg.ne'
  convert d.sqrt nz using 1
  simp [entry]
  have hp := sqrt_pos.mpr reg
  field_simp
  rw [sq_sqrt reg.le]
  ring

end
end Arche.Lessons.Surfaces.Minimal
