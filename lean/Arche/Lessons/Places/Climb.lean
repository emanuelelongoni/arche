import Mathlib
import Arche.Lessons.QuadraticForms.Shared
import Arche.Lessons.Padic.Squares

/-! x.nt.places.climb.solution: from `9 = 6 + 3` to `163² = 46·17² + 59·15²`, and why `46` and `61` fail. -/

namespace Arche.Lessons.Places.Climb
open PadicInt QuadraticForms.Shared

/-- Step 1. The formula in (a) is the product of two norms: the two norms, and then the equation. -/
theorem formula {R : Type*} [CommRing R] {a b b' t X Y Z : R} (ht : t^2-a = b*b') (h : Z^2 = a*X^2+b'*Y^2) :
    (t*Z+a*X)^2 = a*(Z+t*X)^2+b*(b'*Y)^2 := by
  have norms : (t*Z+a*X)^2-a*(Z+t*X)^2 = (t^2-a)*(Z^2-a*X^2) := by ring
  have right : (t^2-a)*(Z^2-a*X^2) = b*(b'*Y)^2 := by rw [ht,h]; ring
  linear_combination norms+right

/-- The three identities. -/
lemma identities : (20:ℤ)^2-46 = 59*6 ∧ (12:ℤ)^2-6 = 46*3 ∧ (3:ℤ)^2-6 = 3*1 := by norm_num

/-- Step 2. Each equation comes from the one before by the formula and a division by a common factor. -/
theorem climb : (163:ℤ)^2 = 46*17^2+59*15^2 := by
  obtain ⟨i1,i2,i3⟩ := identities
  -- `Z² = 6X² + Y²` has the solution `(0,1,1)`
  have s0 : (1:ℤ)^2 = 6*0^2+1*1^2 := by norm_num
  have s1 : (3*1+6*0:ℤ)^2 = 6*(1+3*0)^2+3*(1*1)^2 := formula i3 s0
  have s2 : (42:ℤ)^2 = 6*15^2+46*3^2 := by
    have : (12*3+6*1:ℤ)^2 = 6*(3+12*1)^2+46*(3*1)^2 := formula i2 (by linear_combination s1)
    linear_combination this
  have s3 : (14:ℤ)^2 = 6*5^2+46*1^2 := by
    refine mul_left_cancel₀ (show (3:ℤ)^2 ≠ 0 by norm_num) ?_
    linear_combination s2
  -- read with `a = 46` and `b' = 6`
  have s3' : (14:ℤ)^2 = 46*1^2+6*5^2 := by rw [s3]; ring
  have s4 : (20*14+46*1:ℤ)^2 = 46*(14+20*1)^2+59*(6*5)^2 := formula i1 s3'
  refine mul_left_cancel₀ (show (2:ℤ)^2 ≠ 0 by norm_num) ?_
  linear_combination s4

/-- The smaller solution of the answer. -/
lemma smaller : (39:ℤ)^2 = 46*1^2+59*5^2 := by norm_num

local instance : Fact (Nat.Prime 23) := ⟨by norm_num⟩

/-- `15` is not a square modulo `23`; so `z² = 15y²` has only the solution zero there. -/
lemma nonsquare : ∀ y z : ZMod 23, z^2 = 15*y^2 → y = 0 ∧ z = 0 := by
  have list : ∀ s : ZMod 23, s^2 ≠ 15 := by decide
  intro y z h
  have hy : y = 0 := by
    by_contra n
    exact list (z/y) (by field_simp; linear_combination h)
  refine ⟨hy,?_⟩
  rw [hy] at h; simpa using h

/-- Step 3. There is no solution in `ℚ_23`. -/
theorem neighbour : ¬ Solvable (46 : ℚ_[23]) 61 := by
  intro s
  obtain ⟨x,y,z,un,e⟩ := primitive s
  have e' : z^2 = 46*x^2+61*y^2 := by
    apply PadicInt.coe_inj.mp; push_cast; exact e
  have m := congrArg toZMod e'
  simp only [map_add,map_mul,map_pow,map_ofNat] at m
  rw [show (46 : ZMod 23) = 0 by decide,show (61 : ZMod 23) = 15 by decide,zero_mul,zero_add] at m
  obtain ⟨ry,rz⟩ := nonsquare _ _ m
  obtain ⟨y',rfl⟩ := (Arche.Lessons.Padic.Hensel.red y).mp ry
  obtain ⟨z',rfl⟩ := (Arche.Lessons.Padic.Hensel.red z).mp rz
  push_cast at e'
  -- `23²` divides `46x²`, so `23` divides `x`
  have k : 2*x^2 = 23*(z'^2-61*y'^2) := by
    refine mul_left_cancel₀ (show (23 : ℤ_[23]) ≠ 0 by norm_num) ?_
    linear_combination -e'
  have rx : toZMod x = 0 := by
    have := congrArg toZMod k
    simp only [map_mul,map_pow,map_ofNat] at this
    rw [show (23 : ZMod 23) = 0 by decide,zero_mul] at this
    simpa using (mul_eq_zero.mp this).resolve_left (by decide)
  rw [Padic.Squares.unitRed,Padic.Squares.unitRed,Padic.Squares.unitRed] at un
  exact un.elim (· rx) (·.elim (· ry) (· rz))

/-- x.nt.places.climb.solution, all three parts. -/
theorem solution :
    (∀ a b b' t X Y Z : ℤ, t^2-a = b*b' → b ≠ 0 → Z^2 = a*X^2+b'*Y^2 →
      (t*Z+a*X)^2 = a*(Z+t*X)^2+b*(b'*Y)^2) ∧
    ((20:ℤ)^2-46 = 59*6 ∧ (12:ℤ)^2-6 = 46*3 ∧ (3:ℤ)^2-6 = 3*1) ∧
    ((163:ℤ)^2 = 46*17^2+59*15^2 ∧ (39:ℤ)^2 = 46*1^2+59*5^2) ∧
    ∀ x y z : ℚ, z^2 = 46*x^2+61*y^2 → (x,y,z) = (0,0,0) := by
  refine ⟨fun a b b' t X Y Z ht _ h => formula ht h,identities,⟨climb,smaller⟩,fun x y z h => ?_⟩
  by_contra n
  refine neighbour ⟨x,y,z,?_,by exact_mod_cast congrArg (Rat.cast : ℚ → ℚ_[23]) h⟩
  simpa using n

end Arche.Lessons.Places.Climb
