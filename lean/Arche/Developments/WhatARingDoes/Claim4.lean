import Mathlib.Algebra.Group.Hom.End
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.WhatARingDoes.Claim4

/-!
Certificate for the claim `m4` of `dev.mod.first.action.what-a-ring-does`, stated in the section
"What do these maps look like?".

`AddMonoid.End A` is the ring of additive maps of `A`, and `f * g` does first `g` and then `f`.
-/

/-- An additive map of `ℤ` is multiplication by its value at `1`. -/
theorem int_apply (f : AddMonoid.End ℤ) (n : ℤ) : f n = n * f 1 := by
  have h := map_zsmul f n (1 : ℤ)
  simpa using h

/-- Multiplication by `a`, as an additive map of `ℤ`. -/
def times (a : ℤ) : AddMonoid.End ℤ := AddMonoidHom.mulLeft a

theorem times_apply (a n : ℤ) : times a n = a * n := rfl

/-- `f ↦ f(1)` is a ring isomorphism from `End(ℤ)` to `ℤ`. -/
def endInt : AddMonoid.End ℤ ≃+* ℤ where
  toFun f := f 1
  invFun := times
  left_inv f := DFunLike.ext _ _ fun n => by
    change f 1 * n = f n
    rw [int_apply f n, mul_comm]
  right_inv a := mul_one a
  map_mul' f g := by
    change f (g 1) = f 1 * g 1
    rw [int_apply, mul_comm]
  map_add' _ _ := rfl

/-- `f(x, y) = x f(1, 0) + y f(0, 1)`. -/
theorem pair_apply (f : AddMonoid.End (ℤ × ℤ)) (x y : ℤ) :
    f (x, y) = x • f (1, 0) + y • f (0, 1) := by
  rw [← map_zsmul, ← map_zsmul, ← map_add]
  congr 1
  ext <;> simp

/-- The additive map with the values `u` at `(1, 0)` and `v` at `(0, 1)`. -/
def ofValues (u v : ℤ × ℤ) : AddMonoid.End (ℤ × ℤ) where
  toFun a := a.1 • u + a.2 • v
  map_zero' := by simp
  map_add' a b := by simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel

theorem ofValues_apply (u v : ℤ × ℤ) (x y : ℤ) : ofValues u v (x, y) = x • u + y • v := rfl

/-- An additive map is determined by its values at `(1, 0)` and `(0, 1)`. -/
theorem ext_values {f g : AddMonoid.End (ℤ × ℤ)} (h1 : f (1, 0) = g (1, 0))
    (h2 : f (0, 1) = g (0, 1)) : f = g :=
  DFunLike.ext _ _ fun a => by
    obtain ⟨x, y⟩ := a
    exact (pair_apply f x y).trans (by rw [h1, h2]; exact (pair_apply g x y).symm)

/-- The matrix whose columns are `f(1, 0)` and `f(0, 1)`. -/
def matrixOf (f : AddMonoid.End (ℤ × ℤ)) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![(f (1, 0)).1, (f (0, 1)).1; (f (1, 0)).2, (f (0, 1)).2]

/-- Column `j` of a matrix with two rows, as an element of `ℤ²`. -/
def col (M : Matrix (Fin 2) (Fin 2) ℤ) (j : Fin 2) : ℤ × ℤ := (M 0 j, M 1 j)

/-- `f ↦ matrixOf f` is a ring isomorphism from `End(ℤ²)` to `M₂(ℤ)`. -/
def endPairs : AddMonoid.End (ℤ × ℤ) ≃+* Matrix (Fin 2) (Fin 2) ℤ where
  toFun := matrixOf
  invFun M := ofValues (col M 0) (col M 1)
  left_inv f := by
    apply ext_values <;> ext <;> simp [ofValues_apply, col, matrixOf]
  right_inv M := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ofValues_apply, col, matrixOf]
  map_mul' f g := by
    have h1 : (f * g) (1, 0) = (g (1, 0)).1 • f (1, 0) + (g (1, 0)).2 • f (0, 1) :=
      pair_apply f _ _
    have h2 : (f * g) (0, 1) = (g (0, 1)).1 • f (1, 0) + (g (0, 1)).2 • f (0, 1) :=
      pair_apply f _ _
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matrixOf, h1, h2, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  map_add' f g := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl

/-- `p(x, y) = (x, 0)`, which erases the second coordinate. -/
def p : AddMonoid.End (ℤ × ℤ) where
  toFun v := (v.1, 0)
  map_zero' := rfl
  map_add' v w := by ext <;> simp

/-- `w(x, y) = (y, x)`, which exchanges the coordinates. -/
def w : AddMonoid.End (ℤ × ℤ) where
  toFun v := (v.2, v.1)
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The claim `m4`. -/
theorem certificate :
    -- the additive maps of `ℤ`
    (∀ (f : AddMonoid.End ℤ) (n : ℤ), f n = n * f 1) ∧
    (∃ e : AddMonoid.End ℤ ≃+* ℤ, ∀ f, e f = f 1) ∧
    -- an additive map of `ℤ²` is determined by two values, which may be any two elements
    (∀ u v : ℤ × ℤ, ∃! f : AddMonoid.End (ℤ × ℤ), f (1, 0) = u ∧ f (0, 1) = v) ∧
    -- with these values as columns one has a ring isomorphism to `M₂(ℤ)`
    (∃ e : AddMonoid.End (ℤ × ℤ) ≃+* Matrix (Fin 2) (Fin 2) ℤ,
      (∀ f, col (e f) 0 = f (1, 0) ∧ col (e f) 1 = f (0, 1)) ∧
      -- the matrix with the rows `a, b` and `c, d` stands for `(x, y) ↦ (ax + by, cx + dy)`
      (∀ a b c d x y : ℤ, e.symm !![a, b; c, d] (x, y) = (a * x + b * y, c * x + d * y)) ∧
      -- the columns of the matrix of `fg` are `f` of the columns of the matrix of `g`
      (∀ f g j, col (e (f * g)) j = f (col (e g) j))) ∧
    -- two maps that do not commute
    ((∀ x y : ℤ, p (x, y) = (x, 0)) ∧ (∀ x y : ℤ, w (x, y) = (y, x)) ∧
      (p * w) (1, 0) = (0, 0) ∧ (w * p) (1, 0) = (0, 1) ∧ p * w ≠ w * p) := by
  have h1 : (p * w) (1, 0) = (0, 0) := rfl
  have h2 : (w * p) (1, 0) = (0, 1) := rfl
  refine ⟨int_apply, ⟨endInt, fun _ => rfl⟩, fun u v => ⟨ofValues u v, ⟨?_, ?_⟩, ?_⟩,
    ⟨endPairs, fun f => ⟨rfl, rfl⟩, fun a b c d x y => ?_, fun f g j => ?_⟩,
    fun _ _ => rfl, fun _ _ => rfl, h1, h2, fun h => ?_⟩
  · simp [ofValues_apply]
  · simp [ofValues_apply]
  · rintro f ⟨rfl, rfl⟩
    apply ext_values <;> simp [ofValues_apply]
  · change ofValues (a, c) (b, d) (x, y) = _
    rw [ofValues_apply]
    ext <;> simp [mul_comm]
  · fin_cases j <;> rfl
  · rw [h, h2] at h1
    exact absurd h1 (by decide)

end Arche.Developments.WhatARingDoes.Claim4
