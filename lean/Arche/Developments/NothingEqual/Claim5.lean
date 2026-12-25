import Arche.Lessons.First.W2Laws.NormalForms
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

set_option autoImplicit false

namespace Arche.Developments.NothingEqual.Claim5

/-!
Certificate for the claim `m5` of `dev.alg.laws.free-unique.nothing-equal-without-reason`, stated in
the problem "A law for all square matrices".

The proof does not use that the determinant is multiplicative. What is proved is that the equation
for the two matrices of variables, or for all integer matrices, gives the equation over every
commutative ring.
-/

universe u

/-- The eight places: `inl (i, j)` in the first matrix, `inr (i, j)` in the second. -/
abbrev Place := (Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2)

/-- The ring `P` of polynomials with integer coefficients in eight variables. -/
abbrev P := MvPolynomial Place ℤ

/-- The first matrix of variables. -/
noncomputable def X : Matrix (Fin 2) (Fin 2) P := .of fun i j => .X (.inl (i, j))

/-- The second matrix of variables. -/
noncomputable def Y : Matrix (Fin 2) (Fin 2) P := .of fun i j => .X (.inr (i, j))

/-- The entries of two given matrices, as values for the eight variables. -/
def entries {R : Type u} (M N : Matrix (Fin 2) (Fin 2) R) : Place → R :=
  Sum.elim (fun p => M p.1 p.2) fun p => N p.1 p.2

/-- A ring homomorphism that sends the variables to the entries of `M` and `N` sends the two sides
for `X`, `Y` to the two sides for `M`, `N`, since these are formed with `+`, `-` and `·`. -/
theorem sides {R : Type u} [CommRing R] (M N : Matrix (Fin 2) (Fin 2) R) (f : P →+* R)
    (hX : X.map f = M) (hY : Y.map f = N) :
    f (X * Y).det = (M * N).det ∧ f (X.det * Y.det) = M.det * N.det := by
  subst hX hY
  simp [Matrix.det_fin_two]

/-- There is exactly one homomorphism with prescribed matrices as values. -/
theorem exists_hom {R : Type u} [CommRing R] (M N : Matrix (Fin 2) (Fin 2) R) :
    ∃! f : P →+* R, X.map f = M ∧ Y.map f = N := by
  obtain ⟨f, hf, uniq⟩ := Arche.Lessons.First.W2Laws.NormalForms.rings (entries M N)
  refine ⟨f, ⟨?_, ?_⟩, fun g hg => uniq g ?_⟩
  · ext i j; exact hf (.inl (i, j))
  · ext i j; exact hf (.inr (i, j))
  · rintro (⟨i, j⟩ | ⟨i, j⟩)
    · exact congrFun (congrFun hg.1 i) j
    · exact congrFun (congrFun hg.2 i) j

/-- Part 1 of the problem: the pair `X`, `Y` decides for all pairs. -/
theorem from_variables (h : (X * Y).det = X.det * Y.det) (R : Type u) [CommRing R]
    (M N : Matrix (Fin 2) (Fin 2) R) : (M * N).det = M.det * N.det := by
  obtain ⟨f, ⟨hX, hY⟩, -⟩ := exists_hom M N
  rw [← (sides M N f hX hY).1, h, (sides M N f hX hY).2]

/-- An integer polynomial that vanishes at all integer places is zero. -/
theorem eq_zero_of_values (p : P) (h : ∀ v : Place → ℤ, MvPolynomial.eval v p = 0) : p = 0 :=
  MvPolynomial.funext fun v => by rw [h, map_zero]

/-- Part 2 of the problem: the integer matrices decide about `X`, `Y`. -/
theorem from_integers
    (h : ∀ M N : Matrix (Fin 2) (Fin 2) ℤ, (M * N).det = M.det * N.det) :
    (X * Y).det = X.det * Y.det := by
  rw [← sub_eq_zero]
  refine eq_zero_of_values _ fun v => ?_
  obtain ⟨h1, h2⟩ := sides (X.map (MvPolynomial.eval v)) (Y.map (MvPolynomial.eval v))
    (MvPolynomial.eval v) rfl rfl
  rw [map_sub, h1, h2, h, sub_self]

/-- The claim `m5`. -/
theorem certificate :
    -- the determinant is `x₁₁ x₂₂ - x₁₂ x₂₁`
    (∀ (R : Type u) [CommRing R] (M : Matrix (Fin 2) (Fin 2) R),
      M.det = M 0 0 * M 1 1 - M 0 1 * M 1 0) ∧
    -- for `M`, `N` over a commutative ring there is a homomorphism (exactly one) with `X ↦ M` and
    -- `Y ↦ N`, entry by entry, and it carries the two sides for `X`, `Y` to those for `M`, `N`
    (∀ (R : Type u) [CommRing R] (M N : Matrix (Fin 2) (Fin 2) R),
      (∃! f : P →+* R, X.map f = M ∧ Y.map f = N) ∧
      ∀ f : P →+* R, X.map f = M → Y.map f = N →
        f (X * Y).det = (M * N).det ∧ f (X.det * Y.det) = M.det * N.det) ∧
    -- so the equation for `X`, `Y` gives it over every commutative ring
    ((X * Y).det = X.det * Y.det →
      ∀ (R : Type u) [CommRing R] (M N : Matrix (Fin 2) (Fin 2) R),
        (M * N).det = M.det * N.det) ∧
    -- an integer polynomial in the eight variables that vanishes at all integer places is zero
    (∀ p : P, (∀ v : Place → ℤ, MvPolynomial.eval v p = 0) → p = 0) ∧
    -- so the equation for all integer matrices gives it for `X`, `Y`, and over every commutative ring
    ((∀ M N : Matrix (Fin 2) (Fin 2) ℤ, (M * N).det = M.det * N.det) →
      (X * Y).det = X.det * Y.det ∧
      ∀ (R : Type u) [CommRing R] (M N : Matrix (Fin 2) (Fin 2) R),
        (M * N).det = M.det * N.det) :=
  ⟨fun _ _ M => Matrix.det_fin_two M, fun _ _ M N => ⟨exists_hom M N, sides M N⟩, from_variables,
    eq_zero_of_values, fun h => ⟨from_integers h, from_variables (from_integers h)⟩⟩

end Arche.Developments.NothingEqual.Claim5
