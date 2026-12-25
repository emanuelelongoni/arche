import Mathlib.LinearAlgebra.Determinant

set_option autoImplicit false

namespace Arche.Developments.TwentySevenTerms.Claim5

/-!
Certificate for the claim `m5` of `dev.lin.det.unique.twenty-seven-terms`, stated in the section
"One vector too many".

`Fin n → R` is `R^n`, and the unit column `e j` is `Pi.single j 1`.
-/

/-- With more arguments than coordinates every alternating map is 0: among `m` unit columns chosen
from `n < m` two are equal. -/
theorem too_many {R : Type*} [CommRing R] {m n : ℕ} (h : n < m)
    (f : (Fin n → R) [⋀^Fin m]→ₗ[R] R) : f = 0 := by
  refine Module.Basis.ext_alternating (Pi.basisFun R (Fin n)) fun v hv => ?_
  have := Fintype.card_le_of_injective v hv
  simp only [Fintype.card_fin] at this
  omega

/-- The map `(u_1, ..., u_m) ↦ det (S u_1, ..., S u_m)`, with the columns `S u_j`, is multilinear
and alternating. -/
theorem exists_pullback {R : Type*} [CommRing R] {m n : ℕ} (S : (Fin n → R) →ₗ[R] (Fin m → R)) :
    ∃ f : (Fin n → R) [⋀^Fin m]→ₗ[R] R,
      ∀ u, f u = (Matrix.of fun i j => S (u j) i).det := by
  refine ⟨(Pi.basisFun R (Fin m)).det.compLinearMap S, fun u => ?_⟩
  rw [AlternatingMap.compLinearMap_apply, Pi.basisFun_det_apply, ← Matrix.det_transpose]
  rfl

/-- If `S` is surjective, the map `det (S u_1, ..., S u_m)` takes the value 1. -/
theorem exists_one {R : Type*} [CommRing R] {m n : ℕ} (S : (Fin n → R) →ₗ[R] (Fin m → R))
    (hS : Function.Surjective S) :
    ∃ u : Fin m → Fin n → R, (Matrix.of fun i j => S (u j) i).det = 1 := by
  choose u hu using fun j : Fin m => hS (Pi.single j 1)
  refine ⟨u, ?_⟩
  have : (Matrix.of fun i j => S (u j) i) = 1 := by
    ext i j
    simp [hu, Matrix.one_apply, Pi.single_apply]
  rw [this, Matrix.det_one]

/-- The claim `m5`. -/
theorem certificate :
    -- the groups `Z^2` and `Z^3`: no surjective homomorphism, but a bijection
    (¬ ∃ f : (Fin 2 → ℤ) →+ (Fin 3 → ℤ), Function.Surjective f) ∧
    (∃ f : (Fin 2 → ℤ) → (Fin 3 → ℤ), Function.Bijective f) ∧
    ∀ (R : Type*) [CommRing R] (m n : ℕ),
      -- more vectors than coordinates
      (n < m → ∀ f : (Fin n → R) [⋀^Fin m]→ₗ[R] R, f = 0) ∧
      -- the determinant of the images, for any `m` and `n`
      (∀ S : (Fin n → R) →ₗ[R] (Fin m → R), ∃ f : (Fin n → R) [⋀^Fin m]→ₗ[R] R,
        (∀ u, f u = (Matrix.of fun i j => S (u j) i).det) ∧
        (Function.Surjective S → (1 : R) ≠ 0 → f ≠ 0)) := by
  refine ⟨?_, ?_, fun R _ m n => ⟨too_many, fun S => ?_⟩⟩
  · rintro ⟨f, hf⟩
    obtain ⟨g, hg⟩ := exists_pullback f.toIntLinearMap
    obtain ⟨u, hu⟩ := exists_one f.toIntLinearMap hf
    rw [← hg, too_many (by norm_num) g] at hu
    exact zero_ne_one hu
  · obtain ⟨e⟩ := nonempty_equiv_of_countable (α := Fin 2 → ℤ) (β := Fin 3 → ℤ)
    exact ⟨e, e.bijective⟩
  · obtain ⟨f, hf⟩ := exists_pullback S
    refine ⟨f, hf, fun hS h10 h0 => ?_⟩
    obtain ⟨u, hu⟩ := exists_one S hS
    rw [← hf, h0] at hu
    exact h10 hu.symm

end Arche.Developments.TwentySevenTerms.Claim5
