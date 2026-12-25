import Arche.Lessons.First.W6Modules.Rank
import Mathlib.Algebra.Field.ZMod

set_option autoImplicit false

namespace Arche.Developments.HowMany.Claim2

/-!
Certificate for the claim `m2` of `dev.mod.free.rank.how-many`, stated in "Look at the integers with one eye closed".
`A.col j` is the column `j` of the matrix `A`, and `A.map φ` is the matrix with `φ` applied to every entry.
-/

open Module Submodule Function

/-- If `AB = 1` over a commutative ring, then the columns of `A` generate all columns. -/
theorem columns {S : Type*} [CommRing S] {m n : ℕ} (A : Matrix (Fin n) (Fin m) S) (B : Matrix (Fin m) (Fin n) S)
    (h : A * B = 1) : span S (Set.range A.col) = ⊤ := by
  rw [← Matrix.range_mulVecLin, LinearMap.range_eq_top]
  intro x
  exact ⟨B.mulVec x, by rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, h, Matrix.one_mulVec]⟩

/-- Generators as the columns of `A`, and the coefficients for `e_j` in the column `j` of `B`. -/
theorem factors {S : Type*} [CommRing S] {m n : ℕ} (v : Fin m → Fin n → S) (hv : span S (Set.range v) = ⊤) :
    ∃ (A : Matrix (Fin n) (Fin m) S) (B : Matrix (Fin m) (Fin n) S), A.col = v ∧ A * B = 1 := by
  have h : ∀ j : Fin n, ∃ c : Fin m → S, ∑ i, c i • v i = Pi.single j 1 := fun j =>
    (mem_span_range_iff_exists_fun S).1 (hv ▸ mem_top)
  choose c hc using h
  refine ⟨Matrix.of fun i j => v j i, Matrix.of fun i j => c j i, rfl, ?_⟩
  ext i j
  have := congrFun (hc j) i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
  simp only [Matrix.mul_apply, Matrix.of_apply, mul_comm (v _ i), this, Matrix.one_apply, Pi.single_apply]

/-- After a homomorphism to a field the columns generate, so there are at least `n` of them. -/
theorem in_field {R K : Type*} [CommRing R] [Field K] (φ : R →+* K) {m n : ℕ} (A : Matrix (Fin n) (Fin m) R)
    (B : Matrix (Fin m) (Fin n) R) (h : A * B = 1) :
    span K (Set.range (A.map φ).col) = ⊤ ∧ n ≤ m := by
  have e : A.map φ * B.map φ = 1 := by
    rw [← Matrix.map_mul, h, Matrix.map_one φ φ.map_zero φ.map_one]
  have g := columns _ _ e
  refine ⟨g, ?_⟩
  have := finrank_range_le_card (R := K) (A.map φ).col
  rw [Set.finrank, g, finrank_top, finrank_fin_fun, Fintype.card_fin] at this
  exact this

/-- The claim `m2`. -/
theorem certificate :
    (∀ (m n : ℕ) (v : Fin m → Fin n → ℤ), span ℤ (Set.range v) = ⊤ → 2 ^ n ≤ 2 ^ m) ∧
    (∀ (R K : Type*) [CommRing R] [Field K] (φ : R →+* K) (m n : ℕ) (A : Matrix (Fin n) (Fin m) R)
      (B : Matrix (Fin m) (Fin n) R), A * B = 1 → span K (Set.range (A.map φ).col) = ⊤ ∧ n ≤ m) ∧
    ∀ (R : Type*) [CommRing R] (m n : ℕ) (v : Fin m → Fin n → R), span R (Set.range v) = ⊤ →
      ∃ (A : Matrix (Fin n) (Fin m) R) (B : Matrix (Fin m) (Fin n) R), A.col = v ∧ A * B = 1 := by
  refine ⟨fun m n v hv => ?_, fun R K _ _ φ m n A B h => in_field φ A B h, fun R _ m n v hv => factors v hv⟩
  have := Fact.mk Nat.prime_two
  obtain ⟨A, B, -, h⟩ := factors v hv
  exact Nat.pow_le_pow_right two_pos (in_field (Int.castRingHom (ZMod 2)) A B h).2

end Arche.Developments.HowMany.Claim2
