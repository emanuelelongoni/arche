import Arche.Lessons.RealClosed.Shared
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.GroupTheory.Sylow

/-! # `R(i)` is algebraically closed, with Galois theory and Sylow's theorem
(logic.real.adjoin-i.proof) -/

open Polynomial IntermediateField Module
namespace Arche.Lessons.RealClosed.AdjoinI
open Shared

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-! ### Step 2: the Galois group is a `2`-group -/

/-- An extension of `R` of odd degree has degree `1`. -/
lemma finrank_eq_one_of_odd (h : SquaresAndOddRoots R) (F : Type*) [Field F] [Algebra R F]
    [FiniteDimensional R F] (hodd : Odd (finrank R F)) : finrank R F = 1 := by
  obtain ⟨γ, hγ⟩ := Field.exists_primitive_element R F
  have hint : IsIntegral R γ := .of_finite R γ
  have hdeg : (minpoly R γ).natDegree = finrank R F := by
    rw [← adjoin.finrank hint, hγ, finrank_top']
  obtain ⟨x, hx⟩ := h.root (minpoly R γ) (hdeg ▸ hodd)
  have := degree_eq_one_of_irreducible_of_root (minpoly.irreducible hint) hx
  rw [← hdeg]
  exact natDegree_eq_of_degree_eq_some this

variable (L : Type*) [Field L] [Algebra R L] [FiniteDimensional R L] [IsGalois R L]

lemma exists_card_eq_two_pow (h : SquaresAndOddRoots R) : ∃ k, Nat.card Gal(L/R) = 2 ^ k := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let H : Sylow 2 Gal(L/R) := default
  set F := fixedField (H : Subgroup Gal(L/R)) with hF
  -- The fixed field of `H` has the degree `[G : H]`.
  have h1 : finrank F L = Nat.card H := finrank_fixedField_eq_card _
  have h2 : finrank R F * finrank F L = Nat.card Gal(L/R) := by
    rw [finrank_mul_finrank, IsGalois.card_aut_eq_finrank]
  have h3 : finrank R F = (H : Subgroup Gal(L/R)).index := by
    rw [← (H : Subgroup Gal(L/R)).index_mul_card, h1] at h2
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos h2
  have hodd : Odd (finrank R F) := by
    rw [h3, ← Nat.not_even_iff_odd, even_iff_two_dvd]
    exact H.not_dvd_index
  -- So `H = G`.
  rw [finrank_eq_one_of_odd h F hodd, one_mul, h1] at h2
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.1 H.isPGroup
  exact ⟨k, h2 ▸ hk⟩

/-! ### Step 3: no extension -/

variable {C : Type*} [Field C] [Algebra R C] {i : C}

lemma finrank_eq_one (h : SquaresAndOddRoots R) (hi : i ^ 2 = -1) (hC : R⟮i⟯ = ⊤)
    [Algebra C L] [IsScalarTower R C L] : finrank C L = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : CharZero C := charZero_of_injective_algebraMap (algebraMap R C).injective
  have : FiniteDimensional C L := .right R C L
  have : FiniteDimensional R C := .left R C L
  have : IsGalois C L := .tower_top_of_isGalois R C L
  obtain ⟨k, hk⟩ := exists_card_eq_two_pow L h
  have hdvd : finrank C L ∣ 2 ^ k := by
    rw [← hk, IsGalois.card_aut_eq_finrank, ← finrank_mul_finrank R C L]
    exact dvd_mul_left _ _
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hdvd
  rcases j with _ | j
  · simpa using hj
  exfalso
  have hcard : Nat.card Gal(L/C) = 2 ^ (j + 1) := by rw [IsGalois.card_aut_eq_finrank, hj]
  -- A subgroup of index `2` and its fixed field of degree `2` over `C`.
  obtain ⟨N, hN⟩ := Sylow.exists_subgroup_card_pow_prime 2 (G := Gal(L/C)) (n := j)
    (hcard ▸ pow_dvd_pow 2 (Nat.le_succ j))
  set F := fixedField N
  have hF : finrank C F = 2 := by
    have h1 : finrank F L = 2 ^ j := (finrank_fixedField_eq_card N).trans hN
    have h2 := finrank_mul_finrank C F L
    rw [h1, hj, pow_succ'] at h2
    exact Nat.eq_of_mul_eq_mul_right (by positivity) h2
  -- Every quadratic polynomial over `C` has a root in `C`.
  obtain ⟨γ, hγ⟩ := Field.exists_primitive_element C F
  have hint : IsIntegral C γ := .of_finite C γ
  have hdeg : (minpoly C γ).natDegree = 2 := by
    rw [← adjoin.finrank hint, hγ, finrank_top', hF]
  obtain ⟨x, hx⟩ := exists_root_of_natDegree_eq_two two_ne_zero (isSquare_withI h hi hC) hdeg
  have := natDegree_eq_of_degree_eq_some
    (degree_eq_one_of_irreducible_of_root (minpoly.irreducible hint) hx)
  exact absurd (hdeg.symm.trans this) (by norm_num)

/-- A finite extension `M` of `C` lies in a finite Galois extension of `R`. So `M = C`. -/
lemma finrank_eq_one' (h : SquaresAndOddRoots R) (hi : i ^ 2 = -1) (hC : R⟮i⟯ = ⊤)
    (M : Type*) [Field M] [Algebra C M] [FiniteDimensional C M] : finrank C M = 1 := by
  have : FiniteDimensional R C := finiteDimensional_withI hi hC
  let _ : Algebra R M := ((algebraMap C M).comp (algebraMap R C)).toAlgebra
  have : IsScalarTower R C M := .of_algebraMap_eq fun _ => rfl
  have : FiniteDimensional R M := .trans R C M
  have : Algebra.IsAlgebraic R (AlgebraicClosure M) := .trans R M _
  have : IsAlgClosure R (AlgebraicClosure M) := ⟨inferInstance, inferInstance⟩
  have : Normal R (AlgebraicClosure M) := inferInstance
  have : IsGalois R (normalClosure R M (AlgebraicClosure M)) := ⟨⟩
  let _ : Algebra C (normalClosure R M (AlgebraicClosure M)) :=
    ((algebraMap M _).comp (algebraMap C M)).toAlgebra
  have : IsScalarTower C M (normalClosure R M (AlgebraicClosure M)) := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower R C (normalClosure R M (AlgebraicClosure M)) := .of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply R M (normalClosure R M (AlgebraicClosure M))]
    rfl
  have h1 := finrank_eq_one (normalClosure R M (AlgebraicClosure M)) h hi hC
  have h2 := finrank_mul_finrank C M (normalClosure R M (AlgebraicClosure M))
  rw [h1] at h2
  exact Nat.eq_one_of_mul_eq_one_right h2

/-- logic.real.adjoin-i.proof. If in the ordered field `R` each positive element is a square and each
polynomial of odd degree has a root, then `C = R(i)` with `i² = -1` is algebraically closed. -/
theorem isAlgClosed_adjoin_i {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (square : ∀ a : R, 0 < a → ∃ b, b ^ 2 = a)
    (root : ∀ f : R[X], Odd f.natDegree → ∃ x, f.eval x = 0)
    {C : Type*} [Field C] [Algebra R C] {i : C} (hi : i ^ 2 = -1) (hC : R⟮i⟯ = ⊤) :
    IsAlgClosed C := by
  have h : SquaresAndOddRoots R := ⟨square, root⟩
  refine .of_exists_root _ fun p hp hirr => ?_
  have : Fact (Irreducible p) := ⟨hirr⟩
  have : FiniteDimensional C (AdjoinRoot p) := (AdjoinRoot.powerBasis hirr.ne_zero).finite
  have h1 := finrank_eq_one' h hi hC (AdjoinRoot p)
  rw [(AdjoinRoot.powerBasis hirr.ne_zero).finrank, AdjoinRoot.powerBasis_dim] at h1
  exact exists_root_of_degree_eq_one ((degree_eq_iff_natDegree_eq hirr.ne_zero).2 h1)

end Arche.Lessons.RealClosed.AdjoinI
