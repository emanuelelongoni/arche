import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic

/-! In a tower `K ⊆ M ⊆ L` the products of the two bases are a basis of `L` over `K`, and the
degrees multiply. The proof takes coordinates of coordinates. -/

noncomputable section
namespace Arche.Lessons.First.W7Extensions.ProductBasis

open Module

section Tower
variable {K M L I J : Type*} [Field K] [Field M] [Field L] [Algebra K M] [Algebra M L]
  [Algebra K L] [IsScalarTower K M L] [Fintype I] [Fintype J]

/-- The product `x_i y_j`, an element of `L`. -/
def prod (x : I → M) (y : J → L) (p : I × J) : L := algebraMap M L (x p.1) * y p.2

/-- With `c_j = ∑ i, c_ij x_i` the sum `∑ c_ij x_i y_j` is `∑ j, c_j y_j`. -/
theorem collect (x : I → M) (y : J → L) (c : I × J → K) :
    ∑ p, c p • prod x y p = ∑ j, (∑ i, c (i, j) • x i) • y j := by
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [prod, ← Algebra.smul_def, smul_assoc]

/-- Step 1, first half. Each `z` has coordinates `c_j` in `M`, and these have coordinates in `K`. -/
theorem spans (x : Basis I K M) (y : Basis J M L) (z : L) :
    ∃ c : I × J → K, z = ∑ p, c p • prod x y p := by
  obtain ⟨c, hc⟩ : ∃ c : J → M, z = ∑ j, c j • y j := ⟨y.repr z, (y.sum_repr z).symm⟩
  have lower (j : J) : ∃ d : I → K, c j = ∑ i, d i • x i :=
    ⟨x.repr (c j), (x.sum_repr (c j)).symm⟩
  choose d hd using lower
  refine ⟨fun p => d p.2 p.1, ?_⟩
  rw [collect, hc]
  exact Finset.sum_congr rfl fun j _ => by rw [hd j]

/-- Step 1, second half. First all `c_j` are `0`, then all `c_ij`. -/
theorem independent (x : Basis I K M) (y : Basis J M L) (c : I × J → K)
    (h : ∑ p, c p • prod x y p = 0) : ∀ p, c p = 0 := by
  rw [collect] at h
  have upper := Fintype.linearIndependent_iff.mp y.linearIndependent _ h
  rintro ⟨i, j⟩
  exact Fintype.linearIndependent_iff.mp x.linearIndependent (fun i => c (i, j)) (upper j) i

/-- Step 1. The products are a basis. -/
def basis (x : Basis I K M) (y : Basis J M L) : Basis (I × J) K L :=
  Basis.mk (v := prod x y) (Fintype.linearIndependent_iff.mpr (independent x y)) (by
    intro z _
    obtain ⟨c, rfl⟩ := spans x y z
    exact Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩))

theorem basis_apply (x : Basis I K M) (y : Basis J M L) (p : I × J) :
    basis x y p = algebraMap M L (x p.1) * y p.2 := by
  simp [basis, prod]

variable (K M L)

/-- Step 2. Count the basis of the first step. -/
theorem step2 [FiniteDimensional K M] [FiniteDimensional M L] :
    FiniteDimensional K L ∧ finrank K L = finrank M L * finrank K M := by
  let b := basis (finBasis K M) (finBasis M L)
  refine ⟨b.finiteDimensional_of_finite, ?_⟩
  rw [finrank_eq_card_basis b, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]

/-- Step 3. `M` is a subspace of `L`, and a finite basis of `L` over `K` spans `L` over `M`, so it
contains a basis over `M`. -/
theorem step3 [FiniteDimensional K L] : FiniteDimensional K M ∧ FiniteDimensional M L := by
  constructor
  · exact FiniteDimensional.of_injective (IsScalarTower.toAlgHom K M L).toLinearMap
      (algebraMap M L).injective
  · let b := finBasis K L
    have span : Submodule.span M (Set.range b) = ⊤ := by
      refine top_unique fun z _ => ?_
      rw [← b.sum_repr z]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [← algebraMap_smul M (b.repr z i) (b i)]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    obtain ⟨B, hB, hs, hi⟩ := exists_linearIndependent M (Set.range b)
    have : Finite B := (Set.finite_range b).subset hB
    let e : Basis B M L := Basis.mk hi (by rw [Subtype.range_coe, hs, span])
    exact e.finiteDimensional_of_finite

end Tower

/-- Parts (a) and (b) of `fld.extensions.product-basis`, by the steps of its proof. -/
theorem product_basis {K M L : Type*} [Field K] [Field M] [Field L] [Algebra K M] [Algebra M L]
    [Algebra K L] [IsScalarTower K M L] :
    -- (a)
    (∀ (m n : ℕ) (x : Basis (Fin m) K M) (y : Basis (Fin n) M L),
      ∃ b : Basis (Fin m × Fin n) K L, ∀ i j, b (i, j) = algebraMap M L (x i) * y j) ∧
    -- (b)
    (FiniteDimensional K L ↔ FiniteDimensional M L ∧ FiniteDimensional K M) ∧
    (FiniteDimensional K L → finrank K L = finrank M L * finrank K M) := by
  refine ⟨fun m n x y => ⟨basis x y, fun i j => basis_apply x y (i, j)⟩,
    ⟨fun _ => (step3 K M L).symm, fun ⟨_, _⟩ => (step2 K M L).1⟩, fun _ => ?_⟩
  obtain ⟨_, _⟩ := step3 K M L
  exact (step2 K M L).2

/-- The example in `fld.extensions.product-basis`: no field lies strictly between `ℝ` and `ℂ`. -/
theorem complex :
    (∃ b : Basis (Fin 2) ℝ ℂ, b 0 = 1 ∧ b 1 = Complex.I) ∧
    ∀ M : IntermediateField ℝ ℂ, 2 = finrank M ℂ * finrank ℝ M ∧
      (finrank M ℂ = 1 ∨ finrank ℝ M = 1) ∧ (M = ⊥ ∨ M = ⊤) := by
  refine ⟨⟨Complex.basisOneI, by simp, by simp⟩, fun M => ?_⟩
  have two : 2 = finrank M ℂ * finrank ℝ M := by
    rw [← (product_basis (K := ℝ) (M := M) (L := ℂ)).2.2 inferInstance,
      finrank_eq_card_basis Complex.basisOneI, Fintype.card_fin]
  have one : finrank M ℂ = 1 ∨ finrank ℝ M = 1 := by
    rcases (Nat.dvd_prime Nat.prime_two).mp ⟨_, two⟩ with h | h
    · exact .inl h
    · exact .inr (by rw [h] at two; omega)
  refine ⟨two, one, one.symm.imp ?_ ?_⟩
  · exact IntermediateField.finrank_eq_one_iff.mp
  · exact IntermediateField.finrank_eq_one_iff_eq_top.mp

universe u v w

/-- `fld.extensions.product-basis.proof`: all parts of the statement
`fld.extensions.product-basis`, together with its example. -/
theorem product_basis_and_example :
    (∀ (K : Type u) (M : Type v) (L : Type w) [Field K] [Field M] [Field L]
      [Algebra K M] [Algebra M L] [Algebra K L]
      [IsScalarTower K M L],
      (∀ (m n : ℕ) (x : Basis (Fin m) K M) (y : Basis (Fin n) M L),
        ∃ b : Basis (Fin m × Fin n) K L, ∀ i j, b (i, j) = algebraMap M L (x i) * y j) ∧
      (FiniteDimensional K L ↔ FiniteDimensional M L ∧ FiniteDimensional K M) ∧
      (FiniteDimensional K L → finrank K L = finrank M L * finrank K M)) ∧
    (∃ b : Basis (Fin 2) ℝ ℂ, b 0 = 1 ∧ b 1 = Complex.I) ∧
    ∀ M : IntermediateField ℝ ℂ, 2 = finrank M ℂ * finrank ℝ M ∧
      (finrank M ℂ = 1 ∨ finrank ℝ M = 1) ∧ (M = ⊥ ∨ M = ⊤) :=
  ⟨fun _ _ _ => product_basis, complex⟩

end Arche.Lessons.First.W7Extensions.ProductBasis
