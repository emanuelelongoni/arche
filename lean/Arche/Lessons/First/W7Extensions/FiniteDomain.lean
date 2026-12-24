import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Tactic

/-! A commutative ring `A` that contains a field `K`, has no zero divisors and has finite dimension
over `K` is a field. There are two proofs. The first solves `a x = 1` with the linear map `x ↦ a x`,
the second reads the inverse off from a shortest polynomial relation for `a`.

"`A` contains `K` as a subring with the same 1" is an algebra whose structure map is injective. -/

namespace Arche.Lessons.First.W7Extensions.FiniteDomain

open Module Polynomial

section Multiplication

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

/-- The map `μ(x) = a x`. It is linear over `K`, since the elements of `K` commute with `a`. -/
def mu (a : A) : A →ₗ[K] A where
  toFun x := a * x
  map_add' x y := mul_add a x y
  map_smul' c x := by
    rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, ← mul_assoc, ← mul_assoc,
      Algebra.commutes c a]

/-- Step 1. `μ` is injective. -/
theorem mu_injective (hz : ∀ a b : A, a * b = 0 → a = 0 ∨ b = 0) {a : A} (ha : a ≠ 0) :
    Function.Injective (mu (K := K) a) := by
  intro x y h
  have h' : a * (x - y) = 0 := by
    rw [mul_sub, sub_eq_zero]
    exact h
  exact sub_eq_zero.mp ((hz _ _ h').resolve_left ha)

/-- Step 2. `μ` is surjective, by the cited statement on spaces of equal finite dimension. -/
theorem mu_surjective [FiniteDimensional K A] (hz : ∀ a b : A, a * b = 0 → a = 0 ∨ b = 0)
    {a : A} (ha : a ≠ 0) : Function.Surjective (mu (K := K) a) :=
  (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp (mu_injective hz ha)

/-- The remark after the proof: if `A` is not commutative, but the elements of `K` commute with
all of `A`, then every nonzero element has an inverse on both sides. -/
theorem remark [FiniteDimensional K A] (hK : Function.Injective (algebraMap K A))
    (hz : ∀ a b : A, a * b = 0 → a = 0 ∨ b = 0) :
    (1 : A) ≠ 0 ∧ ∀ a : A, a ≠ 0 → ∃ b : A, a * b = 1 ∧ b * a = 1 := by
  have one : (1 : A) ≠ 0 := by
    rw [← map_one (algebraMap K A), ← map_zero (algebraMap K A)]
    exact hK.ne one_ne_zero
  have right : ∀ a : A, a ≠ 0 → ∃ b : A, a * b = 1 := fun a ha => mu_surjective (K := K) hz ha 1
  refine ⟨one, fun a ha => ?_⟩
  obtain ⟨b, hb⟩ := right a ha
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact one (by rw [← hb, mul_zero])
  obtain ⟨c, hc⟩ := right b hb0
  have : a = c := by rw [← mul_one a, ← hc, ← mul_assoc, hb, one_mul]
  exact ⟨b, hb, by rw [this, hc]⟩

end Multiplication

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]

/-- `fld.extensions.finite-domain.proof-by-multiplication`. -/
theorem proof_by_multiplication (hK : Function.Injective (algebraMap K A))
    (hz : ∀ a b : A, a * b = 0 → a = 0 ∨ b = 0) [FiniteDimensional K A] : IsField A where
  exists_pair_ne := by
    refine ⟨1, 0, ?_⟩
    rw [← map_one (algebraMap K A), ← map_zero (algebraMap K A)]
    exact hK.ne one_ne_zero
  mul_comm := mul_comm
  mul_inv_cancel {a} ha := by
    -- Step 3: solve `μ(b) = 1`.
    obtain ⟨b, hb⟩ := mu_surjective (K := K) hz ha 1
    exact ⟨b, hb⟩

/-- The powers `1, a, …, a ^ n` are dependent if `n` is the dimension: otherwise they extend to a
basis with more than `n` elements. -/
theorem powers_dependent [FiniteDimensional K A] (a : A) :
    ¬ LinearIndependent K (fun i : Fin (finrank K A + 1) => a ^ (i : ℕ)) := by
  intro h
  let B := Basis.sumExtend h
  have : Finite (Fin (finrank K A + 1) ⊕ Basis.sumExtendIndex h) := Module.Finite.finite_basis B
  have : Finite (Basis.sumExtendIndex h) :=
    Finite.of_injective (Sum.inr : _ → Fin (finrank K A + 1) ⊕ _) Sum.inr_injective
  have count := finrank_eq_nat_card_basis B
  rw [Nat.card_sum, Nat.card_fin] at count
  omega

/-- Step 1. A nonzero polynomial over `K` vanishes at `a`. -/
theorem relation [FiniteDimensional K A] (a : A) : ∃ f : K[X], f ≠ 0 ∧ aeval a f = 0 := by
  obtain ⟨c, hc, i, hi⟩ := Fintype.not_linearIndependent_iff.mp (powers_dependent (K := K) a)
  refine ⟨∑ j, C (c j) * X ^ (j : ℕ), fun h => hi ?_, ?_⟩
  · have := congrArg (fun p : K[X] => p.coeff (i : ℕ)) h
    simpa [coeff_C_mul, coeff_X_pow, Fin.val_inj] using this
  · simpa [map_sum, Algebra.smul_def] using hc

/-- Step 2. A relation of least degree has a nonzero constant term and degree at least 1. -/
theorem shortest (hK : Function.Injective (algebraMap K A))
    (hz : ∀ a b : A, a * b = 0 → a = 0 ∨ b = 0) {a : A} (ha : a ≠ 0) {f : K[X]} (hf : f ≠ 0)
    (hfa : aeval a f = 0)
    (least : ∀ g : K[X], g ≠ 0 → aeval a g = 0 → f.natDegree ≤ g.natDegree) :
    f.coeff 0 ≠ 0 ∧ 1 ≤ f.natDegree := by
  have c0 : f.coeff 0 ≠ 0 := by
    intro h0
    obtain ⟨g, rfl⟩ := X_dvd_iff.mpr h0
    have hg : g ≠ 0 := right_ne_zero_of_mul hf
    rw [map_mul, aeval_X] at hfa
    have small := least g hg ((hz _ _ hfa).resolve_left ha)
    rw [natDegree_X_mul hg] at small
    omega
  refine ⟨c0, Nat.one_le_iff_ne_zero.mpr fun hd => c0 (hK ?_)⟩
  rw [eq_C_of_natDegree_eq_zero hd, aeval_C] at hfa
  rw [hfa, map_zero]

/-- Step 3. The inverse is read off from the relation. -/
theorem inverse {a : A} {f : K[X]} (hfa : aeval a f = 0) (c0 : f.coeff 0 ≠ 0) :
    a * (-(f.coeff 0)⁻¹ • ∑ i ∈ Finset.range f.natDegree, f.coeff (i + 1) • a ^ i) = 1 := by
  have split : a * (∑ i ∈ Finset.range f.natDegree, f.coeff (i + 1) • a ^ i)
      = aeval a f - algebraMap K A (f.coeff 0) := by
    rw [aeval_eq_sum_range, Finset.sum_range_succ', Finset.mul_sum, pow_zero,
      ← Algebra.algebraMap_eq_smul_one, add_sub_cancel_right]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_smul_comm, pow_succ']
  rw [mul_smul_comm, split, hfa, zero_sub, Algebra.smul_def, ← map_neg, ← map_mul, neg_mul_neg,
    inv_mul_cancel₀ c0, map_one]

/-- `fld.extensions.finite-domain.proof-by-relation`. -/
theorem proof_by_relation (hK : Function.Injective (algebraMap K A))
    (hz : ∀ a b : A, a * b = 0 → a = 0 ∨ b = 0) [FiniteDimensional K A] : IsField A where
  exists_pair_ne := by
    refine ⟨1, 0, ?_⟩
    rw [← map_one (algebraMap K A), ← map_zero (algebraMap K A)]
    exact hK.ne one_ne_zero
  mul_comm := mul_comm
  mul_inv_cancel {a} ha := by
    classical
    have ex : ∃ d : ℕ, ∃ f : K[X], f ≠ 0 ∧ aeval a f = 0 ∧ f.natDegree = d := by
      obtain ⟨f, hf, hfa⟩ := relation (K := K) a
      exact ⟨_, f, hf, hfa, rfl⟩
    obtain ⟨f, hf, hfa, hd⟩ := Nat.find_spec ex
    have least : ∀ g : K[X], g ≠ 0 → aeval a g = 0 → f.natDegree ≤ g.natDegree :=
      fun g hg hga => hd ▸ Nat.find_min' ex ⟨g, hg, hga, rfl⟩
    exact ⟨_, inverse hfa (shortest hK hz ha hf hfa least).1⟩

end Arche.Lessons.First.W7Extensions.FiniteDomain
