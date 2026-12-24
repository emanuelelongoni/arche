import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Tactic

/-! # The general polynomial of degree `n` and its space of coefficients -/

namespace Arche.Lessons.MissingAlgebra.Parameters

open Polynomial

/-- The polynomial `xⁿ + a₁xⁿ⁻¹ + ⋯ + aₙ` with the coefficients `a₁ = a 0, …, aₙ = a (n - 1)`. -/
noncomputable def gen {R : Type*} [CommRing R] {n : ℕ} (a : Fin n → R) : R[X] :=
  X ^ n + ∑ i : Fin n, C (a i) * X ^ (n - 1 - (i : ℕ))

/-- The set `B`: the coefficients `a` with `P(a) ≠ 0` for which `f_a` has `n` different roots. -/
def Base {n : ℕ} (P : MvPolynomial (Fin n) ℂ) : Set (Fin n → ℂ) :=
  {a | MvPolynomial.eval a P ≠ 0 ∧ {x | (gen a).IsRoot x}.ncard = n}

section
variable {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}

theorem gen_map (φ : R →+* S) (a : Fin n → R) : (gen a).map φ = gen (φ ∘ a) := by
  simp [gen, Polynomial.map_sum]

theorem gen_low (a : Fin n → R) :
    (∑ i : Fin n, C (a i) * X ^ (n - 1 - (i : ℕ))).degree < (n : WithBot ℕ) := by
  rw [Polynomial.degree_lt_iff_coeff_zero]
  intro m hm
  rw [Polynomial.finsetSum_coeff]
  exact Finset.sum_eq_zero fun i _ => by
    rw [coeff_C_mul, coeff_X_pow, ite_eq_right (by have := i.2; omega), mul_zero]

theorem gen_monic (a : Fin n → R) : (gen a).Monic := monic_X_pow_add (gen_low a)

theorem gen_natDegree [Nontrivial R] (a : Fin n → R) : (gen a).natDegree = n := by
  refine natDegree_eq_of_degree_eq_some ?_
  rw [gen, degree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact gen_low a), degree_X_pow]

theorem gen_coeff (a : Fin n → R) (i : Fin n) : (gen a).coeff (n - 1 - i) = a i := by
  have hi := i.2
  rw [gen, coeff_add, coeff_X_pow, ite_eq_right (by omega), zero_add, finsetSum_coeff,
    Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [coeff_C_mul, coeff_X_pow, ite_eq_right, mul_zero]
    have := j.2
    intro h; exact hj (Fin.ext (by omega))
  · simp

/-- A monic polynomial of degree `n` is the polynomial of its coefficients. -/
theorem gen_of_monic {f : R[X]} (hf : f.Monic) (hn : f.natDegree = n) :
    gen (fun i : Fin n => f.coeff (n - 1 - i)) = f := by
  ext k
  rcases lt_trichotomy k n with h | h | h
  · have := gen_coeff (fun i : Fin n => f.coeff (n - 1 - i)) ⟨n - 1 - k, by omega⟩
    simpa [show n - 1 - (n - 1 - k) = k by omega] using this
  · subst h
    have : Nontrivial R ∨ Subsingleton R := (subsingleton_or_nontrivial R).symm
    rcases this with h | h
    · have h1 := (gen_monic (fun i : Fin k => f.coeff (k - 1 - i))).coeff_natDegree
      rw [gen_natDegree] at h1
      rw [h1, ← hn, hf.coeff_natDegree]
    · exact Subsingleton.elim _ _
  · rcases subsingleton_or_nontrivial R with h' | h'
    · exact Subsingleton.elim _ _
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [gen_natDegree]; exact h),
        coeff_eq_zero_of_natDegree_lt (by omega)]

end

variable {n : ℕ}

theorem gen_eval (a : Fin n → ℂ) (x : ℂ) :
    (gen a).eval x = x ^ n + ∑ i : Fin n, a i * x ^ (n - 1 - (i : ℕ)) := by
  simp [gen, eval_finsetSum]

/-- The roots counted by `Base` are the elements of `roots`. -/
theorem roots_set (a : Fin n → ℂ) : {x | (gen a).IsRoot x} = ((gen a).roots.toFinset : Set ℂ) := by
  ext x; simp [(gen_monic a).ne_zero]

theorem card_roots_iff (a : Fin n → ℂ) :
    {x | (gen a).IsRoot x}.ncard = n ↔ (gen a).Separable := by
  rw [roots_set, Set.ncard_coe_finset, ← nodup_roots_iff_of_splits (gen_monic a).ne_zero
    (IsAlgClosed.splits _), ← Multiset.toFinset_card_eq_card_iff_nodup,
    ← (IsAlgClosed.splits (gen a)).natDegree_eq_card_roots, gen_natDegree]

/-- Listing the `n` different roots. -/
theorem exists_list {a : Fin n → ℂ} (h : {x | (gen a).IsRoot x}.ncard = n) :
    ∃ r : Fin n → ℂ, Function.Injective r ∧ ∀ x, (gen a).IsRoot x ↔ ∃ i, r i = x := by
  have hc : ((gen a).roots.toFinset).card = n := by rw [← Set.ncard_coe_finset, ← roots_set, h]
  let e := (Finset.equivFinOfCardEq hc).symm
  refine ⟨fun i => e i, fun i j hij => e.injective (Subtype.ext hij), fun x => ?_⟩
  have hx : (gen a).IsRoot x ↔ x ∈ (gen a).roots.toFinset := by simp [(gen_monic a).ne_zero]
  rw [hx]
  constructor
  · intro h; exact ⟨e.symm ⟨x, h⟩, by simp⟩
  · rintro ⟨i, rfl⟩; exact (e i).2

/-- The polynomial with the listed roots. -/
theorem gen_prod {a : Fin n → ℂ} {r : Fin n → ℂ} (hr : Function.Injective r)
    (h : ∀ i, (gen a).IsRoot (r i)) : gen a = ∏ i, (X - C (r i)) := by
  refine eq_of_monic_of_dvd_of_natDegree_le (monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _)
    (gen_monic a) ?_ ?_
  · exact Finset.prod_dvd_of_coprime
      (fun i _ j _ hij => pairwise_coprime_X_sub_C hr hij) fun i _ => dvd_iff_isRoot.2 (h i)
  · rw [gen_natDegree, natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]; simp

end Arche.Lessons.MissingAlgebra.Parameters
