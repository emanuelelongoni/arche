import Mathlib
open Filter Topology Finset
namespace Arche.Lessons.Padic.ProductFormula

private lemma natural {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ}
    (hs : n.primeFactors ⊆ S) (hp : ∀ p ∈ S, Nat.Prime p) :
    (∏ p ∈ S, padicNorm p n) = (n : ℚ)⁻¹ := by
  have factors : (∏ p ∈ S, p ^ n.factorization p) = n := by
    refine (prod_subset (s₁ := n.factorization.support) hs ?_).symm.trans
      (Nat.prod_factorization_pow_eq_self hn)
    intro p _ h
    rw [Finsupp.notMem_support_iff.mp h, pow_zero]
  calc
    _ = ∏ p ∈ S, ((p : ℚ)^n.factorization p)⁻¹ := by
      refine prod_congr rfl fun p h => ?_
      let : Fact p.Prime := ⟨hp p h⟩
      rw [padicNorm.eq_zpow_of_ne_zero (Nat.cast_ne_zero.mpr hn), padicValRat.of_nat,
        zpow_neg, zpow_natCast, Nat.factorization_def n (hp p h)]
    _ = _ := by simp only [prod_inv_distrib, ← Nat.cast_pow, ← Nat.cast_prod, factors]

private lemma sign (p : ℕ) [Fact p.Prime] (x : ℚ) :
    padicNorm p x = padicNorm p x.num.natAbs / padicNorm p x.den := by
  conv => lhs; rw [← Rat.num_div_den x, padicNorm.div]
  rw [← Int.cast_natCast x.num.natAbs, Int.natCast_natAbs, Int.cast_abs, abs_eq_max_neg]
  cases le_total (x.num : ℚ) (-x.num) with
  | inl h => rw [max_eq_right h, padicNorm.neg]
  | inr h => rw [max_eq_left h]

/-- nt.padic.product-formula.proof -/
theorem formula (x : ℚ) (hx : x ≠ 0) :
    ∃ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) ∧
      (∀ p : ℕ, Nat.Prime p → p ∉ S → padicNorm p x = 1) ∧
      |x| * ∏ p ∈ S, padicNorm p x = 1 := by
  have hn : x.num.natAbs ≠ 0 := by simp [hx]
  let S := x.num.natAbs.primeFactors ∪ x.den.primeFactors
  have hp : ∀ p ∈ S, Nat.Prime p := by
    intro p h
    exact (mem_union.mp h).elim Nat.prime_of_mem_primeFactors Nat.prime_of_mem_primeFactors
  refine ⟨S, hp, ?_, ?_⟩
  · intro p h out
    let : Fact p.Prime := ⟨h⟩
    rw [sign, (padicNorm.nat_eq_one_iff _).mpr, (padicNorm.nat_eq_one_iff _).mpr, div_one]
    · exact fun d => out (mem_union_right _ (Nat.mem_primeFactors.mpr ⟨h,d,x.den_ne_zero⟩))
    exact fun d => out (mem_union_left _ (Nat.mem_primeFactors.mpr ⟨h,d,hn⟩))
  have split : (∏ p ∈ S, padicNorm p x) =
      ∏ p ∈ S, padicNorm p x.num.natAbs / padicNorm p x.den := by
    refine prod_congr rfl fun p h => ?_
    let : Fact p.Prime := ⟨hp p h⟩
    exact sign p x
  have mag : |x| = (x.num.natAbs : ℚ) / x.den := by
    conv => lhs; rw [← Rat.num_div_den x, abs_div]
    rw [← Int.cast_natCast x.num.natAbs, Int.natCast_natAbs, Int.cast_abs, abs_of_nonneg (Nat.cast_nonneg x.den : (0:ℚ) ≤ x.den)]
  rw [split, prod_div_distrib, natural hn subset_union_left hp,
    natural x.den_ne_zero subset_union_right hp, mag]
  have := x.den_ne_zero
  field_simp


end Arche.Lessons.Padic.ProductFormula
