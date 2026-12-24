import Mathlib

namespace Arche.Lessons.PolynomialRoots.CyclotomicPrimePower
open Polynomial

variable (p : ℕ) [hp : Fact p.Prime]

private lemma reduction (k : ℕ) :
    cyclotomic (p^(k+1)) (ZMod p) = (X - 1)^((p-1)*p^k) := by
  have frob (i : ℕ) : (X - 1 : (ZMod p)[X])^(p^i) = X^(p^i) - 1 := by
    rw [sub_pow_char_pow (p := p), one_pow]
  have nz : (X - 1 : (ZMod p)[X]) ≠ 0 := by
    simpa using X_sub_C_ne_zero (1 : ZMod p)
  apply mul_right_cancel₀ (pow_ne_zero (p^k) nz)
  rw [← pow_add, show (p-1)*p^k+p^k = p^(k+1) by
    rw [← Nat.succ_mul, show (p-1).succ = p by have := hp.out.pos; omega, pow_succ'], frob, frob]
  exact cyclotomic_prime_pow_mul_X_pow_sub_one _ p k

private lemma factor (k : ℕ) {g : ℤ[X]} (hm : g.Monic) (hd : g.natDegree ≠ 0)
    (hg : g ∣ cyclotomic (p^(k+1)) ℤ) : (p : ℤ) ∣ g.eval 1 := by
  let r := Int.castRingHom (ZMod p)
  have div : g.map r ∣ (X - 1)^((p-1)*p^k) := by
    rw [← reduction, ← map_cyclotomic _ r]
    exact map_dvd r hg
  have pr : Prime (X - 1 : (ZMod p)[X]) := by simpa using prime_X_sub_C (1 : ZMod p)
  obtain ⟨i, _, ha⟩ := (dvd_prime_pow pr _).mp div
  have mon : Monic (X - 1 : (ZMod p)[X]) := by simpa using monic_X_sub_C (1 : ZMod p)
  have eq := eq_of_monic_of_associated (hm.map r) (mon.pow i) ha
  have hi : i ≠ 0 := by
    intro e
    apply hd
    rw [← hm.natDegree_map r, eq, e, pow_zero, natDegree_one]
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  change r (g.eval 1) = 0
  rw [← eval_map_apply, eq, eval_pow, eval_sub, eval_X, eval_one, map_one,
    sub_self, zero_pow hi]

/-- ring.roots.cyclotomic-prime-power.proof with k counting the exponent of q. -/
theorem noFactors (k : ℕ) :
    Irreducible (∑ i ∈ Finset.range p, ((X : ℚ[X]) ^ p^k)^i) := by
  have value : eval 1 (cyclotomic (p^(k+1)) ℤ) = p := by
    rw [cyclotomic_prime_pow_eq_geom_sum hp.out, eval_finsetSum]
    simp
  rw [← cyclotomic_prime_pow_eq_geom_sum hp.out, ← map_cyclotomic _ (algebraMap ℤ ℚ),
    ← (cyclotomic.monic _ ℤ).irreducible_iff_irreducible_map_fraction_map,
    (cyclotomic.monic _ ℤ).irreducible_iff_natDegree]
  constructor
  · intro h
    rw [h, eval_one] at value
    have := hp.out.two_le
    omega
  intro g h mg mh e
  by_contra! bad
  have a := factor p k mg bad.1 (dvd_of_mul_right_eq _ e)
  have b := factor p k mh bad.2 (dvd_of_mul_left_eq _ e)
  have d := mul_dvd_mul a b
  rw [← eval_mul, e, value] at d
  have u : IsUnit (p : ℤ) := isUnit_of_dvd_one
    ((mul_dvd_mul_iff_left (by exact_mod_cast hp.out.ne_zero : (p : ℤ) ≠ 0)).mp
      (by simpa using d))
  exact (Nat.prime_iff_prime_int.mp hp.out).not_isUnit u

end Arche.Lessons.PolynomialRoots.CyclotomicPrimePower
