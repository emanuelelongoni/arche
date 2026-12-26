import Arche.Lessons.Next.N1Factoring.Unity
import Mathlib.RingTheory.Polynomial.Cyclotomic.Factorization

namespace Arche.Lessons.Astra.ClaimsDevRingFactoringCountFiveEquations1.Cycles

open Polynomial Arche.Lessons.Next.N1Factoring.Count Arche.Lessons.Next.N1Factoring.Unity

private lemma sextic : Irreducible (X^6 + X^3 + 1 : (ZMod 2)[X]) := by
  apply ZMod.irreducible_of_dvd_cyclotomic_of_natDegree (n := 9) (by decide)
  · rw [show 9 = 3^(1+1) by rfl, cyclotomic_prime_pow_eq_geom_sum (by decide : Nat.Prime 3)]
    apply dvd_of_eq
    simp [Finset.sum_range_succ]
    ring
  · have d : (X^6 + X^3 + 1 : (ZMod 2)[X]).natDegree = 6 := by compute_degree!
    rw [d,eq_comm,orderOf_eq_iff (by decide : 0 < 6)]
    exact ⟨by decide,by intro m h k; interval_cases m <;> decide⟩

theorem cycles :
    (∀ (F : Type) [Field F] [Fintype F] (n : ℕ) [NeZero n] (h : (Fintype.card F).Coprime n),
      NoSquare (X ^ n - 1 : F[X]) ∧ (∀ i, times h i = Fintype.card F * i) ∧
      ∃ e : factors (X ^ n - 1 : F[X]) ≃ Orbits h,
        ∀ g, g.val.natDegree = (elements (e g)).ncard) ∧
    (X^7 - 1 : (ZMod 2)[X]) = (X+1)*(X^3+X+1)*(X^3+X^2+1) ∧
    (X^9 - 1 : (ZMod 2)[X]) = (X+1)*(X^2+X+1)*(X^6+X^3+1) ∧
    Irreducible (X+1 : (ZMod 2)[X]) ∧ Irreducible (X^3+X+1 : (ZMod 2)[X]) ∧
    Irreducible (X^3+X^2+1 : (ZMod 2)[X]) ∧ Irreducible (X^2+X+1 : (ZMod 2)[X]) ∧
    Irreducible (X^6+X^3+1 : (ZMod 2)[X]) := by
  refine ⟨fun F _ _ n _ h => ⟨noSquare h,times_apply h,(rootsOfUnity.1 F n h).2.2.1⟩,
    seven_factors, ?_, irreducible_of_degree_eq_one (by compute_degree!), cubic', cubic,
    quadratic, sextic⟩
  linear_combination (-((X^2+X)*(X^6+X^3+1)+X^6+X^3+1)) * two_zero

end Arche.Lessons.Astra.ClaimsDevRingFactoringCountFiveEquations1.Cycles
