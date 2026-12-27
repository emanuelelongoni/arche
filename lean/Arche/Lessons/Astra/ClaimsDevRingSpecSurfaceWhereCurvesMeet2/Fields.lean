import Arche.Lessons.MissingAlgebra.Primary.EgIntegerPolynomials

namespace Arche.Lessons.Astra.ClaimsDevRingSpecSurfaceWhereCurvesMeet2.Fields

open Polynomial Arche.Lessons.MissingAlgebra.Primary.IntegerPolynomials
open Arche.Lessons.MissingAlgebra.Primary.EgIntegerPolynomials

def FieldSize (p : ℕ) (f : ℤ[X]) (n : ℕ) : Prop :=
  IsField (ℤ[X] ⧸ Ideal.span {C (p : ℤ), f}) ∧
    Nat.card (ℤ[X] ⧸ Ideal.span {C (p : ℤ), f}) = n

private theorem size {p d n : ℕ} (hp : p.Prime) {f : ℤ[X]} (hm : f.Monic)
    (hd : f.natDegree = d) (hn : p ^ d = n) (hi : Irreducible (red p f)) :
    FieldSize p f n := by
  obtain ⟨hf,hc⟩ := quotient_card hp hm hi
  exact ⟨hf, hc.trans (by rw [hd,hn])⟩

private theorem binary (d : ℕ) (hd : 2 ≤ d) (hu : d ≤ 3)
    (h : ∀ a : ZMod 2, a ^ d + a + 1 ≠ 0) :
    Irreducible (red 2 (X ^ d + X + 1)) := by
  have e : red 2 (X ^ d + X + 1) = X ^ d + X + 1 := by simp
  rw [e]
  have deg : (X ^ d + X + 1 : (ZMod 2)[X]).natDegree = d := by
    interval_cases d <;> compute_degree!
  rw [irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)]
  refine Multiset.eq_zero_of_forall_notMem fun a ha => h a ?_
  simpa using (mem_roots'.1 ha).2

theorem field_of_a_point :
    FieldSize 5 X 5 ∧ FieldSize 3 (X^2 + 1) 9 ∧
    FieldSize 2 (X^2 + X + 1) 4 ∧ FieldSize 2 (X^3 + X + 1) 8 := by
  refine ⟨size Nat.prime_five monic_X natDegree_X rfl ?_,
    size Nat.prime_three F_monic F_natDegree rfl ?_,
    size (d := 2) Nat.prime_two (by monicity!) (by compute_degree!) rfl
      (binary 2 le_rfl (by decide) (by decide)),
    size (d := 3) Nat.prime_two (by monicity!) (by compute_degree!) rfl
      (binary 3 (by decide) le_rfl (by decide))⟩
  · let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    simpa using irreducible_linear 5 0
  · let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have e : red 3 F = X^2 + 1 := by simp
    rw [e]
    exact irreducible_sq no_root

end Arche.Lessons.Astra.ClaimsDevRingSpecSurfaceWhereCurvesMeet2.Fields
