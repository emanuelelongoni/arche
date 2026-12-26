import Arche.Lessons.ArithmeticFunctions.IrreducibleCount
import Arche.Lessons.Next.N3Finite.OrbitPolynomial
import Mathlib.FieldTheory.Finite.Extension

/-! What several files on finite fields use: an extension with `(#k) ^ n` elements, the numbers `N_d`
of monic irreducible polynomials, and the minimal polynomial of an element in terms of its orbit. -/

namespace Arche.Lessons.Next.N3Finite.SharedC

open Polynomial Finset OrbitPolynomial

/-- `fld.power.one-field`, in the form in which it is cited: a finite field `k` lies in a field with
`(#k) ^ n` elements. -/
lemma exists_extension (k : Type*) [Field k] [Finite k] {n : ℕ} (hn : n ≠ 0) :
    ∃ (K : Type) (_ : Field K) (_ : Finite K) (_ : Algebra k K), Nat.card K = Nat.card k ^ n := by
  obtain ⟨p, hp⟩ := CharP.exists k
  have : Fact p.Prime := ⟨CharP.char_is_prime k p⟩
  have : NeZero n := ⟨hn⟩
  exact ⟨FiniteField.Extension k p n, inferInstance, inferInstance, inferInstance,
    FiniteField.natCard_extension k p n⟩

/-- `N_d`: the number of monic irreducible polynomials of degree `d` in `F[X]`. -/
noncomputable def numIrr (F : Type*) [Field F] (d : ℕ) : ℕ :=
  Nat.card {P : F[X] // P.Monic ∧ Irreducible P ∧ P.natDegree = d}

section
variable (F : Type*) [Field F]

/-- The counted polynomials are the finite set of `IrreducibleCount`. -/
lemma numIrr_eq [Fintype F] (d : ℕ) :
    numIrr F d = (ArithmeticFunctions.IrreducibleCount.I F d).card := by
  rw [numIrr, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun P => ?_)
  rw [ArithmeticFunctions.IrreducibleCount.memI]
  tauto

variable [Finite F]

/-- The monic irreducible polynomials of degree `d` form a finite set. -/
lemma exists_finset (d : ℕ) : ∃ s : Finset F[X],
    (∀ P, P ∈ s ↔ P.Monic ∧ Irreducible P ∧ P.natDegree = d) ∧ s.card = numIrr F d := by
  have := Fintype.ofFinite F
  refine ⟨ArithmeticFunctions.IrreducibleCount.I F d, fun P => ?_, (numIrr_eq F d).symm⟩
  rw [ArithmeticFunctions.IrreducibleCount.memI]
  tauto

/-- `nt.functions.irreducible-count` (a): `∑_{d ∣ n} d N_d = q ^ n`. -/
lemma count {n : ℕ} (hn : 0 < n) : ∑ d ∈ n.divisors, d * numIrr F d = Nat.card F ^ n := by
  have := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card, ← ArithmeticFunctions.IrreducibleCount.divisorCount F n hn]
  exact Finset.sum_congr rfl fun d _ => by
    rw [numIrr_eq]; rfl

end

section
variable {F K : Type*} [Field F] [Finite F] [Field K] [Finite K] [Algebra F K] {q n : ℕ}

/-- `x` and `y` have one orbit under the `q`-th power exactly if they have one minimal polynomial
over `F`. -/
lemma minpoly_eq_iff (hF : Nat.card F = q) (hK : Nat.card K = q ^ n) (x y : K) :
    minpoly F x = minpoly F y ↔ ∃ i : ℕ, y = x ^ q ^ i := by
  obtain ⟨d, hd⟩ := exists_period hK x
  have int : IsIntegral F x := .of_finite F x
  constructor
  · intro h
    have hy : y ∈ rootsIn K (minpoly F x) := by
      change aeval y (minpoly F x) = 0
      rw [h, minpoly.aeval]
    rw [rootsIn_eq hF (minpoly.monic int) (minpoly.irreducible int) hd (minpoly.aeval F x)] at hy
    obtain ⟨i, hi⟩ := hy
    exact ⟨i, hi.symm⟩
  · rintro ⟨i, rfl⟩
    exact minpoly.eq_of_irreducible_of_monic (minpoly.irreducible int)
      (root_orbit hF (minpoly.aeval F x) i) (minpoly.monic int)

omit [Finite K] in
/-- The least `d ≥ 1` with `x ^ (q ^ d) = x` is the degree of the minimal polynomial. -/
lemma period_degree (hF : Nat.card F = q) {x : K} {d : ℕ} (hd : IsPeriod q x d) :
    (minpoly F x).natDegree = d := by
  rw [← natDegree_map (algebraMap F K), minpoly_eq hF hd, orbitPoly_natDegree]

lemma isPeriod_degree (hF : Nat.card F = q) (hK : Nat.card K = q ^ n) (x : K) :
    IsPeriod q x (minpoly F x).natDegree := by
  obtain ⟨d, hd⟩ := exists_period hK x
  rwa [period_degree hF hd]

lemma degree_dvd (hF : Nat.card F = q) (hK : Nat.card K = q ^ n) (x : K) :
    (minpoly F x).natDegree ∣ n :=
  period_dvd (isPeriod_degree hF hK x) (full_return hK x)

omit [Finite K] in
/-- Two members of one orbit are equal exactly if their places agree modulo the period. -/
lemma orbit_modEq (hF : Nat.card F = q) {x : K} {d : ℕ} (hd : IsPeriod q x d) (a b : ℕ) :
    x ^ q ^ a = x ^ q ^ b ↔ a ≡ b [MOD d] := by
  have key : ∀ a b, a ≤ b → (x ^ q ^ a = x ^ q ^ b ↔ a ≡ b [MOD d]) := by
    intro a b h
    rw [Nat.modEq_iff_dvd' h]
    have e : x ^ q ^ b = (x ^ q ^ (b - a)) ^ q ^ a := by rw [← pow_step, Nat.sub_add_cancel h]
    constructor
    · intro g
      rw [e] at g
      exact period_dvd hd (pow_injective (F := F) hF a g).symm
    · intro g
      rw [e, return_dvd hd.1.2 g]
  rcases le_total a b with h | h
  · exact key a b h
  · rw [eq_comm, key b a h]
    exact ⟨Nat.ModEq.symm, Nat.ModEq.symm⟩

end
end Arche.Lessons.Next.N3Finite.SharedC
