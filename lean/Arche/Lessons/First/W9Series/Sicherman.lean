import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.Prime
import Arche.Lessons.First.W9Series.Operations

/-! Sicherman's dice: the polynomial of two dice and its factors. A die is a map from its six
faces to the whole numbers; the numbers it carries are the multiset of its values. -/

namespace Arche.Lessons.First.W9Series.Sicherman

open Finset Polynomial
open Arche.Lessons.First.W9Series.Operations (IsClass gf pairs number)

/-- The numbers on the faces of a die, in no order, with repetitions. -/
def faces (a : Fin 6 → ℕ) : Multiset ℕ := univ.val.map a

/-- The number of pairs of faces with the sum `s`. -/
def rolls (a b : Fin 6 → ℕ) (s : ℕ) : ℕ := #{p : Fin 6 × Fin 6 | a p.1 + b p.2 = s}

/-- The ordinary die. -/
def ordinary : Fin 6 → ℕ := ![1, 2, 3, 4, 5, 6]

/-- The polynomial of a die: the sum of `X^z` over the numbers on its faces. -/
noncomputable def P (a : Fin 6 → ℕ) : ℤ[X] := ∑ i, X ^ a i

lemma coeff_P (a : Fin 6 → ℕ) (n : ℕ) : (P a).coeff n = (#{i | a i = n} : ℤ) := by
  simp [P, coeff_X_pow, Finset.sum_boole, eq_comm]

/-- The polynomial determines the numbers on the faces. -/
lemma faces_eq {a b : Fin 6 → ℕ} (h : P a = P b) : faces a = faces b := by
  ext n
  have e := congrArg (fun p : ℤ[X] => p.coeff n) h
  simp only [coeff_P, Nat.cast_inj] at e
  have c (a : Fin 6 → ℕ) : (faces a).count n = #{i | a i = n} := by
    rw [faces, Multiset.count_map, Finset.card_def, Finset.filter_val]
    simp only [eq_comm]
  rw [c, c, e]

lemma P_eq {a b : Fin 6 → ℕ} (h : faces a = faces b) : P a = P b := by
  have e (a : Fin 6 → ℕ) : P a = ((faces a).map fun z => (X : ℤ[X]) ^ z).sum := by
    simp [P, faces, Finset.sum]
  rw [e, e, h]

lemma die_class (a : Fin 6 → ℕ) : IsClass a := fun _ => inferInstance

/-- The polynomial of a die is the generating function of its faces. -/
lemma gf_die (a : Fin 6 → ℕ) : gf a = (P a : PowerSeries ℤ) := by
  ext n
  rw [Polynomial.coeff_coe, coeff_P, gf, PowerSeries.coeff_mk, number, Nat.card_eq_fintype_card,
    Fintype.card_subtype]

/-- Step 1. The coefficient of `X^s` in the product counts the pairs with the sum `s`, by part (b)
of comb.genfun.operations. -/
lemma coeff_product (a b : Fin 6 → ℕ) (s : ℕ) : (P a * P b).coeff s = (rolls a b s : ℤ) := by
  have h := (pairs (die_class a) (die_class b)).2
  rw [gf_die, gf_die, ← Polynomial.coe_mul] at h
  rw [← Polynomial.coeff_coe, ← h, gf, PowerSeries.coeff_mk, number, Nat.card_eq_fintype_card,
    Fintype.card_subtype, rolls]

/-- Step 1. The property of two dice as an equation between polynomials. -/
lemma translate (a b : Fin 6 → ℕ) :
    (∀ s, rolls a b s = rolls ordinary ordinary s) ↔ P a * P b = P ordinary ^ 2 := by
  rw [sq]
  constructor
  · intro h
    ext s
    rw [coeff_product, coeff_product, h]
  · intro h s
    have e := congrArg (fun p : ℤ[X] => p.coeff s) h
    simpa only [coeff_product, Nat.cast_inj] using e

lemma P_ordinary : P ordinary = X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6 := by
  simp [P, ordinary, Fin.sum_univ_succ]; ring

/-- Step 2. The factorisation, by way of `(1 + X + X²)(1 + X³)`. -/
lemma factored : P ordinary = X * (1 + X) * (1 + X + X ^ 2) * (1 - X + X ^ 2) := by
  have h1 : (1 + X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 : ℤ[X]) = (1 + X + X ^ 2) * (1 + X ^ 3) := by
    ring
  have h2 : (1 + X ^ 3 : ℤ[X]) = (1 + X) * (1 - X + X ^ 2) := by ring
  calc P ordinary = X * (1 + X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5) := by rw [P_ordinary]; ring
    _ = _ := by rw [h1, h2]; ring

/-- Step 2. `X² + eX + 1` with `e = 1` or `e = -1` has no zero, since a zero would be `1` or `-1`;
its leading coefficient is `1`, so it is irreducible. -/
lemma quadratic (e : ℤ) (he : e = 1 ∨ e = -1) : Irreducible (X ^ 2 + C e * X + 1 : ℤ[X]) := by
  have deg : (X ^ 2 + C e * X + 1 : ℤ[X]).natDegree = 2 := by compute_degree!
  have mon : (X ^ 2 + C e * X + 1 : ℤ[X]).Monic := by monicity!
  rw [mon.irreducible_iff_roots_eq_zero_of_degree_le_three deg.ge (by omega),
    Multiset.eq_zero_iff_forall_notMem]
  intro z hz
  have h : z ^ 2 + e * z + 1 = 0 := by simpa using (mem_roots'.mp hz).2
  have unit : IsUnit z := .of_mul_eq_one (-(z + e)) (by linear_combination -h)
  rcases Int.isUnit_iff.mp unit with rfl | rfl <;> rcases he with rfl | rfl <;> norm_num at h

/-- Step 2. The four factors are irreducible in `ℤ[X]`. -/
lemma irreducible_factors : Irreducible (X : ℤ[X]) ∧ Irreducible (1 + X : ℤ[X]) ∧
    Irreducible (1 + X + X ^ 2 : ℤ[X]) ∧ Irreducible (1 - X + X ^ 2 : ℤ[X]) := by
  refine ⟨irreducible_X, ?_, ?_, ?_⟩
  · have := (prime_X_sub_C (-1 : ℤ)).irreducible
    rwa [show (X - C (-1) : ℤ[X]) = 1 + X by simp [add_comm]] at this
  · have := quadratic 1 (Or.inl rfl)
    rwa [show (X ^ 2 + C 1 * X + 1 : ℤ[X]) = 1 + X + X ^ 2 by simp; ring] at this
  · have := quadratic (-1) (Or.inr rfl)
    rwa [show (X ^ 2 + C (-1) * X + 1 : ℤ[X]) = 1 - X + X ^ 2 by simp; ring] at this

/-- Step 3. `A` is divisible by `X`, since every number on the die is at least `1`. -/
lemma eval_zero {a : Fin 6 → ℕ} (ha : ∀ i, 1 ≤ a i) : (P a).eval 0 = 0 := by
  rw [P, eval_finsetSum]
  refine sum_eq_zero fun i _ => ?_
  rw [eval_pow, eval_X, zero_pow (by have := ha i; omega)]

/-- Step 3. `A(1)` is the number of faces. -/
lemma eval_one (a : Fin 6 → ℕ) : (P a).eval 1 = 6 := by
  simp [P, eval_finsetSum]

/-- Step 3. A divisor with value `0` at `0` and value `6` at `1` contains `X`, `1 + X` and
`1 + X + X²`. -/
lemma exponents {A u : ℤ[X]} {i j k l : ℕ} (hu : IsUnit u) (hj : j ≤ 2) (hk : k ≤ 2)
    (h : A = u * (1 - X + X ^ 2) ^ l * (1 + X + X ^ 2) ^ k * (1 + X) ^ j * X ^ i)
    (h0 : A.eval 0 = 0) (h1 : A.eval 1 = 6) : 1 ≤ i ∧ j = 1 ∧ k = 1 ∧ u = 1 := by
  obtain ⟨r, hr, rfl⟩ := Polynomial.isUnit_iff.mp hu
  have r1 := Int.isUnit_iff.mp hr
  refine ⟨?_, ?_⟩
  · by_contra hi
    obtain rfl : i = 0 := by omega
    simp [h] at h0
    subst h0
    simp at r1
  · have v : r * 3 ^ k * 2 ^ j = 6 := by
      rw [h] at h1
      norm_num at h1
      exact h1
    rcases r1 with rfl | rfl <;> interval_cases j <;> interval_cases k <;> simp_all

/-- Step 3. Unique factorisation: the factors of `(p₁p₂p₃p₄)²` are shared out between `A` and `B`,
up to a unit. -/
lemma split {R : Type*} [CommRing R] [IsDomain R] {p₁ p₂ p₃ p₄ A B : R} (h₁ : Prime p₁)
    (h₂ : Prime p₂) (h₃ : Prime p₃) (h₄ : Prime p₄)
    (h : A * B = 1 * p₄ ^ 2 * p₃ ^ 2 * p₂ ^ 2 * p₁ ^ 2) :
    ∃ (i i' j j' k k' l l' : ℕ) (u v : R), i + i' = 2 ∧ j + j' = 2 ∧ k + k' = 2 ∧ l + l' = 2 ∧
      1 = u * v ∧ A = u * p₄ ^ l * p₃ ^ k * p₂ ^ j * p₁ ^ i ∧
      B = v * p₄ ^ l' * p₃ ^ k' * p₂ ^ j' * p₁ ^ i' := by
  obtain ⟨i, i', A, B, hi, e₁, rfl, rfl⟩ := mul_eq_mul_prime_pow h₁ h
  obtain ⟨j, j', A, B, hj, e₂, rfl, rfl⟩ := mul_eq_mul_prime_pow h₂ e₁.symm
  obtain ⟨k, k', A, B, hk, e₃, rfl, rfl⟩ := mul_eq_mul_prime_pow h₃ e₂.symm
  obtain ⟨l, l', u, v, hl, e₄, rfl, rfl⟩ := mul_eq_mul_prime_pow h₄ e₃.symm
  exact ⟨i, i', j, j', k, k', l, l', u, v, hi, hj, hk, hl, e₄, rfl, rfl⟩

/-- Step 3. How the factors are shared out between the two dice. -/
lemma share {A B : ℤ[X]} (h : A * B = P ordinary ^ 2) (a0 : A.eval 0 = 0) (b0 : B.eval 0 = 0)
    (a1 : A.eval 1 = 6) (b1 : B.eval 1 = 6) : ∃ c d : ℕ, c + d = 2 ∧
      A = X * (1 + X) * (1 + X + X ^ 2) * (1 - X + X ^ 2) ^ c ∧
      B = X * (1 + X) * (1 + X + X ^ 2) * (1 - X + X ^ 2) ^ d := by
  obtain ⟨p1, p2, p3, p4⟩ := irreducible_factors
  have h' : A * B = 1 * (1 - X + X ^ 2) ^ 2 * (1 + X + X ^ 2) ^ 2 * (1 + X) ^ 2 * X ^ 2 := by
    rw [h, factored]; ring
  obtain ⟨i, i', j, j', k, k', l, l', u, v, hi, hj, hk, hl, e, eA, eB⟩ :=
    split p1.prime p2.prime p3.prime p4.prime h'
  have uu : IsUnit u := .of_mul_eq_one v e.symm
  have uv : IsUnit v := .of_mul_eq_one u ((mul_comm v u).trans e.symm)
  obtain ⟨i1, rfl, rfl, rfl⟩ := exponents uu (by omega) (by omega) eA a0 a1
  obtain ⟨i1', rfl, rfl, rfl⟩ := exponents uv (by omega) (by omega) eB b0 b1
  obtain rfl : i = 1 := by omega
  obtain rfl : i' = 1 := by omega
  exact ⟨l, l', hl, by rw [eA]; ring, by rw [eB]; ring⟩

/-- The two strange dice. -/
def small : Fin 6 → ℕ := ![1, 2, 2, 3, 3, 4]

/-- The two strange dice. -/
def large : Fin 6 → ℕ := ![1, 3, 4, 5, 6, 8]

/-- Step 4. The polynomials for `c = 0`. -/
lemma P_small : P small = X * (1 + X) * (1 + X + X ^ 2) * (1 - X + X ^ 2) ^ 0 := by
  simp [P, small, Fin.sum_univ_succ]; ring

lemma P_large : P large = X * (1 + X) * (1 + X + X ^ 2) * (1 - X + X ^ 2) ^ 2 := by
  simp [P, large, Fin.sum_univ_succ]; ring

lemma P_one : P ordinary = X * (1 + X) * (1 + X + X ^ 2) * (1 - X + X ^ 2) ^ 1 := by
  rw [factored, pow_one]

/-- comb.genfun.sicherman.proof. Two dice with whole numbers at least 1 give every sum as often as
two ordinary dice exactly if both are ordinary, or one carries 1,2,2,3,3,4 and the other
1,3,4,5,6,8. -/
theorem sicherman (a b : Fin 6 → ℕ) (ha : ∀ i, 1 ≤ a i) (hb : ∀ i, 1 ≤ b i) :
    (∀ s, rolls a b s = rolls ordinary ordinary s) ↔
      (faces a = {1, 2, 3, 4, 5, 6} ∧ faces b = {1, 2, 3, 4, 5, 6}) ∨
      (faces a = {1, 2, 2, 3, 3, 4} ∧ faces b = {1, 3, 4, 5, 6, 8}) ∨
      (faces a = {1, 3, 4, 5, 6, 8} ∧ faces b = {1, 2, 2, 3, 3, 4}) := by
  have fo : faces ordinary = {1, 2, 3, 4, 5, 6} := by decide
  have fs : faces small = {1, 2, 2, 3, 3, 4} := by decide
  have fl : faces large = {1, 3, 4, 5, 6, 8} := by decide
  rw [translate, ← fo, ← fs, ← fl]
  constructor
  · intro h
    obtain ⟨c, d, hc, eA, eB⟩ := share h (eval_zero ha) (eval_zero hb) (eval_one a) (eval_one b)
    have : c ≤ 2 := by omega
    interval_cases c
    · obtain rfl : d = 2 := by omega
      exact Or.inr (Or.inl ⟨faces_eq (eA.trans P_small.symm), faces_eq (eB.trans P_large.symm)⟩)
    · obtain rfl : d = 1 := by omega
      exact Or.inl ⟨faces_eq (eA.trans P_one.symm), faces_eq (eB.trans P_one.symm)⟩
    · obtain rfl : d = 0 := by omega
      exact Or.inr (Or.inr ⟨faces_eq (eA.trans P_large.symm), faces_eq (eB.trans P_small.symm)⟩)
  · rintro (⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩) <;> rw [P_eq h, P_eq h']
    · ring
    · rw [P_small, P_large, factored]; ring
    · rw [P_small, P_large, factored]; ring

end Arche.Lessons.First.W9Series.Sicherman
