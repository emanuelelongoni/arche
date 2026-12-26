import Arche.Lessons.Next.N3Finite.Digits
import Arche.Lessons.Next.N3Finite.OrbitPolynomial
import Arche.Lessons.Next.N3Finite.DivisorsInside

/-! A field with 64 elements, read from the words of six binary digits. -/

namespace Arche.Lessons.Next.N3Finite.Words

open Digits (Word num elt rot)
open OrbitPolynomial (IsPeriod orbit orbitPoly rootsIn)

/-- The word `k₅k₄k₃k₂k₁k₀`, written with the first digit at the front. -/
def word (k₅ k₄ k₃ k₂ k₁ k₀ : Fin 2) : Word 6 2 := ![k₀, k₁, k₂, k₃, k₄, k₅]

/-- The words of the subfield with `4` elements: a block of two digits, written three times. -/
def words4 : Finset (Word 6 2) :=
  {word 0 0 0 0 0 0, word 0 1 0 1 0 1, word 1 0 1 0 1 0, word 1 1 1 1 1 1}

/-- The words of the subfield with `8` elements: a block of three digits, written twice. -/
def words8 : Finset (Word 6 2) :=
  {word 0 0 0 0 0 0, word 0 0 1 0 0 1, word 0 1 0 0 1 0, word 0 1 1 0 1 1,
    word 1 0 0 1 0 0, word 1 0 1 1 0 1, word 1 1 0 1 1 0, word 1 1 1 1 1 1}

lemma fixed2 : ∀ w : Word 6 2, rot^[2] w = w ↔ w ∈ words4 := by decide +kernel
lemma fixed3 : ∀ w : Word 6 2, rot^[3] w = w ↔ w ∈ words8 := by decide +kernel

/-- The number of different rotations of a word. -/
def rotations (w : Word 6 2) : ℕ := (Finset.univ.image fun i : Fin 6 => rot^[i] w).card

/-- The number of different rotations is the least `d ≥ 1` such that `d` rotations do not change the
word. -/
lemma rotations_least : ∀ w : Word 6 2, (1 ≤ rotations w ∧ rotations w ≤ 6) ∧
    rot^[rotations w] w = w ∧ ∀ d : Fin 6, 1 ≤ (d : ℕ) → rot^[d] w = w → rotations w ≤ d := by
  decide +kernel

variable {K : Type*} [Field K] [Finite K] (hK : Nat.card K = 64) (a : Kˣ)
  (ha : ∀ y : Kˣ, y ∈ Subgroup.zpowers a)

include hK ha

/-- Squaring `d` times rotates the word by `d` places. -/
lemma square_iterate (w : Word 6 2) (d : ℕ) : elt a w ^ 2 ^ d = elt a (rot^[d] w) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, pow_mul, ih, Function.iterate_succ_apply']
    exact Digits.power (n := 6) (q := 2) (by rw [hK]; norm_num) a ha _

lemma return_iff (w : Word 6 2) (d : ℕ) : elt a w ^ 2 ^ d = elt a w ↔ rot^[d] w = w := by
  rw [square_iterate hK a ha]
  exact (Digits.bijective (n := 6) (q := 2) (by rw [hK]; norm_num) a ha).1.eq_iff

/-- Step 1. An element lies in the subfield with `2^d` elements exactly if its word does not change
under the rotation by `d` places. -/
lemma mem_subfield {S : Subfield K} {d : ℕ} (hS : Nat.card S = 2 ^ d) (w : Word 6 2) :
    elt a w ∈ S ↔ rot^[d] w = w := by
  have h := (DivisorsInside.eq_solutions (n := 6) Nat.prime_two (by rw [hK]; norm_num) hS).2.2
  rw [← return_iff hK a ha, ← SetLike.mem_coe, h]
  rfl

/-- The least `d` with `x^(2^d) = x` is the number of different rotations of the word. -/
lemma period (w : Word 6 2) : IsPeriod 2 (elt a w) (rotations w) := by
  obtain ⟨⟨h1, h6⟩, h2, h3⟩ := rotations_least w
  refine ⟨⟨h1, (return_iff hK a ha w _).mpr h2⟩, fun d hd => ?_⟩
  by_cases h : d < 6
  · exact h3 ⟨d, h⟩ hd.1 ((return_iff hK a ha w d).mp hd.2)
  · omega

variable {F : Type*} [Field F] [Algebra F K] (hF : Nat.card F = 2)
include hF

omit [Finite K] hK ha [Field F] in
lemma finite_base : Finite F := Nat.finite_of_card_ne_zero (by rw [hF]; norm_num)

/-- Step 2. The degree of the minimal polynomial is the number of different rotations. -/
lemma degree (w : Word 6 2) : (minpoly F (elt a w)).natDegree = rotations w := by
  have := finite_base hF
  rw [← Polynomial.natDegree_map (algebraMap F K),
    OrbitPolynomial.minpoly_eq hF (period hK a ha w), OrbitPolynomial.orbitPoly_natDegree]

omit ha in
/-- Two elements have the same minimal polynomial exactly if they lie in one orbit under
squaring. -/
lemma same_minpoly (x y : K) : minpoly F y = minpoly F x ↔ y ∈ orbit 2 x := by
  have := finite_base hF
  have int (z : K) : IsIntegral F z := .of_finite F z
  obtain ⟨d, hd⟩ := OrbitPolynomial.exists_period (q := 2) (n := 6) (by rw [hK]; norm_num) x
  have roots := OrbitPolynomial.rootsIn_eq hF (minpoly.monic (int x)) (minpoly.irreducible (int x))
    hd (minpoly.aeval F x)
  rw [← roots]
  constructor
  · intro h
    show Polynomial.aeval y (minpoly F x) = 0
    rw [← h]; exact minpoly.aeval F y
  · intro h
    exact (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible (int x)) h
      (minpoly.monic (int x))).symm

omit hF [Finite K] in
lemma order : orderOf a = 63 := by
  rw [Digits.order (n := 6) (q := 2) (by rw [hK]; norm_num) a ha]
  norm_num

/-- Step 3. The powers with the minimal polynomial of `a^11`. -/
lemma same_as_eleven (j : ℕ) : minpoly F ((a : K) ^ j) = minpoly F ((a : K) ^ 11) ↔
    j % 63 ∈ ({11, 22, 44, 25, 50, 37} : Finset ℕ) := by
  rw [same_minpoly hK hF]
  have eq (i j : ℕ) : (a : K) ^ i = (a : K) ^ j ↔ i % 63 = j % 63 := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, Units.val_inj, pow_inj_mod,
      order hK a ha]
  have orb : (a : K) ^ j ∈ orbit 2 ((a : K) ^ 11) ↔ ∃ i, 11 * 2 ^ i % 63 = j % 63 :=
    exists_congr fun i => by
      show ((a : K) ^ 11) ^ 2 ^ i = _ ↔ _
      rw [← pow_mul]; exact eq _ _
  rw [orb]
  constructor
  · rintro ⟨i, hi⟩
    -- six squarings lead back, so `i < 6` is enough
    have r : 11 * 2 ^ i % 63 = 11 * 2 ^ (i % 6) % 63 := by
      conv_lhs => rw [← Nat.div_add_mod i 6, pow_add, pow_mul]
      have one : (2 ^ 6) ^ (i / 6) ≡ 1 [MOD 63] := by
        simpa using (show 2 ^ 6 ≡ 1 [MOD 63] by decide).pow (i / 6)
      have t := (one.mul_right (2 ^ (i % 6))).mul_left 11
      rwa [one_mul] at t
    rw [← hi, r]
    have small : i % 6 < 6 := Nat.mod_lt _ (by norm_num)
    generalize i % 6 = t at small
    interval_cases t <;> decide
  · intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h | h | h | h
    exacts [⟨0, by rw [h]; decide⟩, ⟨1, by rw [h]; decide⟩, ⟨2, by rw [h]; decide⟩,
      ⟨3, by rw [h]; decide⟩, ⟨4, by rw [h]; decide⟩, ⟨5, by rw [h]; decide⟩]

omit hF ha hK [Finite K] in
/-- The words of the four powers in (b), and of the six powers in (c). -/
lemma power_words :
    elt a (word 0 0 1 0 0 1) = (a : K) ^ 9 ∧ elt a (word 0 0 1 0 1 1) = (a : K) ^ 11 ∧
    elt a (word 0 1 0 1 0 1) = (a : K) ^ 21 ∧ elt a (word 0 1 1 0 1 1) = (a : K) ^ 27 := by
  have e (w : Word 6 2) (k : ℕ) (h : (¬ ∀ i, (w i : ℕ) = 0) ∧ num w = k) :
      elt a w = (a : K) ^ k := by
    rw [elt, ite_eq_right h.1, h.2]
  exact ⟨e _ _ (by decide +kernel), e _ _ (by decide +kernel), e _ _ (by decide +kernel),
    e _ _ (by decide +kernel)⟩

/-- Certifies `x.fld.power.words.solution`. The field `K` has `64` elements, `a` generates `Kˣ`, and
`F` is the field with `2` elements inside `K`. The element of a word is `elt a w`, as in
`fld.power.digits`. -/
theorem main :
    -- (a), with the existence of the two subfields
    ((∃ S : Subfield K, Nat.card S = 4) ∧ (∃ S : Subfield K, Nat.card S = 8) ∧
      (∀ S : Subfield K, Nat.card S = 4 → ∀ w : Word 6 2, elt a w ∈ S ↔
        w ∈ ({word 0 0 0 0 0 0, word 0 1 0 1 0 1, word 1 0 1 0 1 0, word 1 1 1 1 1 1} :
          Finset (Word 6 2))) ∧
      ∀ S : Subfield K, Nat.card S = 8 → ∀ w : Word 6 2, elt a w ∈ S ↔
        w ∈ ({word 0 0 0 0 0 0, word 0 0 1 0 0 1, word 0 1 0 0 1 0, word 0 1 1 0 1 1,
          word 1 0 0 1 0 0, word 1 0 1 1 0 1, word 1 1 0 1 1 0, word 1 1 1 1 1 1} :
          Finset (Word 6 2))) ∧
    -- (b)
    ((minpoly F ((a : K) ^ 9)).natDegree = 3 ∧ (minpoly F ((a : K) ^ 11)).natDegree = 6 ∧
      (minpoly F ((a : K) ^ 21)).natDegree = 2 ∧ (minpoly F ((a : K) ^ 27)).natDegree = 3) ∧
    -- (c)
    ∀ j : ℕ, minpoly F ((a : K) ^ j) = minpoly F ((a : K) ^ 11) ↔
      j % 63 ∈ ({11, 22, 44, 25, 50, 37} : Finset ℕ) := by
  have hK' : Nat.card K = 2 ^ 6 := by rw [hK]; norm_num
  refine ⟨⟨?_, ?_, fun S hS w => ?_, fun S hS w => ?_⟩, ?_, same_as_eleven hK a ha hF⟩
  · obtain ⟨S, -, hS⟩ := DivisorsInside.step2 Nat.prime_two hK' (d := 2) (by norm_num) (by norm_num)
    exact ⟨S, hS⟩
  · obtain ⟨S, -, hS⟩ := DivisorsInside.step2 Nat.prime_two hK' (d := 3) (by norm_num) (by norm_num)
    exact ⟨S, hS⟩
  · exact (mem_subfield hK a ha (d := 2) hS w).trans (fixed2 w)
  · exact (mem_subfield hK a ha (d := 3) hS w).trans (fixed3 w)
  · obtain ⟨h1, h2, h3, h4⟩ := power_words a
    rw [← h1, ← h2, ← h3, ← h4]
    simp only [degree hK a ha hF]
    decide +kernel

end Arche.Lessons.Next.N3Finite.Words
