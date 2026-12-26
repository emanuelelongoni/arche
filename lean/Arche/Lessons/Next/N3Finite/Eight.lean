import Arche.Lessons.Next.N3Finite.NormalEight
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.AdjoinRoot

/-! The field with eight elements. Squaring rotates three binary digits in two ways: the digits of
the exponent of a generator, and the coordinates in the basis `b, b², b⁴`. -/

namespace Arche.Lessons.Next.N3Finite.Eight
open Module Polynomial IntermediateField
open Arche.Lessons.Next.N3Finite.NormalEight (two_zero)

section Words

/-- A word `c₂c₁c₀` of three binary digits. -/
abbrev Word := Fin 2 × Fin 2 × Fin 2

/-- The digits move one place to the left, and the first one goes to the end. -/
def rot (w : Word) : Word := (w.2.1, w.2.2, w.1)

/-- The number with the binary digits `c₂c₁c₀`. -/
def number (w : Word) : ℕ := 4 * w.1 + 2 * w.2.1 + w.2.2

/-- The colourings of three beads that arise from `w` by rotations. -/
def necklace (w : Word) : Finset Word := {w, rot w, rot (rot w)}

/-- There are exactly four necklaces with three beads in two colours. -/
lemma necklaces : (∀ w, rot (rot (rot w)) = w) ∧
    Finset.univ.image necklace = {{(0, 0, 1), (0, 1, 0), (1, 0, 0)},
      {(0, 1, 1), (1, 1, 0), (1, 0, 1)}, {(1, 1, 1)}, {(0, 0, 0)}} ∧
    (Finset.univ.image necklace).card = 4 := by decide

end Words

variable {K : Type*} [Field K]

/-- The element of the word: `0` for `000`, and `a^k` for the number `k` otherwise. -/
def value (a : K) (w : Word) : K := if w = (0, 0, 0) then 0 else a ^ number w

/-- The combination `c₀ b + c₁ b² + c₂ b⁴` of the word `c₂c₁c₀`. -/
def combine [Algebra (ZMod 2) K] (b : K) (c₂ c₁ c₀ : ZMod 2) : K :=
  c₀ • b + c₁ • b ^ 2 + c₂ • b ^ 4

variable [Algebra (ZMod 2) K] {a : K}

/-- The other powers of `a`. -/
lemma powers (ha : a ^ 3 = a + 1) : a ^ 4 = a ^ 2 + a ∧ a ^ 5 = a ^ 2 + a + 1 ∧
    a ^ 6 = a ^ 2 + 1 ∧ a ^ 7 = 1 := by
  have h2 := two_zero K
  have h4 : a ^ 4 = a ^ 2 + a := by linear_combination a * ha
  have h5 : a ^ 5 = a ^ 2 + a + 1 := by linear_combination a * h4 + ha
  have h6 : a ^ 6 = a ^ 2 + 1 := by linear_combination a * h5 + ha + a * h2
  exact ⟨h4, h5, h6, by linear_combination a * h6 + ha + a * h2⟩

omit [Algebra (ZMod 2) K] in
lemma ne_zero (ha : a ^ 3 = a + 1) : a ≠ 0 := by
  rintro rfl
  exact one_ne_zero (by linear_combination -ha : (1 : K) = 0)

omit [Algebra (ZMod 2) K] in
lemma ne_one (ha : a ^ 3 = a + 1) : a ≠ 1 := by
  rintro rfl
  exact one_ne_zero (by linear_combination -ha : (1 : K) = 0)

/-- `a` has the order `7`, because `7` is a prime. -/
lemma order (ha : a ^ 3 = a + 1) : orderOf a = 7 := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  exact orderOf_eq_prime (powers ha).2.2.2 (ne_one ha)

/-- Equal powers of `a` have exponents that are equal modulo `7`. -/
lemma exponents (ha : a ^ 3 = a + 1) {i j : ℕ} (h : a ^ i = a ^ j) : i % 7 = j % 7 := by
  let u := Units.mk0 a (ne_zero ha)
  have hu : orderOf u = 7 := by rw [← order ha, ← orderOf_units]; rfl
  have e : u ^ i = u ^ j := Units.ext (by simpa [u] using h)
  rw [← hu]
  exact pow_inj_mod.mp e

lemma irreducible_cubic : Irreducible (X ^ 3 + X + 1 : (ZMod 2)[X]) := by
  have deg : (X ^ 3 + X + 1 : (ZMod 2)[X]).natDegree = 3 := by compute_degree!
  refine irreducible_of_degree_le_three_of_not_isRoot (by rw [deg]; decide) fun x => ?_
  simp only [IsRoot, eval_add, eval_pow, eval_X, eval_one]
  revert x; decide

/-- `K = 𝔽₂(a)` has degree `3`. -/
lemma degree (ha : a ^ 3 = a + 1) (gen : (ZMod 2)⟮a⟯ = ⊤) : finrank (ZMod 2) K = 3 := by
  have root : aeval a (X ^ 3 + X + 1 : (ZMod 2)[X]) = 0 := by
    simp only [map_add, map_pow, aeval_X, map_one]
    linear_combination ha + (a + 1) * two_zero K
  have monic : (X ^ 3 + X + 1 : (ZMod 2)[X]).Monic := by monicity!
  have integral : IsIntegral (ZMod 2) a := ⟨_, monic, by rwa [aeval_def] at root⟩
  rw [← finrank_top', ← gen, adjoin.finrank integral,
    ← minpoly.eq_of_irreducible_of_monic irreducible_cubic root monic]
  compute_degree!

lemma card (ha : a ^ 3 = a + 1) (gen : (ZMod 2)⟮a⟯ = ⊤) : Nat.card K = 8 := by
  have dim := degree ha gen
  have : FiniteDimensional (ZMod 2) K := FiniteDimensional.of_finrank_pos (by omega)
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), dim, Nat.card_zmod]; norm_num

/-- Every nonzero element is one of the seven powers. -/
lemma generates (ha : a ^ 3 = a + 1) (hK : Nat.card K = 8) (x : K) (hx : x ≠ 0) :
    ∃ k, 1 ≤ k ∧ k ≤ 7 ∧ x = a ^ k := by
  classical
  have : Finite K := Nat.finite_of_card_ne_zero (by omega)
  have := Fintype.ofFinite K
  have inj : Set.InjOn (fun k => a ^ k) (Finset.Icc 1 7 : Finset ℕ) := by
    intro i hi j hj h
    simp only [Finset.coe_Icc, Set.mem_Icc] at hi hj
    have m := exponents ha h
    omega
  have sub : (Finset.Icc 1 7).image (fun k => a ^ k) ⊆ Finset.univ.erase (0 : K) := by
    intro y hy
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_erase.mpr ⟨pow_ne_zero _ (ne_zero ha), Finset.mem_univ _⟩
  have eq := Finset.eq_of_subset_of_card_le sub (by
    rw [Finset.card_image_of_injOn inj, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, ← Nat.card_eq_fintype_card, hK]; decide)
  have mem : x ∈ (Finset.Icc 1 7).image fun k => a ^ k :=
    eq ▸ Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp mem
  exact ⟨k, (Finset.mem_Icc.mp hk).1, (Finset.mem_Icc.mp hk).2, rfl⟩

/-- Squaring rotates the word of the exponent. -/
lemma square_value (ha : a ^ 3 = a + 1) (w : Word) : value a w ^ 2 = value a (rot w) := by
  have h7 := (powers ha).2.2.2
  obtain ⟨c₂, c₁, c₀⟩ := w
  fin_cases c₂ <;> fin_cases c₁ <;> fin_cases c₀ <;>
    simp only [value, rot, number, Prod.mk.injEq] <;> norm_num <;>
    first
    | ring1
    | linear_combination a * h7
    | linear_combination a ^ 3 * h7
    | linear_combination a ^ 5 * h7
    | linear_combination (a ^ 7 + 0) * h7

/-- The words correspond to the elements of the field. -/
lemma value_bijective (ha : a ^ 3 = a + 1) (hK : Nat.card K = 8) :
    Function.Bijective (value a) := by
  have : Finite K := Nat.finite_of_card_ne_zero (by omega)
  refine (Nat.bijective_iff_surjective_and_card _).mpr ⟨fun x => ?_, by
    rw [hK, Nat.card_eq_fintype_card]; rfl⟩
  by_cases hx : x = 0
  · exact ⟨(0, 0, 0), by simp [value, hx]⟩
  obtain ⟨k, h1, h7, rfl⟩ := generates ha hK x hx
  interval_cases k
  · exact ⟨(0, 0, 1), rfl⟩
  · exact ⟨(0, 1, 0), rfl⟩
  · exact ⟨(0, 1, 1), rfl⟩
  · exact ⟨(1, 0, 0), rfl⟩
  · exact ⟨(1, 0, 1), rfl⟩
  · exact ⟨(1, 1, 0), rfl⟩
  · exact ⟨(1, 1, 1), rfl⟩

/-- The roots of the four polynomials. -/
lemma roots (ha : a ^ 3 = a + 1) (x : K) :
    (x ^ 3 + x + 1 = 0 ↔ x = a ∨ x = a ^ 2 ∨ x = a ^ 4) ∧
    (x ^ 3 + x ^ 2 + 1 = 0 ↔ x = a ^ 3 ∨ x = a ^ 6 ∨ x = a ^ 5) ∧
    (x + 1 = 0 ↔ x = a ^ 7) := by
  have h2 := two_zero K
  have h7 := (powers ha).2.2.2
  have f : x ^ 3 + x + 1 = (x - a) * ((x - a ^ 2) * (x - a ^ 4)) := by
    linear_combination (a^4 - a^3*x - a^2*x + a^2 + a*x^2 - a*x + a - 3*x + 1) * ha +
      (a^2*x^2 - a^2*x + a^2 + a*x^2 - 2*a*x + a - x + 1) * h2
  have g : x ^ 3 + x ^ 2 + 1 = (x - a ^ 3) * ((x - a ^ 6) * (x - a ^ 5)) := by
    linear_combination (a^11 + a^9 - a^8*x + a^8 + a^7 - 2*a^6*x + 2*a^6 - 2*a^5*x + 2*a^5 -
      2*a^4*x + 3*a^4
      + a^3*x^2 - 4*a^3*x + 4*a^3 + a^2*x^2 - 4*a^2*x + 5*a^2 + a*x^2 - 6*a*x + 7*a + 3*x^2 - 8*x
      + 9) * ha +
      (a^2*x^2 - 5*a^2*x + 6*a^2 + 2*a*x^2 - 7*a*x + 8*a + 2*x^2 - 4*x + 5) * h2
  refine ⟨?_, ?_, ?_⟩
  · rw [f, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, sub_eq_zero]
  · rw [g, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, sub_eq_zero]
  · rw [h7]
    exact ⟨fun h => by linear_combination h - h2, fun h => by linear_combination h + h2⟩

/-- Three vectors that span `K` form a basis. -/
lemma basis_of_span (dim : finrank (ZMod 2) K = 3) (v : Fin 3 → K)
    (h : ∀ x, x ∈ Submodule.span (ZMod 2) (Set.range v)) :
    ∃ B : Basis (Fin 3) (ZMod 2) K, ∀ i, B i = v i :=
  ⟨basisOfTopLeSpanOfCardEqFinrank v (fun x _ => h x) (by rw [dim, Fintype.card_fin]),
    fun i => by rw [coe_basisOfTopLeSpanOfCardEqFinrank]⟩

/-- `1, a, a²` is a basis. -/
lemma first_basis (ha : a ^ 3 = a + 1) (hK : Nat.card K = 8) (dim : finrank (ZMod 2) K = 3) :
    ∃ B : Basis (Fin 3) (ZMod 2) K, ∀ i, B i = a ^ (i : ℕ) := by
  refine basis_of_span dim _ fun x => ?_
  have mem (i : Fin 3) := Submodule.subset_span (R := ZMod 2)
    (Set.mem_range_self (f := fun i : Fin 3 => a ^ (i : ℕ)) i)
  have m0 := mem 0
  have m1 := mem 1
  have m2 := mem 2
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, SetLike.mem_coe]
    at m0 m1 m2
  by_cases hx : x = 0
  · rw [hx]; exact Submodule.zero_mem _
  obtain ⟨h4, h5, h6, h7⟩ := powers ha
  obtain ⟨k, k1, k7, rfl⟩ := generates ha hK x hx
  interval_cases k
  · rwa [pow_one]
  · exact m2
  · rw [ha]; exact add_mem m1 m0
  · rw [h4]; exact add_mem m2 m1
  · rw [h5]; exact add_mem (add_mem m2 m1) m0
  · rw [h6]; exact add_mem m2 m0
  · rwa [h7]

/-- The element `b = a³` and its squares, and `1, a, a², a⁴` in terms of them. -/
lemma table (ha : a ^ 3 = a + 1) {b : K} (hb : b = a ^ 3) :
    (b = a + 1 ∧ b ^ 2 = a ^ 2 + 1 ∧ b ^ 4 = a ^ 2 + a + 1) ∧
    1 = b + b ^ 2 + b ^ 4 ∧ a = b ^ 2 + b ^ 4 ∧ a ^ 2 = b + b ^ 4 ∧ a ^ 4 = b + b ^ 2 := by
  have h2 := two_zero K
  obtain ⟨h4, h5, h6, h7⟩ := powers ha
  have b1 : b = a + 1 := hb.trans ha
  have b2 : b ^ 2 = a ^ 2 + 1 := by rw [hb, ← h6]; ring
  have b4 : b ^ 4 = a ^ 2 + a + 1 := by rw [hb, ← h5]; linear_combination a ^ 5 * h7
  refine ⟨⟨b1, b2, b4⟩, ?_, ?_, ?_, ?_⟩
  · linear_combination -b1 - b2 - b4 - (a ^ 2 + a + 1) * h2
  · linear_combination -b2 - b4 - (a ^ 2 + 1) * h2
  · linear_combination -b1 - b4 - (a + 1) * h2
  · linear_combination h4 - b1 - b2 - h2

/-- `b, b², b⁴` span `1, a, a²`, so they are a basis. -/
lemma normal (ha : a ^ 3 = a + 1) (hK : Nat.card K = 8) (dim : finrank (ZMod 2) K = 3) {b : K}
    (hb : b = a ^ 3) : ∃ B : Basis (Fin 3) (ZMod 2) K, ∀ i, B i = b ^ 2 ^ (i : ℕ) := by
  obtain ⟨B, hB⟩ := first_basis ha hK dim
  obtain ⟨-, e0, e1, e2, -⟩ := table ha hb
  refine basis_of_span dim _ fun x => ?_
  have mem (i : Fin 3) := Submodule.subset_span (R := ZMod 2)
    (Set.mem_range_self (f := fun i : Fin 3 => b ^ 2 ^ (i : ℕ)) i)
  have m0 : b ∈ Submodule.span (ZMod 2) (Set.range fun i : Fin 3 => b ^ 2 ^ (i : ℕ)) := by
    simpa using mem 0
  have m1 : b ^ 2 ∈ Submodule.span (ZMod 2) (Set.range fun i : Fin 3 => b ^ 2 ^ (i : ℕ)) := mem 1
  have m2 : b ^ 4 ∈ Submodule.span (ZMod 2) (Set.range fun i : Fin 3 => b ^ 2 ^ (i : ℕ)) := mem 2
  have le : Submodule.span (ZMod 2) (Set.range B) ≤
      Submodule.span (ZMod 2) (Set.range fun i : Fin 3 => b ^ 2 ^ (i : ℕ)) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [hB, SetLike.mem_coe]
    fin_cases i
    · change a ^ 0 ∈ _
      rw [pow_zero, e0]; exact add_mem (add_mem m0 m1) m2
    · change a ^ 1 ∈ _
      rw [pow_one, e1]; exact add_mem m1 m2
    · change a ^ 2 ∈ _
      rw [e2]; exact add_mem m0 m2
  exact le (B.span_eq ▸ Submodule.mem_top)

/-- Squaring is linear over the field with two elements. -/
lemma square_linear : (∀ x y : K, (x + y) ^ 2 = x ^ 2 + y ^ 2) ∧
    ∀ (c : ZMod 2) (x : K), (c • x) ^ 2 = c • x ^ 2 := by
  refine ⟨fun x y => by linear_combination x * y * two_zero K, fun c x => ?_⟩
  rw [smul_pow, show c ^ 2 = c by revert c; decide]

/-- Squaring rotates the coordinates. -/
lemma square_combine {b : K} (hb : b ^ 8 = b) (c₂ c₁ c₀ : ZMod 2) :
    combine b c₂ c₁ c₀ ^ 2 = combine b c₁ c₀ c₂ := by
  obtain ⟨add, smul⟩ := square_linear (K := K)
  simp only [combine, add, smul, ← pow_mul]
  rw [show 4 * 2 = 8 from rfl, hb]
  abel

/-- `a, a², a⁴` are not a basis, because their sum is `0`. -/
lemma not_basis (ha : a ^ 3 = a + 1) : a + a ^ 2 + a ^ 4 = 0 ∧
    ¬ ∃ B : Basis (Fin 3) (ZMod 2) K, ∀ i, B i = a ^ 2 ^ (i : ℕ) := by
  have sum : a + a ^ 2 + a ^ 4 = 0 := by
    linear_combination (powers ha).1 + (a ^ 2 + a) * two_zero K
  refine ⟨sum, fun ⟨B, hB⟩ => ?_⟩
  have rel : ∑ i, (1 : ZMod 2) • B i = 0 := by
    simp only [hB, one_smul, Fin.sum_univ_three]
    simpa using sum
  exact one_ne_zero (Fintype.linearIndependent_iff.mp B.linearIndependent _ rel 0)

/-- The class of `X` modulo `X³ + X + 1`. -/
lemma root_relation : AdjoinRoot.root (X ^ 3 + X + 1 : (ZMod 2)[X]) ^ 3 =
    AdjoinRoot.root (X ^ 3 + X + 1 : (ZMod 2)[X]) + 1 := by
  have h : AdjoinRoot.mk (X ^ 3 + X + 1 : (ZMod 2)[X]) (X ^ 3) =
      AdjoinRoot.mk (X ^ 3 + X + 1) (X + 1) :=
    AdjoinRoot.mk_eq_mk.mpr ⟨1, by linear_combination -(X + 1) * NormalEight.two_poly⟩
  simpa only [map_pow, map_add, map_one, AdjoinRoot.mk_X] using h

/-- There is such a field. -/
lemma exists_field : ∃ (K : Type) (_ : Field K) (_ : Algebra (ZMod 2) K) (a : K),
    a ^ 3 = a + 1 ∧ (ZMod 2)⟮a⟯ = ⊤ := by
  have : Fact (Irreducible (X ^ 3 + X + 1 : (ZMod 2)[X])) := ⟨irreducible_cubic⟩
  exact ⟨AdjoinRoot (X ^ 3 + X + 1 : (ZMod 2)[X]), inferInstance, inferInstance,
    AdjoinRoot.root _, root_relation, adjoin_eq_top_of_algebra _ _ AdjoinRoot.adjoinRoot_eq_top⟩

/-- fld.power.eg-eight. There is a field `K = 𝔽₂(a)` with `a³ = a + 1`, and for each one:
(1) it has `8` elements, `a` generates the nonzero ones, and the other powers are as stated;
(2) the words of three binary digits correspond to the elements through the exponents, squaring
rotates the word, the words belong to the elements as listed, and the roots of the four
polynomials are the four classes; (3) these classes are the four necklaces;
(4) squaring is linear, and in the basis `1, a, a²` it is no rotation, since `a²` goes to `a² + a`;
(5) for `b = a³` the elements `b, b², b⁴` are a basis, with the stated coordinates, and squaring
rotates the coordinates; (6) in the first picture a product is a sum of exponents modulo `7`, in
the second one a sum is found digit by digit; (7) `a, a², a⁴` is not a basis. -/
theorem eg_eight :
    (∃ (K : Type) (_ : Field K) (_ : Algebra (ZMod 2) K) (a : K),
      a ^ 3 = a + 1 ∧ (ZMod 2)⟮a⟯ = ⊤) ∧
    ∀ (K : Type*) [Field K] [Algebra (ZMod 2) K] (a : K), a ^ 3 = a + 1 → (ZMod 2)⟮a⟯ = ⊤ →
      (Nat.card K = 8 ∧ (∀ x : K, x ≠ 0 → ∃ k, 1 ≤ k ∧ k ≤ 7 ∧ x = a ^ k) ∧
        a ^ 4 = a ^ 2 + a ∧ a ^ 5 = a ^ 2 + a + 1 ∧ a ^ 6 = a ^ 2 + 1 ∧ a ^ 7 = 1) ∧
      (Function.Bijective (value a) ∧ (∀ w, value a w ^ 2 = value a (rot w)) ∧
        (value a (0, 0, 1) = a ∧ value a (0, 1, 0) = a ^ 2 ∧ value a (1, 0, 0) = a ^ 4 ∧
          value a (0, 1, 1) = a ^ 3 ∧ value a (1, 1, 0) = a ^ 6 ∧ value a (1, 0, 1) = a ^ 5 ∧
          value a (1, 1, 1) = 1 ∧ value a (0, 0, 0) = 0) ∧
        ∀ x : K, (x ^ 3 + x + 1 = 0 ↔ x = a ∨ x = a ^ 2 ∨ x = a ^ 4) ∧
          (x ^ 3 + x ^ 2 + 1 = 0 ↔ x = a ^ 3 ∨ x = a ^ 6 ∨ x = a ^ 5) ∧
          (x + 1 = 0 ↔ x = a ^ 7)) ∧
      ((∀ w, rot (rot (rot w)) = w) ∧
        Finset.univ.image necklace = {{(0, 0, 1), (0, 1, 0), (1, 0, 0)},
          {(0, 1, 1), (1, 1, 0), (1, 0, 1)}, {(1, 1, 1)}, {(0, 0, 0)}} ∧
        (Finset.univ.image necklace).card = 4) ∧
      (((∀ x y : K, (x + y) ^ 2 = x ^ 2 + y ^ 2) ∧
          ∀ (c : ZMod 2) (x : K), (c • x) ^ 2 = c • x ^ 2) ∧
        (∃ B : Basis (Fin 3) (ZMod 2) K, ∀ i, B i = a ^ (i : ℕ)) ∧
        (a ^ 2) ^ 2 = a ^ 2 + a ∧ ∀ i : Fin 3, (a ^ 2) ^ 2 ≠ a ^ (i : ℕ)) ∧
      (∀ b : K, b = a ^ 3 →
        (b = a + 1 ∧ b ^ 2 = a ^ 2 + 1 ∧ b ^ 4 = a ^ 2 + a + 1) ∧
        (∃ B : Basis (Fin 3) (ZMod 2) K, ∀ i, B i = b ^ 2 ^ (i : ℕ)) ∧
        (a = b ^ 2 + b ^ 4 ∧ 1 = b + b ^ 2 + b ^ 4 ∧ a ^ 2 = b + b ^ 4 ∧ a ^ 4 = b + b ^ 2) ∧
        (a = combine b 1 1 0 ∧ a ^ 2 = combine b 1 0 1 ∧ a ^ 4 = combine b 0 1 1) ∧
        (∀ c₂ c₁ c₀, combine b c₂ c₁ c₀ ^ 2 = combine b c₁ c₀ c₂) ∧
        ∀ c₂ c₁ c₀ d₂ d₁ d₀, combine b c₂ c₁ c₀ + combine b d₂ d₁ d₀ =
          combine b (c₂ + d₂) (c₁ + d₁) (c₀ + d₀)) ∧
      (∀ i j : ℕ, a ^ i * a ^ j = a ^ ((i + j) % 7)) ∧
      a + a ^ 2 + a ^ 4 = 0 ∧
        ¬ ∃ B : Basis (Fin 3) (ZMod 2) K, ∀ i, B i = a ^ 2 ^ (i : ℕ) := by
  refine ⟨exists_field, fun K _ _ a ha gen => ?_⟩
  have hK := card ha gen
  have dim := degree ha gen
  have h7 := (powers ha).2.2.2
  refine ⟨⟨hK, generates ha hK, powers ha⟩, ⟨value_bijective ha hK, square_value ha, ?_, roots ha⟩,
    necklaces, ⟨square_linear, first_basis ha hK dim, ?_, fun i h => ?_⟩, fun b hb => ?_,
    fun i j => ?_, not_basis ha⟩
  · refine ⟨pow_one a, rfl, rfl, rfl, rfl, rfl, h7, rfl⟩
  · rw [← pow_mul]; exact (powers ha).1
  · rw [← pow_mul] at h
    have m := exponents ha h
    omega
  · obtain ⟨t, e0, e1, e2, e4⟩ := table ha hb
    refine ⟨t, normal ha hK dim hb, ⟨e1, e0, e2, e4⟩, ⟨?_, ?_, ?_⟩,
      square_combine (by rw [hb]; linear_combination (a ^ 17 + a ^ 10 + a ^ 3) * h7), ?_⟩
    · simpa [combine] using e1
    · simpa [combine] using e2
    · simpa [combine] using e4
    · intro c₂ c₁ c₀ d₂ d₁ d₀
      simp only [combine, add_smul]
      abel
  · rw [← pow_add, ← pow_mod_orderOf, order ha]

end Arche.Lessons.Next.N3Finite.Eight
