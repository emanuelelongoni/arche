import Arche.Lessons.Next.N7Ramsey.Colours
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Cardinality

/-! Fermat's equation in finite fields, and sixteen points in three colours. -/

namespace Arche.Lessons.Next.N7Ramsey.Fields
open Finset Colours

/-- The equation `x ^ n + y ^ n = z ^ n` has a solution without zero. -/
def Solvable (F : Type*) [Field F] (n : ℕ) : Prop :=
  ∃ x y z : F, x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ x ^ n + y ^ n = z ^ n

variable {F : Type*} [Field F]

/-- The set `H` of the `n`-th powers of nonzero elements, a subgroup of `Fˣ`. -/
abbrev H (F : Type*) [Field F] (n : ℕ) : Subgroup Fˣ := (powMonoidHom n : Fˣ →* Fˣ).range

/-- Step 1. The kernel of `x ↦ x ^ n` consists of zeros of `X ^ n - 1`, so `|Fˣ| ≤ n |H|`. -/
lemma cosets [Finite F] {n : ℕ} (hn : 1 ≤ n) : (H F n).index ≤ n := by
  classical
  let φ : Fˣ →* Fˣ := powMonoidHom n
  have ker : Nat.card φ.ker ≤ n := by
    let P := Polynomial.nthRoots n (1 : F)
    have root (u : φ.ker) : (u.1 : F) ∈ P.toFinset := by
      have : u.1 ^ n = 1 := u.2
      rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots hn, ← Units.val_pow_eq_pow_val, this,
        Units.val_one]
    have := Nat.card_le_card_of_injective (fun u => (⟨_, root u⟩ : P.toFinset))
      (fun u v e => Subtype.ext (Units.ext (congrArg Subtype.val e)))
    rw [Nat.card_eq_fintype_card (α := P.toFinset), Fintype.card_coe] at this
    exact this.trans (P.toFinset_card_le.trans (Polynomial.card_nthRoots n 1))
  have card : Nat.card Fˣ = Nat.card φ.ker * Nat.card (H F n) := by
    rw [← φ.ker.index_mul_card, Subgroup.index_ker, mul_comm]
  have le : (H F n).index * Nat.card (H F n) ≤ n * Nat.card (H F n) := by
    rw [Subgroup.index_mul_card, card]
    exact Nat.mul_le_mul_right _ ker
  exact Nat.le_of_mul_le_mul_right le Nat.card_pos

/-- The coset of a nonzero element. The value at `0` is not used. -/
noncomputable def coset (n : ℕ) (a : F) : Fˣ ⧸ H F n := by
  classical exact if h : a = 0 then 1 else (Units.mk0 a h : Fˣ)

/-- If `a`, `b` and `a + b` lie in one coset `gH`, there is a solution: divide by `g`. -/
lemma divide {n : ℕ} {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a + b ≠ 0)
    (e : coset n a = coset n b) (e' : coset n a = coset n (a + b)) : Solvable F n := by
  have factor {c : F} (hc : c ≠ 0) (h : coset n a = coset n c) :
      ∃ x : F, x ≠ 0 ∧ c = a * x ^ n := by
    simp only [coset, dite_eq_right ha, dite_eq_right hc] at h
    obtain ⟨x, hx⟩ := QuotientGroup.eq.mp h
    have : Units.mk0 c hc = Units.mk0 a ha * x ^ n := by
      rw [← mul_inv_cancel_left (Units.mk0 a ha) (Units.mk0 c hc), ← hx]; rfl
    exact ⟨x, x.ne_zero, by simpa using congrArg Units.val this⟩
  obtain ⟨x, hx, ex⟩ := factor ha rfl
  obtain ⟨y, hy, ey⟩ := factor hb e
  obtain ⟨z, hz, ez⟩ := factor hab e'
  refine ⟨x, y, z, hx, hy, hz, mul_left_cancel₀ ha ?_⟩
  rw [mul_add, ← ex, ← ey, ← ez]

/-- comb.disorder.fields.proof. -/
theorem fields (n : ℕ) (hn : 1 ≤ n) (F : Type) [Field F] [Fintype F] (h : T n ≤ Fintype.card F) :
    ∃ x y z : F, x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ x ^ n + y ^ n = z ^ n := by
  classical
  -- number the elements
  let a := (Fintype.equivFin F).symm
  let ft : Fintype (Fˣ ⧸ H F n) := Fintype.ofFinite _
  have few : Fintype.card (Fˣ ⧸ H F n) ≤ n := by
    rw [← Nat.card_eq_fintype_card]; exact cosets hn
  obtain ⟨i, -, j, -, k, -, ij, jk, e, e'⟩ := sorted n few
    (fun i j => coset n (a j - a i)) univ (by simpa using h)
  have sum : a j - a i + (a k - a j) = a k - a i := by ring
  have ne {i j} (h : i < j) : a j - a i ≠ 0 := sub_ne_zero.mpr (a.injective.ne h.ne')
  exact divide (ne ij) (ne jk) (by rw [sum]; exact ne (ij.trans jk)) e (by rw [sum]; exact e')

/-! ## Fields with a given number of elements -/

section small
variable [Fintype F]

/-- A field with `2 ^ k` elements has characteristic `2`. -/
lemma two_eq_zero {k : ℕ} (hk : k ≠ 0) (h : Fintype.card F = 2 ^ k) : (1 : F) + 1 = 0 := by
  have : ringChar F = 2 := FiniteField.even_card_iff_char_two.mpr (by
    rw [h]; exact Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 hk))
  have := (ringChar.spec F 2).mpr (by rw [this])
  rw [one_add_one_eq_two]; exact_mod_cast this

/-- With an odd number of elements `1 + 1` is not `0`. -/
lemma two_ne_zero' (h : Fintype.card F % 2 = 1) : (1 : F) + 1 ≠ 0 := by
  intro z
  have dvd : ringChar F ∣ 2 := (ringChar.spec F 2).mp (by
    rw [one_add_one_eq_two] at z; exact_mod_cast z)
  have one : ringChar F ≠ 1 := CharP.ringChar_ne_one
  have := FiniteField.even_card_iff_char_two.mp (((Nat.dvd_prime Nat.prime_two).mp dvd).resolve_left one)
  omega

/-- If `n` and `|F| - 1` have no common divisor, each element is an `n`-th power, and two nonzero
elements with a nonzero sum are enough. -/
lemma all_powers {n : ℕ} (cop : (Fintype.card F - 1).Coprime n) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a + b ≠ 0) : Solvable F n := by
  classical
  have card : Nat.card Fˣ = Fintype.card F - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units]
  have root {c : F} (hc : c ≠ 0) : ∃ x : F, x ≠ 0 ∧ x ^ n = c := by
    obtain ⟨x, hx⟩ := (powCoprime (G := Fˣ) (n := n) (card ▸ cop)).surjective (Units.mk0 c hc)
    exact ⟨x, x.ne_zero, by simpa using congrArg Units.val hx⟩
  obtain ⟨x, hx, ex⟩ := root ha
  obtain ⟨y, hy, ey⟩ := root hb
  obtain ⟨z, hz, ez⟩ := root hab
  exact ⟨x, y, z, hx, hy, hz, by rw [ex, ey, ez]⟩

omit [Fintype F] in
/-- If `1` is the only nonzero `n`-th power, there is no solution, since `1 + 1` is not `1`. -/
lemma only_one {n : ℕ} (h : ∀ x : F, x ≠ 0 → x ^ n = 1) : ¬ Solvable F n := by
  rintro ⟨x, y, z, hx, hy, hz, e⟩
  rw [h x hx, h y hy, h z hz] at e
  exact one_ne_zero (add_eq_left.mp e)

/-- A field with a prime number `p` of elements is the field of the remainders modulo `p`. -/
lemma prime_field {p n : ℕ} [Fact p.Prime] (h : Fintype.card F = p) :
    Solvable F n ↔ Solvable (ZMod p) n := by
  let e := ZMod.ringEquivOfPrime F Fact.out h
  constructor
  · rintro ⟨x, y, z, hx, hy, hz, eq⟩
    refine ⟨e.symm x, e.symm y, e.symm z, by simpa, by simpa, by simpa, ?_⟩
    rw [← map_pow, ← map_pow, ← map_pow, ← map_add, eq]
  · rintro ⟨x, y, z, hx, hy, hz, eq⟩
    refine ⟨e x, e y, e z, by simpa, by simpa, by simpa, ?_⟩
    rw [← map_pow, ← map_pow, ← map_pow, ← map_add, eq]

end small

instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩
instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩
instance : Fact (Nat.Prime 13) := ⟨by norm_num⟩

/-- The nonzero cubes modulo `7`, and the sums of two of them. -/
lemma seven : (∀ a : ZMod 7, (∃ x, x ≠ 0 ∧ x ^ 3 = a) ↔ a ∈ ({1, -1} : Finset (ZMod 7))) ∧
    (∀ a : ZMod 7, (∃ u ∈ ({1, -1} : Finset (ZMod 7)), ∃ v ∈ ({1, -1} : Finset (ZMod 7)), a = u + v) ↔
      a ∈ ({0, 2, -2} : Finset (ZMod 7))) ∧
    Disjoint ({0, 2, -2} : Finset (ZMod 7)) {1, -1} := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- The nonzero cubes modulo `13`, and the sums of two of them. -/
lemma thirteen :
    (∀ a : ZMod 13, (∃ x, x ≠ 0 ∧ x ^ 3 = a) ↔ a ∈ ({1, -1, 5, -5} : Finset (ZMod 13))) ∧
    (∀ a : ZMod 13, (∃ u ∈ ({1, -1, 5, -5} : Finset (ZMod 13)),
      ∃ v ∈ ({1, -1, 5, -5} : Finset (ZMod 13)), a = u + v) ↔
      a ∈ ({0, 2, -2, 3, -3, 4, -4, 6, -6} : Finset (ZMod 13))) ∧
    Disjoint ({0, 2, -2, 3, -3, 4, -4, 6, -6} : Finset (ZMod 13)) {1, -1, 5, -5} := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- A table of the nonzero powers and a table of the sums without a common element. -/
lemma tables {p n : ℕ} {A B : Finset (ZMod p)} [Fact p.Prime]
    (h : (∀ a : ZMod p, (∃ x, x ≠ 0 ∧ x ^ n = a) ↔ a ∈ A) ∧
      (∀ a : ZMod p, (∃ u ∈ A, ∃ v ∈ A, a = u + v) ↔ a ∈ B) ∧ Disjoint B A) :
    ¬ Solvable (ZMod p) n := by
  rintro ⟨x, y, z, hx, hy, hz, e⟩
  refine disjoint_left.mp h.2.2 ((h.2.1 _).mp ⟨x ^ n, (h.1 _).mp ⟨x, hx, rfl⟩, y ^ n,
    (h.1 _).mp ⟨y, hy, rfl⟩, rfl⟩) ?_
  rw [e]
  exact (h.1 _).mp ⟨z, hz, rfl⟩

/-- In a field with `16` elements the powers `1, ζ, ζ², ζ³` of an element of order `5` are linearly
independent over the field with two elements: a smaller field of characteristic `2` contains no
element of order `5`. -/
lemma independent [Fintype F] [Algebra (ZMod 2) F] (h : Fintype.card F = 16) {ζ : F}
    (one : ζ ≠ 1) (five : ζ ^ 5 = 1) :
    LinearIndependent (ZMod 2) (fun i : Fin 4 => ζ ^ (i : ℕ)) := by
  classical
  let K := IntermediateField.adjoin (ZMod 2) {ζ}
  have ord : orderOf ζ = 5 := orderOf_eq_prime five one
  let g : K := IntermediateField.AdjoinSimple.gen (ZMod 2) ζ
  have ordg : orderOf g = 5 := by
    rw [← ord, ← IntermediateField.AdjoinSimple.coe_gen (ZMod 2) ζ]
    exact (orderOf_injective K.val.toMonoidHom Subtype.val_injective g).symm
  have g0 : g ≠ 0 := by intro z; rw [z, orderOf_zero] at ordg; omega
  have dF : Module.finrank (ZMod 2) F = 4 := by
    have := Module.card_eq_pow_finrank (K := ZMod 2) (V := F)
    rw [h, ZMod.card] at this
    exact Nat.pow_right_injective le_rfl (this.symm.trans (by norm_num))
  have cK : Fintype.card K = 2 ^ Module.finrank (ZMod 2) K := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := K), ZMod.card]
  have dvd : 5 ∣ 2 ^ Module.finrank (ZMod 2) K - 1 := by
    rw [← cK, ← ordg]
    exact orderOf_dvd_of_pow_eq_one (FiniteField.pow_card_sub_one_eq_one g g0)
  have pos : 0 < Module.finrank (ZMod 2) K := Module.finrank_pos
  have le : Module.finrank (ZMod 2) K ≤ 4 := dF ▸ Submodule.finrank_le K.toSubmodule
  have four : Module.finrank (ZMod 2) K = 4 := by
    generalize Module.finrank (ZMod 2) K = d at dvd pos le
    interval_cases d <;> simp_all
  have deg : (minpoly (ZMod 2) ζ).natDegree = 4 := by
    rw [← four]
    exact (IntermediateField.adjoin.finrank (IsIntegral.of_finite (ZMod 2) ζ)).symm
  have := linearIndependent_pow (K := ZMod 2) ζ
  rwa [deg] at this

/-- The field with `16` elements. -/
lemma sixteen [Fintype F] (h : Fintype.card F = 16) : ¬ Solvable F 3 := by
  rintro ⟨x, y, z, hx, hy, hz, e⟩
  have two : (1 : F) + 1 = 0 := two_eq_zero (k := 4) (by decide) h
  have char : CharP F 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero
    (by rw [← one_add_one_eq_two]; exact two)
  let alg : Algebra (ZMod 2) F := ZMod.algebra F 2
  have cube {x : F} (hx : x ≠ 0) : (x ^ 3) ^ 5 = 1 := by
    have := FiniteField.pow_card_sub_one_eq_one x hx
    rw [h] at this
    rw [← pow_mul]; exact this
  let ζ := y ^ 3 / x ^ 3
  have x3 : x ^ 3 ≠ 0 := pow_ne_zero 3 hx
  have five : ζ ^ 5 = 1 := by simp only [ζ, div_pow, cube hx, cube hy, div_one]
  have eq : 1 + ζ = z ^ 3 / x ^ 3 := by
    rw [← e]; simp only [ζ]; field_simp
  have one : ζ ≠ 1 := by
    intro h1
    rw [h1, two] at eq
    exact div_ne_zero (pow_ne_zero 3 hz) x3 eq.symm
  have ind := independent h one five
  -- `ζ` generates the group of the five cubes
  have : NeZero (orderOf ζ) := ⟨by rw [orderOf_eq_prime five one]; decide⟩
  obtain ⟨j, hj, ej⟩ := (IsPrimitiveRoot.orderOf ζ |>.eq_pow_of_pow_eq_one (ξ := 1 + ζ) (by
    rw [orderOf_eq_prime five one, eq, div_pow, cube hz, cube hx, div_one]))
  rw [orderOf_eq_prime five one] at hj
  have rel : ζ ^ 4 = 1 + ζ + ζ ^ 2 + ζ ^ 3 := by
    have : (ζ - 1) * (1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4) = 0 := by linear_combination five
    have := (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr one)
    linear_combination this - (1 + ζ + ζ ^ 2 + ζ ^ 3) * two
  -- the independence, written out
  have no (a b c d : ZMod 2) (s : algebraMap (ZMod 2) F a + algebraMap (ZMod 2) F b * ζ +
      algebraMap (ZMod 2) F c * ζ ^ 2 + algebraMap (ZMod 2) F d * ζ ^ 3 = 0) :
      a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
    have := Fintype.linearIndependent_iff.mp ind ![a, b, c, d] (by
      simpa [Fin.sum_univ_four, Algebra.smul_def] using s)
    exact ⟨this 0, this 1, this 2, this 3⟩
  interval_cases j
  · exact absurd (no 0 1 0 0 (by simp only [map_zero, map_one]; linear_combination -ej)).2.1 (by decide)
  · exact absurd (no 1 0 0 0 (by simp only [map_zero, map_one]; linear_combination -ej)).1 (by decide)
  · exact absurd (no 1 1 1 0 (by simp only [map_zero, map_one]; linear_combination -ej + ζ ^ 2 * two)).1 (by decide)
  · exact absurd (no 1 1 0 1 (by simp only [map_zero, map_one]; linear_combination -ej + ζ ^ 3 * two)).1 (by decide)
  · exact absurd (no 0 0 1 1 (by simp only [map_zero, map_one]; linear_combination ej - rel)).2.2.1 (by decide)

/-- The numbers of elements of the finite fields with fewer than `17` elements are prime powers. -/
lemma sizes [Fintype F] (h : Fintype.card F < 17) :
    Fintype.card F ∈ ({2, 3, 4, 5, 7, 8, 9, 11, 13, 16} : Finset ℕ) :=
  (by decide +kernel : ∀ q < 17, IsPrimePow q → q ∈ ({2, 3, 4, 5, 7, 8, 9, 11, 13, 16} : Finset ℕ))
    _ h Fintype.isPrimePow_card_of_field

/-- In characteristic `2` with more than two elements, `1`, `w` and `1 + w` are not zero. -/
lemma third [Fintype F] (h : 2 < Fintype.card F) (two : (1 : F) + 1 = 0) :
    ∃ w : F, w ≠ 0 ∧ 1 + w ≠ 0 := by
  classical
  obtain ⟨w, -, hw⟩ := exists_mem_notMem_of_card_lt_card
    (show ({0, 1} : Finset F).card < (univ : Finset F).card from
      (card_le_two).trans_lt (by rwa [card_univ]))
  simp only [mem_insert, mem_singleton, not_or] at hw
  exact ⟨w, hw.1, fun z => hw.2 (by linear_combination z - two)⟩

/-- comb.disorder.eg-cubes: the list of the fields. -/
theorem cubes_iff (F : Type) [Field F] [Fintype F] :
    Solvable F 3 ↔ Fintype.card F ∉ ({2, 4, 7, 13, 16} : Finset ℕ) := by
  have fermat (x : F) (hx : x ≠ 0) := FiniteField.pow_card_sub_one_eq_one x hx
  by_cases big : 17 ≤ Fintype.card F
  · refine ⟨fun _ hq => ?_, fun _ => fields 3 (by decide) F big⟩
    simp only [mem_insert, mem_singleton] at hq
    omega
  have mem := sizes (not_le.mp big)
  have odd (h : Fintype.card F % 2 = 1) (c : (Fintype.card F - 1).Coprime 3) : Solvable F 3 :=
    all_powers c one_ne_zero one_ne_zero (two_ne_zero' h)
  simp only [mem_insert, mem_singleton] at mem
  rcases mem with h | h | h | h | h | h | h | h | h | h
  · -- 2
    refine iff_of_false (only_one fun x hx => ?_) (by simp [h])
    have := fermat x hx
    rw [h] at this
    rw [show x = 1 by simpa using this, one_pow]
  · exact iff_of_true (odd (by rw [h]) (by rw [h]; decide)) (by simp [h])
  · -- 4
    refine iff_of_false (only_one fun x hx => ?_) (by simp [h])
    have := fermat x hx
    rwa [h] at this
  · exact iff_of_true (odd (by rw [h]) (by rw [h]; decide)) (by simp [h])
  · exact iff_of_false ((prime_field h).not.mpr (tables seven)) (by simp [h])
  · -- 8
    obtain ⟨w, hw, hw'⟩ := third (F := F) (by omega) (two_eq_zero (k := 3) (by decide) h)
    exact iff_of_true (all_powers (by rw [h]; decide) one_ne_zero hw hw') (by simp [h])
  · exact iff_of_true (odd (by rw [h]) (by rw [h]; decide)) (by simp [h])
  · exact iff_of_true (odd (by rw [h]) (by rw [h]; decide)) (by simp [h])
  · exact iff_of_false ((prime_field h).not.mpr (tables thirteen)) (by simp [h])
  · exact iff_of_false (sixteen h) (by simp [h])

/-- Without a solution modulo `p`, a congruence between cubes makes one of the numbers divisible. -/
lemma one_divisible {p : ℕ} [Fact p.Prime] (h : ¬ Solvable (ZMod p) 3) (x y z : ℤ)
    (e : x ^ 3 + y ^ 3 ≡ z ^ 3 [ZMOD p]) : (p : ℤ) ∣ x ∨ (p : ℤ) ∣ y ∨ (p : ℤ) ∣ z := by
  by_contra! no
  simp only [← ZMod.intCast_zmod_eq_zero_iff_dvd] at no
  refine h ⟨x, y, z, no.1, no.2.1, no.2.2, ?_⟩
  exact_mod_cast (ZMod.intCast_eq_intCast_iff _ _ _).mpr e

/-- comb.disorder.eg-cubes. The list of the fields, and what the example shows: modulo `7` and `13`
one of the three numbers is divisible by the prime, and modulo each prime there are positive
integers that satisfy the equation. -/
theorem cubes :
    (∀ (F : Type) [Field F] [Fintype F],
      (∃ x y z : F, x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ x ^ 3 + y ^ 3 = z ^ 3) ↔
        Fintype.card F ∉ ({2, 4, 7, 13, 16} : Finset ℕ)) ∧
    (∀ x y z : ℤ, x ^ 3 + y ^ 3 ≡ z ^ 3 [ZMOD 7] → 7 ∣ x ∨ 7 ∣ y ∨ 7 ∣ z) ∧
    (∀ x y z : ℤ, x ^ 3 + y ^ 3 ≡ z ^ 3 [ZMOD 13] → 13 ∣ x ∨ 13 ∣ y ∨ 13 ∣ z) ∧
    (∀ p : ℕ, p.Prime → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x ^ 3 + y ^ 3 ≡ z ^ 3 [MOD p]) := by
  refine ⟨fun F _ _ => cubes_iff F, one_divisible (p := 7) (tables seven),
    one_divisible (p := 13) (tables thirteen), fun p hp => ⟨p, 1, 1, hp.pos, one_pos, one_pos, ?_⟩⟩
  have : p ^ 3 ≡ 0 [MOD p] := (Nat.modEq_zero_iff_dvd).mpr (dvd_pow_self p (by decide))
  exact (this.add_right (1 ^ 3)).trans (by rw [zero_add])

/-! ## Sixteen points in three colours -/

/-- comb.disorder.seventeen.proof. -/
theorem seventeen :
    (∀ (V : Type) (S : Finset V), S.card = 17 →
      ∀ c : V → V → Fin 3, (∀ x y, c x y = c y x) →
      ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ c x y = c x z ∧ c x y = c y z) ∧
    ∃ (V : Type) (S : Finset V) (c : V → V → Fin 3), S.card = 16 ∧ (∀ x y, c x y = c y x) ∧
      ¬ ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ c x y = c x z ∧ c x y = c y z := by
  classical
  refine ⟨manyColours.2 3 (by decide), ?_⟩
  let F := GaloisField 2 4
  let ft : Fintype F := Fintype.ofFinite F
  have card : Fintype.card F = 16 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 4 (by decide)]; norm_num
  -- the cubes have three cosets in the cyclic group with fifteen elements
  have three : Nat.card (Fˣ ⧸ H F 3) = 3 := by
    change (H F 3).index = 3
    rw [IsCyclic.index_powMonoidHom_range, Nat.card_eq_fintype_card, Fintype.card_units, card]
    rfl
  let code : (Fˣ ⧸ H F 3) ≃ Fin 3 := Finite.equivFinOfCardEq three
  refine ⟨F, univ, fun x y => code (coset 3 (x - y)), by rw [card_univ, card], ?_, ?_⟩
  · intro x y
    have two : (1 : F) + 1 = 0 := two_eq_zero (k := 4) (by decide) card
    have : x - y = y - x := by linear_combination (x - y) * two
    simp only [this]
  · rintro ⟨x, -, y, -, z, -, xy, xz, yz, e, e'⟩
    have sum : x - y + (y - z) = x - z := by ring
    have := divide (sub_ne_zero.mpr xy) (sub_ne_zero.mpr yz) (by rw [sum]; exact sub_ne_zero.mpr xz)
      (code.injective e') (by rw [sum]; exact code.injective e)
    exact (cubes.1 F).mp this (by simp [card])

/-! ## Squares -/

/-- The nonzero squares modulo `5`, and the sums of two of them. -/
lemma five : (∀ a : ZMod 5, (∃ x, x ≠ 0 ∧ x ^ 2 = a) ↔ a ∈ ({1, -1} : Finset (ZMod 5))) ∧
    (∀ a : ZMod 5, (∃ u ∈ ({1, -1} : Finset (ZMod 5)), ∃ v ∈ ({1, -1} : Finset (ZMod 5)), a = u + v) ↔
      a ∈ ({0, 2, -2} : Finset (ZMod 5))) ∧
    Disjoint ({0, 2, -2} : Finset (ZMod 5)) {1, -1} := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- In the field with four elements squaring is injective, so every element is a square. -/
lemma four [Fintype F] (h : Fintype.card F = 4) : Solvable F 2 := by
  have two : (1 : F) + 1 = 0 := two_eq_zero (k := 2) (by decide) h
  have inj : Function.Injective (fun x : F => x ^ 2) := by
    intro x y e
    have : (x - y) ^ 2 = 0 := by
      have e : x ^ 2 = y ^ 2 := e
      linear_combination e + (y ^ 2 - x * y) * two
    exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this)
  have root {c : F} (hc : c ≠ 0) : ∃ x : F, x ≠ 0 ∧ x ^ 2 = c := by
    obtain ⟨x, hx⟩ := Finite.surjective_of_injective inj c
    exact ⟨x, by rintro rfl; exact hc (by simpa using hx.symm), hx⟩
  obtain ⟨w, hw, hw'⟩ := third (F := F) (by omega) two
  obtain ⟨y, hy, ey⟩ := root hw
  obtain ⟨z, hz, ez⟩ := root hw'
  exact ⟨1, y, z, one_ne_zero, hy, hz, by rw [ey, ez, one_pow]⟩

/-- x.comb.disorder.squares.solution. -/
theorem squares (F : Type) [Field F] [Fintype F] :
    (¬ ∃ x y z : F, x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ x ^ 2 + y ^ 2 = z ^ 2) ↔
      Fintype.card F = 2 ∨ Fintype.card F = 3 ∨ Fintype.card F = 5 := by
  have fermat (x : F) (hx : x ≠ 0) := FiniteField.pow_card_sub_one_eq_one x hx
  by_cases big : 6 ≤ Fintype.card F
  · exact iff_of_false (not_not.mpr (fields 2 (by decide) F big)) (by omega)
  have mem := sizes (F := F) (by omega)
  simp only [mem_insert, mem_singleton] at mem
  obtain h | h | h | h : Fintype.card F = 2 ∨ Fintype.card F = 3 ∨ Fintype.card F = 4 ∨
    Fintype.card F = 5 := by omega
  · refine iff_of_true (only_one fun x hx => ?_) (by omega)
    have := fermat x hx
    rw [h] at this
    rw [show x = 1 by simpa using this, one_pow]
  · refine iff_of_true (only_one fun x hx => ?_) (by omega)
    have := fermat x hx
    rwa [h] at this
  · exact iff_of_false (not_not.mpr (four h)) (by omega)
  · exact iff_of_true ((prime_field h).not.mpr (tables five)) (by omega)

end Arche.Lessons.Next.N7Ramsey.Fields
