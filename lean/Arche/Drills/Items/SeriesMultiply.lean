import Arche.Lessons.First.W9Series.Operations
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.List.Infix

set_option autoImplicit false

namespace Arche.Drills.Items.SeriesMultiply

open Finset
open Arche.Lessons.First.W9Series
open Arche.Lessons.First.W9Series.Operations (IsClass number gf seqSize)

/-!
Certificates for the drills of `library/drills/dev.comb.genfun.operations.series-multiply.yaml`.

From the lesson `Operations`: for a size `s` on a set of objects, `number s n` is the number of objects of
size `n` and `gf s` the power series with these coefficients. `seqSize s` is the size of a finite sequence,
the sum of the sizes of its members.
-/

/-! ### What does the product say? -/

section Polynomials

open Polynomial

/-- A sum of powers of `X` over finitely many objects: the coefficient of `X ^ s` counts those whose
exponent is `s`. -/
lemma coeff_powers {ι : Type*} (F : Finset ι) (g : ι → ℕ) (s : ℕ) :
    (∑ i ∈ F, (X : ℤ[X]) ^ g i).coeff s = #{i ∈ F | g i = s} := by
  simp [coeff_X_pow, sum_boole, eq_comm]

/-- The polynomial of a wheel or a die: the sum of `X ^ z` over the numbers `z` on it. -/
noncomputable def poly {n : ℕ} (a : Fin n → ℕ) : ℤ[X] := ∑ i, X ^ a i

/-- In how many cases two wheels or dice give the sum `s`. -/
def cases {m n : ℕ} (a : Fin m → ℕ) (b : Fin n → ℕ) (s : ℕ) : ℕ :=
  #{p : Fin m × Fin n | a p.1 + b p.2 = s}

/-- The product of the polynomials counts the cases. -/
lemma coeff_product {m n : ℕ} (a : Fin m → ℕ) (b : Fin n → ℕ) (s : ℕ) :
    (poly a * poly b).coeff s = cases a b s := by
  rw [poly, poly, sum_mul_sum, ← Fintype.sum_prod_type', cases, ← coeff_powers]
  simp only [pow_add]

/-- Drill `dev.comb.genfun.operations.series-multiply/two-spinners`. Of the nine cases one has the sum
`5`, and there are `9` different sums: each of the numbers `1, …, 9` occurs exactly once, and no other. The
product of the two polynomials has these numbers as coefficients and is the one of the explanation. -/
theorem two_spinners :
    cases ![1, 2, 3] ![0, 3, 6] 5 = 1 ∧
    #(univ.image fun p : Fin 3 × Fin 3 =>
      (![1, 2, 3] : Fin 3 → ℕ) p.1 + (![0, 3, 6] : Fin 3 → ℕ) p.2) = 9 ∧
    (∀ s, cases ![1, 2, 3] ![0, 3, 6] s = if s ∈ Icc 1 9 then 1 else 0) ∧
    (∀ s, (poly ![1, 2, 3] * poly ![0, 3, 6]).coeff s = cases ![1, 2, 3] ![0, 3, 6] s) ∧
    poly ![1, 2, 3] = X + X ^ 2 + X ^ 3 ∧ poly ![0, 3, 6] = 1 + X ^ 3 + X ^ 6 ∧
    ((X + X ^ 2 + X ^ 3) * (1 + X ^ 3 + X ^ 6) : ℤ[X]) = ∑ s ∈ Icc 1 9, X ^ s := by
  have p1 : poly ![1, 2, 3] = X + X ^ 2 + X ^ 3 := by simp [poly, Fin.sum_univ_succ]; ring
  have p2 : poly ![0, 3, 6] = 1 + X ^ 3 + X ^ 6 := by simp [poly, Fin.sum_univ_succ]; ring
  have prod : ((X + X ^ 2 + X ^ 3) * (1 + X ^ 3 + X ^ 6) : ℤ[X]) = ∑ s ∈ Icc 1 9, X ^ s := by
    simp [sum_Icc_succ_top]
    ring
  refine ⟨by decide, by decide, fun s => ?_, coeff_product _ _, p1, p2, prod⟩
  have h := coeff_product ![1, 2, 3] ![0, 3, 6] s
  have k : (∑ s ∈ Icc 1 9, (X : ℤ[X]) ^ s).coeff s = #{i ∈ Icc 1 9 | i = s} := coeff_powers _ _ _
  rw [p1, p2, prod, k, filter_eq'] at h
  rw [← Nat.cast_inj (R := ℤ), ← h]
  split_ifs <;> rfl

/-- The four options of the drill on sums of subsets. -/
noncomputable def subsetOption : Fin 4 → ℤ[X] :=
  ![(1 + X) ^ 4, (1 + X) * (1 + X ^ 2) * (1 + X ^ 3) * (1 + X ^ 4), X + X ^ 2 + X ^ 3 + X ^ 4,
    X * X ^ 2 * X ^ 3 * X ^ 4]

/-- The number of the subsets of `S` with the sum `s`. -/
def withSum (S : Finset ℕ) (s : ℕ) : ℕ := #{I ∈ S.powerset | ∑ z ∈ I, z = s}

/-- Each element stays out or comes in. -/
lemma each_in_or_out (S : Finset ℕ) (g : ℕ → ℕ) (s : ℕ) :
    (∏ z ∈ S, (1 + X ^ g z : ℤ[X])).coeff s = #{I ∈ S.powerset | ∑ z ∈ I, g z = s} := by
  rw [prod_one_add, ← coeff_powers]
  simp only [prod_pow_eq_pow_sum]

/-- Drill `dev.comb.genfun.operations.series-multiply/sums-of-subsets`. Only option `1` has as
coefficients the numbers of the subsets of `{1, 2, 3, 4}` with a given sum, and the corresponding product
does the same for every finite set of whole numbers. On the others: option `0` counts the subsets by the
number of their elements, option `2` counts only the subsets with one element by their sum, and option `3`
only the subset with all four. -/
theorem sums_of_subsets :
    #({1, 2, 3, 4} : Finset ℕ).powerset = 16 ∧
    (∀ i, (∀ s, (subsetOption i).coeff s = withSum {1, 2, 3, 4} s) ↔ i = 1) ∧
    (∀ (S : Finset ℕ) (s : ℕ), (∏ z ∈ S, (1 + X ^ z : ℤ[X])).coeff s = withSum S s) ∧
    (∀ s, (subsetOption 0).coeff s = #{I ∈ ({1, 2, 3, 4} : Finset ℕ).powerset | #I = s}) ∧
    (∀ s, (subsetOption 2).coeff s =
      #{I ∈ ({1, 2, 3, 4} : Finset ℕ).powerset | #I = 1 ∧ ∑ z ∈ I, z = s}) ∧
    (∀ s, (subsetOption 3).coeff s =
      #{I ∈ ({1, 2, 3, 4} : Finset ℕ).powerset | #I = 4 ∧ ∑ z ∈ I, z = s}) := by
  have h0 (s : ℕ) : (subsetOption 0).coeff s =
      #{I ∈ ({1, 2, 3, 4} : Finset ℕ).powerset | #I = s} := by
    have := each_in_or_out {1, 2, 3, 4} (fun _ => 1) s
    simpa [subsetOption] using this
  have h1 (s : ℕ) : (subsetOption 1).coeff s = withSum {1, 2, 3, 4} s := by
    rw [withSum, ← each_in_or_out {1, 2, 3, 4} (fun z => z) s]
    congr 1
    simp [subsetOption]
    ring
  have h2 (s : ℕ) : (subsetOption 2).coeff s =
      #{I ∈ ({1, 2, 3, 4} : Finset ℕ).powerset | #I = 1 ∧ ∑ z ∈ I, z = s} := by
    rw [← filter_filter, show ({I ∈ ({1, 2, 3, 4} : Finset ℕ).powerset | #I = 1}) =
      {{1}, {2}, {3}, {4}} by decide, ← coeff_powers]
    congr 1
    rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide)]
    simp [subsetOption, add_assoc]
  have h3 (s : ℕ) : (subsetOption 3).coeff s =
      #{I ∈ ({1, 2, 3, 4} : Finset ℕ).powerset | #I = 4 ∧ ∑ z ∈ I, z = s} := by
    rw [← filter_filter, show ({I ∈ ({1, 2, 3, 4} : Finset ℕ).powerset | #I = 4}) =
      {{1, 2, 3, 4}} by decide, ← coeff_powers]
    congr 1
    simp [subsetOption]
    ring
  refine ⟨by decide, fun i => ⟨fun h => ?_, by rintro rfl; exact h1⟩,
    fun S s => each_in_or_out S (fun z => z) s, h0, h2, h3⟩
  fin_cases i
  · have := (h0 1).symm.trans (h 1)
    exact absurd this (by decide)
  · rfl
  · have := (h2 0).symm.trans (h 0)
    exact absurd this (by decide)
  · have := (h3 0).symm.trans (h 0)
    exact absurd this (by decide)

end Polynomials

/-! ### How is it built? -/

section Series

open PowerSeries

/-- A series times `1 - pX - qX²`: its coefficients are found one after another. -/
lemma one_by_one {F N : ℤ⟦X⟧} (p q : ℤ) (h : F * (1 - C p * X - C q * X ^ 2) = N) :
    coeff 0 F = coeff 0 N ∧ coeff 1 F = coeff 1 N + p * coeff 0 F ∧
      ∀ n, coeff (n + 2) F = coeff (n + 2) N + p * coeff (n + 1) F + q * coeff n F := by
  have e : F = N + C p * (F * X) + C q * (F * X * X) := by rw [← h]; ring
  refine ⟨?_, ?_, fun n => ?_⟩
  · conv_lhs => rw [e]
    simp
  · conv_lhs => rw [e]
    simp only [map_add, coeff_C_mul]
    rw [show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_mul_X, coeff_succ_mul_X]
    simp
  · conv_lhs => rw [e]
    simp only [map_add, coeff_C_mul]
    rw [show n + 2 = n + 1 + 1 from rfl, coeff_succ_mul_X, coeff_succ_mul_X, coeff_succ_mul_X]

/-- The number of ways to write `n` as a sum of numbers from `S`, where the order matters: the number of
lists with members from `S` and the sum `n`. -/
noncomputable def ways (S : Set ℕ) (n : ℕ) : ℕ :=
  Nat.card {l : List ℕ // (∀ z ∈ l, z ∈ S) ∧ l.sum = n}

/-- One object of size `z` for each `z` in `S`. -/
lemma gf_set (S : Set ℕ) [DecidablePred (· ∈ S)] :
    IsClass (fun z : S => (z : ℕ)) ∧
      gf (fun z : S => (z : ℕ)) = mk fun n => if n ∈ S then 1 else 0 := by
  have sub (n : ℕ) : Subsingleton {z : S // (z : ℕ) = n} :=
    ⟨fun x y => Subtype.ext (Subtype.ext (x.2.trans y.2.symm))⟩
  refine ⟨fun n => have := sub n; inferInstance, ?_⟩
  ext n
  rw [gf, coeff_mk, coeff_mk, number]
  split_ifs with h
  · have : Unique {z : S // (z : ℕ) = n} := @Unique.mk' _ ⟨⟨⟨n, h⟩, rfl⟩⟩ (sub n)
    simp
  · have : IsEmpty {z : S // (z : ℕ) = n} := ⟨fun z => h (z.2 ▸ z.1.2)⟩
    simp

/-- A sum in which the order matters is a sequence of numbers from `S`. -/
lemma ways_eq (S : Set ℕ) (n : ℕ) : number (seqSize fun z : S => (z : ℕ)) n = ways S n := by
  refine Nat.card_congr (Equiv.ofBijective (fun l => ⟨l.1.map Subtype.val, ?_, l.2⟩) ⟨?_, ?_⟩)
  · intro z hz
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hz
    exact y.2
  · intro l m h
    exact Subtype.ext (List.map_injective_iff.2 Subtype.val_injective (congrArg Subtype.val h))
  · rintro ⟨l, hl, hs⟩
    lift l to List S using hl
    exact ⟨⟨l, hs⟩, rfl⟩

/-- If `0` is not in `S`, the series of the ways is the inverse of `1 - A`. -/
lemma ways_series (S : Set ℕ) [DecidablePred (· ∈ S)] (h0 : 0 ∉ S) :
    (1 - mk fun n => if n ∈ S then (1 : ℤ) else 0) * (mk fun n => (ways S n : ℤ)) = 1 := by
  obtain ⟨c, g⟩ := gf_set S
  have := (Operations.sequences c fun z h => h0 (h ▸ z.2)).2.2
  rw [g] at this
  simpa only [gf, ways_eq] using this

/-- Drill `dev.comb.genfun.operations.series-multiply/ordered-sums`. A way is a list of numbers with the sum
`6`. With all whole numbers at least `1` there are `32`, with `1` and `2` alone `13`. The series of the
explanation: `A (1 - X) = X`, `1 / (1 - A)` counts the ways and is `(1 - X) / (1 - 2X)`, and its coefficient
is `2 ^ (n - 1)` for `n ≥ 1`. With `1` and `2` the series is `1 / (1 - X - X²)`, with the coefficients
`1, 1, 2, 3, 5, 8, 13`. -/
theorem ordered_sums :
    ways {z | 1 ≤ z} 6 = 32 ∧ ways {1, 2} 6 = 13 ∧
    (let A : ℤ⟦X⟧ := mk fun n => if 1 ≤ n then 1 else 0
     let W : ℤ⟦X⟧ := mk fun n => (ways {z | 1 ≤ z} n : ℤ)
     A * (1 - X) = X ∧ (1 - A) * W = 1 ∧ W * (1 - 2 * X) = 1 - X) ∧
    (∀ n, 1 ≤ n → ways {z | 1 ≤ z} n = 2 ^ (n - 1)) ∧
    (mk fun n => (ways {1, 2} n : ℤ)) * (1 - X - X ^ 2) = 1 ∧
    (∀ i : Fin 7, ways {1, 2} i = ![1, 1, 2, 3, 5, 8, 13] i) := by
  have hA : (mk fun n => if 1 ≤ n then (1 : ℤ) else 0) * (1 - X) = X := by
    ext n
    rw [mul_sub, mul_one, map_sub, coeff_X]
    rcases n with _ | _ | n
    · simp
    · rw [coeff_succ_mul_X]; simp
    · rw [coeff_succ_mul_X]; simp
  have hW := ways_series {z | 1 ≤ z} (by simp)
  simp only [Set.mem_ofPred_eq] at hW
  have hQ : (mk fun n => (ways {z | 1 ≤ z} n : ℤ)) * (1 - 2 * X) = 1 - X := by
    linear_combination (1 - X) * hW + (mk fun n => (ways {z | 1 ≤ z} n : ℤ)) * hA
  have all : ∀ n, ways {z | 1 ≤ z} (n + 1) = 2 ^ n := by
    obtain ⟨a, b, c⟩ := one_by_one (N := 1 - X) 2 0 (by simpa using hQ)
    intro n
    induction n with
    | zero =>
      simp only [coeff_mk] at a b
      simp [coeff_one, coeff_X] at a b
      rw [a] at b
      norm_num at b
      simpa using b
    | succ n ih =>
      have := c n
      simp only [coeff_mk, ih] at this
      simp [coeff_one, coeff_X] at this
      rw [pow_succ']
      exact_mod_cast this
  have hB : (mk fun n => if n ∈ ({1, 2} : Set ℕ) then (1 : ℤ) else 0) = X + X ^ 2 := by
    ext n
    rw [coeff_mk, map_add, coeff_X, coeff_X_pow]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    split_ifs <;> first | rfl | omega
  have hV : (mk fun n => (ways {1, 2} n : ℤ)) * (1 - X - X ^ 2) = 1 := by
    have := ways_series {1, 2} (by simp)
    rw [hB] at this
    linear_combination this
  have few : ∀ i : Fin 7, ways {1, 2} i = ![1, 1, 2, 3, 5, 8, 13] i := by
    obtain ⟨a, b, c⟩ := one_by_one (N := 1) 1 1 (by simpa using hV)
    have c0 := c 0
    have c1 := c 1
    have c2 := c 2
    have c3 := c 3
    have c4 := c 4
    simp only [coeff_mk] at a b c0 c1 c2 c3 c4
    simp [coeff_one] at a b c0 c1 c2 c3 c4
    intro i
    fin_cases i <;> simp <;> omega
  exact ⟨all 5, few 6, ⟨hA, hW, hQ⟩, fun n hn => by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact all m, hV, few⟩

/-- The two letters. -/
inductive Letter
  | a
  | b
  deriving DecidableEq, Fintype

open Letter

/-- No two `b` stand next to each other in the word. -/
def Apart (w : List Letter) : Prop := ¬ [b, b] <:+: w

lemma apart_nil : Apart [] := by simp [Apart]

lemma apart_a (w : List Letter) : Apart (a :: w) ↔ Apart w := by
  simp [Apart, List.infix_cons_iff]

lemma apart_b : Apart [b] := by simp [Apart, List.infix_cons_iff]

lemma apart_ba (w : List Letter) : Apart (b :: a :: w) ↔ Apart w := by
  rw [← apart_a w]
  simp [Apart, List.infix_cons_iff]

lemma not_apart (w : List Letter) : ¬ Apart (b :: b :: w) := by
  simp [Apart, List.infix_cons_iff]

/-- The two pieces: `false` stands for `a` and `true` for `ba`. -/
def piece : Bool → List Letter
  | false => [a]
  | true => [b, a]

/-- The two ends: nothing or a single `b`. -/
def tail : Bool → List Letter
  | false => []
  | true => [b]

/-- Put the pieces and the end together. -/
def glue (p : List Bool × Bool) : List Letter := p.1.flatMap piece ++ tail p.2

/-- Cut a word into its pieces and its end. -/
def cut : List Letter → List Bool × Bool
  | [] => ([], false)
  | a :: w => (false :: (cut w).1, (cut w).2)
  | [b] => ([], true)
  | b :: a :: w => (true :: (cut w).1, (cut w).2)
  | b :: b :: _ => ([], false)

lemma cut_glue (p : List Bool × Bool) : cut (glue p) = p := by
  obtain ⟨l, e⟩ := p
  induction l with
  | nil => cases e <;> rfl
  | cons x l ih =>
    simp only [glue] at ih
    cases x <;> simp [glue, piece, cut, ih]

lemma apart_glue (p : List Bool × Bool) : Apart (glue p) := by
  obtain ⟨l, e⟩ := p
  induction l with
  | nil => cases e <;> [exact apart_nil; exact apart_b]
  | cons x l ih =>
    cases x <;> [exact (apart_a _).2 ih; exact (apart_ba _).2 ih]

lemma glue_cut (w : List Letter) (h : Apart w) : glue (cut w) = w := by
  induction w using cut.induct with
  | case1 => rfl
  | case2 w ih => simpa [cut, glue, piece] using ih ((apart_a w).1 h)
  | case3 => rfl
  | case4 w ih => simpa [cut, glue, piece] using ih ((apart_ba w).1 h)
  | case5 w => exact (not_apart w h).elim

/-- The words come apart in exactly one way: pieces `a` and `ba`, then nothing or a single `b`. -/
def words : {w : List Letter // Apart w} ≃ List Bool × Bool where
  toFun w := cut w.1
  invFun p := ⟨glue p, apart_glue p⟩
  left_inv w := Subtype.ext (glue_cut w.1 w.2)
  right_inv p := cut_glue p

lemma length_glue (p : List Bool × Bool) :
    (glue p).length = seqSize (fun x => (piece x).length) p.1 + (tail p.2).length := by
  simp [glue, seqSize, List.length_flatMap]

/-- The series of two objects. -/
lemma gf_two (s : Bool → ℕ) : IsClass s ∧ gf s = X ^ s false + X ^ s true := by
  refine ⟨fun n => inferInstance, ?_⟩
  ext n
  rw [gf, coeff_mk, number, Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter,
    Fintype.sum_bool, map_add, coeff_X_pow, coeff_X_pow, add_comm]
  simp only [eq_comm (a := n)]
  push_cast
  rfl

/-- The series of the words in which no two `b` are neighbours, by length. -/
noncomputable def apartSeries : ℤ⟦X⟧ := gf fun w : {w : List Letter // Apart w} => w.1.length

lemma apart_series : apartSeries * (1 - X - X ^ 2) = 1 + X := by
  obtain ⟨c, g⟩ := gf_two fun x => (piece x).length
  obtain ⟨c', g'⟩ := gf_two fun x => (tail x).length
  obtain ⟨d, -, e⟩ := Operations.sequences c (by decide)
  obtain ⟨p, q⟩ := Operations.pairs d c'
  have t := (Operations.transport (s := fun w : {w : List Letter // Apart w} => w.1.length) words
    (fun w => by
      rw [← length_glue]
      exact congrArg List.length (glue_cut w.1 w.2)) p).2
  rw [apartSeries, t, q, g']
  rw [g] at e
  simp only [piece, tail, List.length_cons, List.length_nil] at e ⊢
  linear_combination (1 + X) * e

/-- The series of all words over the two letters, by length. -/
lemma all_words : gf (fun w : List Letter => w.length) * (1 - 2 * X) = 1 := by
  have h (n : ℕ) : number (fun w : List Letter => w.length) n = 2 ^ n := by
    have : Nat.card (List.Vector Letter n) = 2 ^ n := by
      rw [Nat.card_eq_fintype_card, card_vector]
      rfl
    exact this
  have := (Invertible.invertible ℤ).2.2.2
  simp only [gf, h]
  push_cast
  rw [mul_comm]
  simpa using this

/-- The numerators of the four options. -/
noncomputable def above : Fin 4 → ℤ⟦X⟧ := ![1, 1, 1 + X, 1 + X]

/-- The denominators of the four options. -/
noncomputable def below : Fin 4 → ℤ⟦X⟧ := ![1 - 2 * X, 1 - X - X ^ 2, 1 - X - X ^ 2, 1 - 2 * X]

/-- Drill `dev.comb.genfun.operations.series-multiply/no-two-b`. The words over `a` and `b` in which no two
`b` stand next to each other have, by length, the series of option `2` and of no other option. Each option
is one well-defined series `F`, the solution of `F * below i = above i`. The words come apart in exactly
one way into pieces `a` and `ba` and an end that is empty or `b`, and this gives the series. There are
`1, 2, 3` words with `0, 1, 2` letters. On the options: `0` counts all words, `1` has the coefficient `1`
at `X`, and `3` has the coefficient `6` at `X²`. -/
theorem no_two_b :
    (∀ i, ∃! F, F * below i = above i) ∧
    (∀ i, apartSeries * below i = above i ↔ i = 2) ∧
    (∀ w, Apart w ↔ ∃ p : List Bool × Bool, w = p.1.flatMap piece ++ tail p.2) ∧
    (∀ p q : List Bool × Bool,
      p.1.flatMap piece ++ tail p.2 = q.1.flatMap piece ++ tail q.2 → p = q) ∧
    (coeff 0 apartSeries = 1 ∧ coeff 1 apartSeries = 2 ∧ coeff 2 apartSeries = 3) ∧
    gf (fun w : List Letter => w.length) * below 0 = above 0 ∧
    (∀ F, F * below 1 = above 1 → coeff 1 F = 1) ∧
    (∀ F, F * below 3 = above 3 → coeff 2 F = 6) := by
  have main := apart_series
  have small : coeff 0 apartSeries = 1 ∧ coeff 1 apartSeries = 2 ∧ coeff 2 apartSeries = 3 := by
    obtain ⟨a, b, c⟩ := one_by_one (N := 1 + X) 1 1 (by simpa using main)
    have c0 := c 0
    simp only [map_add, coeff_one, coeff_X] at a b c0
    norm_num at a b c0
    simp only [coeff_zero_eq_constantCoeff_apply]
    omega
  have o1 (F : ℤ⟦X⟧) (h : F * below 1 = above 1) : coeff 1 F = 1 := by
    obtain ⟨a, b, -⟩ := one_by_one (F := F) (N := 1) 1 1 (by simpa [above, below] using h)
    simp only [coeff_one] at a b
    norm_num at a b
    simpa [a] using b
  have line (F N : ℤ⟦X⟧) (h : F * (1 - 2 * X) = N) :=
    one_by_one (F := F) (N := N) 2 0 (by simpa using h)
  have o0 (F : ℤ⟦X⟧) (h : F * below 0 = above 0) : coeff 2 F = 4 := by
    obtain ⟨a, b, c⟩ := line F 1 h
    have c0 := c 0
    simp only [coeff_one] at a b c0
    norm_num at a b c0
    omega
  have o3 (F : ℤ⟦X⟧) (h : F * below 3 = above 3) : coeff 2 F = 6 := by
    obtain ⟨a, b, c⟩ := line F (1 + X) h
    have c0 := c 0
    simp only [map_add, coeff_one, coeff_X] at a b c0
    norm_num at a b c0
    omega
  refine ⟨fun i => ?_, fun i => ⟨fun h => ?_, by rintro rfl; exact main⟩, fun w => ⟨fun h =>
    ⟨cut w, (glue_cut w h).symm⟩, by rintro ⟨p, rfl⟩; exact apart_glue p⟩,
    fun p q h => words.symm.injective (Subtype.ext h), small, all_words, o1, o3⟩
  · obtain ⟨B, hB⟩ := ((Invertible.invertible ℤ).1 (below i)).2 ⟨1, by
      fin_cases i <;> simp [below]⟩
    exact ⟨above i * B, by linear_combination above i * hB, fun F hF => by
      linear_combination B * hF - F * hB⟩
  · fin_cases i
    · have := o0 _ h
      omega
    · have := o1 _ h
      omega
    · rfl
    · have := o3 _ h
      omega

/-! ### Can it be inverted? -/

/-- The four series of the drill on inverses. -/
noncomputable def candidate : Fin 4 → ℤ⟦X⟧ := ![1 + X + X ^ 2, 2 + X, X + X ^ 2, -1 + 5 * X]

/-- Drill `dev.comb.genfun.operations.series-multiply/which-have-inverses`. Options `0` and `3` have an
inverse with whole coefficients, options `1` and `2` have none. In general a series with whole coefficients
has one exactly if its first coefficient is `1` or `-1`. The first coefficients here are `1, 2, 0, -1`, and
an inverse of `2 + X` would need `2 * b₀ = 1`. -/
theorem which_have_inverses :
    (∀ i, (∃ B, candidate i * B = 1) ↔ i = 0 ∨ i = 3) ∧
    (∀ A : ℤ⟦X⟧, (∃ B, A * B = 1) ↔ coeff 0 A = 1 ∨ coeff 0 A = -1) ∧
    (∀ i, coeff 0 (candidate i) = ![1, 2, 0, -1] i) ∧
    (∀ B, candidate 1 * B = 1 → 2 * coeff 0 B = 1) := by
  have rule (A : ℤ⟦X⟧) : (∃ B, A * B = 1) ↔ coeff 0 A = 1 ∨ coeff 0 A = -1 := by
    rw [(Invertible.invertible ℤ).1 A, ← Int.isUnit_iff, isUnit_iff_exists_inv]
  have start (i : Fin 4) : coeff 0 (candidate i) = ![1, 2, 0, -1] i := by
    fin_cases i <;> simp [candidate]
    exact map_ofNat (constantCoeff (R := ℤ)) 2
  refine ⟨fun i => ?_, rule, start, fun B h => ?_⟩
  · rw [rule, start]
    fin_cases i <;> simp
  · have := Invertible.first_coefficient h
    rwa [start] at this

/-- Drill `dev.comb.genfun.operations.series-multiply/two-coefficients`. There is exactly one series `B` with
`B * (1 - 3X + 2X²) = 1`. Its coefficients are `b₀ = 1`, `b₁ = 3` and `bₙ₊₂ = 3 bₙ₊₁ - 2 bₙ`, so `b₂ = 7`
and `b₃ = 15`. -/
theorem two_coefficients :
    (∃! B : ℤ⟦X⟧, B * (1 - 3 * X + 2 * X ^ 2) = 1) ∧
    ∀ B : ℤ⟦X⟧, B * (1 - 3 * X + 2 * X ^ 2) = 1 →
      coeff 2 B = 7 ∧ coeff 3 B = 15 ∧ coeff 0 B = 1 ∧ coeff 1 B = 3 ∧
      ∀ n, coeff (n + 2) B = 3 * coeff (n + 1) B - 2 * coeff n B := by
  constructor
  · obtain ⟨B, hB⟩ := ((Invertible.invertible ℤ).1 (1 - 3 * X + 2 * X ^ 2)).2 ⟨1, by simp⟩
    exact ⟨B, by linear_combination hB, fun F hF => by linear_combination B * hF - F * hB⟩
  · intro B h
    obtain ⟨a, b, c⟩ := one_by_one (F := B) (N := 1) 3 (-2) (by
      simp only [map_neg, map_ofNat]
      linear_combination h)
    have c0 := c 0
    have c1 := c 1
    simp only [coeff_one] at a b c0 c1
    norm_num at a b c0 c1
    have r (n : ℕ) : coeff (n + 2) B = 3 * coeff (n + 1) B - 2 * coeff n B := by
      rw [c n, coeff_one, ite_eq_right (by omega)]
      ring
    simp only [coeff_zero_eq_constantCoeff_apply]
    exact ⟨by omega, by omega, by omega, by omega, r⟩

end Series

/-! ### Share out the factors -/

section Dice

open Polynomial

/-- The numbers on the four faces of a die, in no order, with repetitions. -/
def faces (d : Fin 4 → ℕ) : Multiset ℕ := univ.val.map d

lemma count_faces (d : Fin 4 → ℕ) (n : ℕ) : (faces d).count n = #{i | d i = n} := by
  rw [faces, Multiset.count_map, card_def, filter_val]
  simp only [eq_comm]

lemma coeff_iff (p q : ℤ[X]) : p = q ↔ ∀ n, p.coeff n = q.coeff n :=
  ⟨fun h _ => h ▸ rfl, fun h => AddMonoidAlgebra.ext (DFunLike.ext _ _ h)⟩

/-- Two dice carry the same numbers exactly if they have the same polynomial. -/
lemma faces_iff (c d : Fin 4 → ℕ) : faces c = faces d ↔ poly c = poly d := by
  rw [Multiset.ext, coeff_iff]
  refine forall_congr' fun n => ?_
  rw [count_faces, count_faces, poly, poly, coeff_powers, coeff_powers, Nat.cast_inj]

/-- Drill `dev.comb.genfun.operations.series-multiply/the-other-die`. Let `c` be a die with the numbers
`1, 2, 2, 3` and `d` any die with whole numbers at least `0` on its four faces. The two give every sum as
often as two ordinary dice exactly if `d` carries `1, 3, 3, 5`. Then the largest number on `d` is `5`, and
two of its faces carry a `3`. The factorisations of the explanation hold. -/
theorem the_other_die :
    (∀ c d : Fin 4 → ℕ, faces c = {1, 2, 2, 3} →
      ((∀ s, cases c d s = cases ![1, 2, 3, 4] ![1, 2, 3, 4] s) ↔ faces d = {1, 3, 3, 5})) ∧
    (∀ d : Fin 4 → ℕ, faces d = {1, 3, 3, 5} →
      univ.sup d = 5 ∧ (∃ i, d i = 5) ∧ #{i | d i = 3} = 2) ∧
    (X + X ^ 2 + X ^ 3 + X ^ 4 : ℤ[X]) = X * (1 + X) * (1 + X ^ 2) ∧
    (X + 2 * X ^ 2 + X ^ 3 : ℤ[X]) = X * (1 + X) ^ 2 ∧
    (X * (1 + X ^ 2) ^ 2 : ℤ[X]) = X + 2 * X ^ 3 + X ^ 5 := by
  have po : poly ![1, 2, 3, 4] = X * (1 + X) * (1 + X ^ 2) := by
    simp [poly, Fin.sum_univ_succ]; ring
  have pc : poly ![1, 2, 2, 3] = X * (1 + X) ^ 2 := by simp [poly, Fin.sum_univ_succ]; ring
  have pd : poly ![1, 3, 3, 5] = X * (1 + X ^ 2) ^ 2 := by simp [poly, Fin.sum_univ_succ]; ring
  refine ⟨fun c d hc => ?_, fun d hd => ?_, by ring, by ring, by ring⟩
  · have hc' : poly c = X * (1 + X) ^ 2 := by
      rw [← pc, ← faces_iff, hc]
      decide
    have ne : (X * (1 + X) ^ 2 : ℤ[X]) ≠ 0 := by
      intro h
      have := congrArg (eval 1) h
      norm_num at this
    have same : (∀ s, cases c d s = cases ![1, 2, 3, 4] ![1, 2, 3, 4] s) ↔
        poly c * poly d = poly ![1, 2, 3, 4] * poly ![1, 2, 3, 4] := by
      rw [coeff_iff]
      refine forall_congr' fun s => ?_
      rw [coeff_product, coeff_product, Nat.cast_inj]
    rw [same, hc', po, show (X * (1 + X) * (1 + X ^ 2) * (X * (1 + X) * (1 + X ^ 2)) : ℤ[X]) =
      X * (1 + X) ^ 2 * (X * (1 + X ^ 2) ^ 2) by ring, mul_right_inj' ne, ← pd, ← faces_iff]
    rw [show faces ![1, 3, 3, 5] = {1, 3, 3, 5} by decide]
  · have mem (n : ℕ) : n ∈ faces d ↔ ∃ i, d i = n := by
      simp only [faces, Multiset.mem_map, mem_val, mem_univ, true_and]
    have five : ∃ i, d i = 5 := (mem 5).1 (by rw [hd]; decide)
    refine ⟨le_antisymm (Finset.sup_le fun i _ => ?_) ?_, five, ?_⟩
    · have := (mem (d i)).2 ⟨i, rfl⟩
      rw [hd] at this
      simp at this
      omega
    · obtain ⟨i, hi⟩ := five
      exact hi ▸ le_sup (f := d) (mem_univ i)
    · rw [← count_faces, hd]
      decide

end Dice

end Arche.Drills.Items.SeriesMultiply
