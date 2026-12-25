import Arche.Lessons.Reciprocity.Squares
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-! Two problems on the counting of symbols: `x.nt.mutual.half-of-the-ones` and
`x.nt.mutual.neighbours`. -/

namespace Arche.Lessons.Next.N5Mutual.Counts

open Finset
open scoped Classical

/-- The Legendre symbol of a class. -/
noncomputable def χ (p : ℕ) [Fact p.Prime] (x : ZMod p) : ℤ := legendreSym p x.val

section symbol
variable {p : ℕ} [P : Fact p.Prime]

lemma χ_cast (a : ℤ) : χ p (a : ZMod p) = legendreSym p a := by
  unfold χ legendreSym
  congr 1
  push_cast
  exact ZMod.natCast_zmod_val _

lemma χ_natCast (a : ℕ) : χ p (a : ZMod p) = legendreSym p a := by
  exact_mod_cast χ_cast (p := p) (a : ℤ)

lemma χ_one_iff (x : ZMod p) : χ p x = 1 ↔ x ≠ 0 ∧ IsSquare x := by
  by_cases h : x = 0
  · simp [χ, h]
  · have nz : ((x.val : ℤ) : ZMod p) ≠ 0 := by simpa using h
    have e := legendreSym.eq_one_iff p nz
    rw [Int.cast_natCast, ZMod.natCast_zmod_val] at e
    change legendreSym p x.val = 1 ↔ _
    rw [e]
    exact (and_iff_right h).symm

lemma χ_values (x : ZMod p) (h : x ≠ 0) : χ p x = 1 ∨ χ p x = -1 :=
  legendreSym.eq_one_or_neg_one p (by simpa using h)

lemma χ_zero : χ p 0 = 0 := by simp [χ]

lemma χ_one : χ p 1 = 1 := (χ_one_iff 1).mpr ⟨one_ne_zero, 1, (one_mul 1).symm⟩

lemma χ_mul (x y : ZMod p) : χ p (x * y) = χ p x * χ p y := by
  have e := legendreSym.mul p x.val y.val
  rw [← χ_cast] at e
  push_cast at e
  rwa [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at e

/-- Cited from `nt.reciprocity.half`: each sign belongs to `(p - 1)/2` classes. -/
lemma half_each (o : Odd p) (ε : ℤ) (h : ε = 1 ∨ ε = -1) :
    #{x : ZMod p | χ p x = ε} = (p - 1) / 2 := by
  have plus : #{x : ZMod p | χ p x = 1} = (p - 1) / 2 := by
    rw [← (Reciprocity.Squares.half o).1]
    congr 1
    ext x
    simp [χ_one_iff, Reciprocity.Squares.S, Reciprocity.Squares.U]
  rcases h with rfl | rfl
  · exact plus
  · have total : #{x : ZMod p | χ p x = 1} + #{x : ZMod p | χ p x = -1} = p - 1 := by
      rw [← card_union_of_disjoint (disjoint_filter.mpr fun x _ e f => by rw [e] at f; norm_num at f)]
      have e : univ.filter (fun x : ZMod p => χ p x = 1) ∪ univ.filter (fun x => χ p x = -1) =
          univ.erase 0 := by
        ext x
        simp only [mem_union, mem_filter, mem_univ, true_and, mem_erase, and_true]
        exact ⟨by rintro (h | h) rfl <;> simp [χ_zero] at h, χ_values x⟩
      rw [e, card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
    have := Nat.odd_iff.mp o
    omega

end symbol

section two_primes
variable {p q : ℕ} [P : Fact p.Prime] [Q : Fact q.Prime]

/-- The class of `a` modulo `pq` corresponds to its classes modulo `p` and modulo `q`. -/
noncomputable def split (d : p ≠ q) : ZMod (p * q) ≃+* ZMod p × ZMod q :=
  ZMod.chineseRemainder ((Nat.coprime_primes P.out Q.out).mpr d)

lemma split_eq (d : p ≠ q) (a : ZMod (p * q)) : split d a = ((a.val : ZMod p), (a.val : ZMod q)) := by
  have : NeZero (p * q) := ⟨mul_ne_zero P.out.ne_zero Q.out.ne_zero⟩
  conv_lhs => rw [← ZMod.natCast_zmod_val a, map_natCast]
  rfl

/-- Step 1. -/
lemma signs (hp : Odd p) (hq : Odd q) (d : p ≠ q) [NeZero (p * q)] (ε δ : ℤ)
    (hε : ε = 1 ∨ ε = -1) (hδ : δ = 1 ∨ δ = -1) :
    #{a : ZMod (p * q) | legendreSym p a.val = ε ∧ legendreSym q a.val = δ} =
      (p - 1) / 2 * ((q - 1) / 2) := by
  rw [← half_each hp ε hε, ← half_each hq δ hδ, ← card_product]
  refine card_equiv (split d).toEquiv fun a => ?_
  change _ ↔ split d a ∈ _
  rw [split_eq, mem_product, mem_filter, mem_filter, mem_filter, χ_natCast, χ_natCast]
  simp

lemma jacobi_split (a : ℤ) : jacobiSym a (p * q : ℕ) = legendreSym p a * legendreSym q a := by
  have : NeZero p := ⟨P.out.ne_zero⟩
  have : NeZero q := ⟨Q.out.ne_zero⟩
  rw [jacobiSym.mul_right, jacobiSym.legendreSym.to_jacobiSym, jacobiSym.legendreSym.to_jacobiSym]

lemma symbol_values (p : ℕ) [Fact p.Prime] (a : ℤ) :
    legendreSym p a = 0 ∨ legendreSym p a = 1 ∨ legendreSym p a = -1 := by
  by_cases h : (a : ZMod p) = 0
  · exact Or.inl ((legendreSym.eq_zero_iff p a).mpr h)
  · exact Or.inr (legendreSym.eq_one_or_neg_one p h)

/-- Step 2: the symbol modulo `pq` is `1` for the pairs of signs `(1, 1)` and `(-1, -1)`. -/
lemma one_iff (a : ℤ) : jacobiSym a (p * q : ℕ) = 1 ↔
    legendreSym p a = 1 ∧ legendreSym q a = 1 ∨ legendreSym p a = -1 ∧ legendreSym q a = -1 := by
  rw [jacobi_split]
  rcases symbol_values p a with h | h | h <;> rcases symbol_values q a with k | k | k <;>
    rw [h, k] <;> norm_num

/-- Step 3: the squares with symbol `1` are the classes with the signs `(1, 1)`. -/
lemma square_iff (d : p ≠ q) (a : ZMod (p * q)) :
    (jacobiSym a.val (p * q : ℕ) = 1 ∧ IsSquare a) ↔
      legendreSym p a.val = 1 ∧ legendreSym q a.val = 1 := by
  rw [← χ_natCast, ← χ_natCast, χ_one_iff, χ_one_iff]
  constructor
  · rintro ⟨one, x, rfl⟩
    have e := split_eq d (x * x)
    rw [map_mul] at e
    have ep := congrArg Prod.fst e
    have eq := congrArg Prod.snd e
    simp only [Prod.fst_mul, Prod.snd_mul] at ep eq
    have nz : legendreSym p (x * x).val ≠ 0 ∧ legendreSym q (x * x).val ≠ 0 := by
      rcases (one_iff (p := p) (q := q) _).mp one with ⟨h, k⟩ | ⟨h, k⟩ <;> rw [h, k] <;> norm_num
    rw [Ne, Ne, legendreSym.eq_zero_iff, legendreSym.eq_zero_iff, Int.cast_natCast,
      Int.cast_natCast] at nz
    exact ⟨⟨nz.1, _, ep.symm⟩, ⟨nz.2, _, eq.symm⟩⟩
  · rintro ⟨⟨hp, u, hu⟩, ⟨hq, v, hv⟩⟩
    refine ⟨(one_iff _).mpr (Or.inl ⟨?_, ?_⟩), (split d).symm (u, v), ?_⟩
    · rw [← χ_natCast, χ_one_iff]; exact ⟨hp, u, hu⟩
    · rw [← χ_natCast, χ_one_iff]; exact ⟨hq, v, hv⟩
    · apply (split d).injective
      rw [map_mul, RingEquiv.apply_symm_apply, split_eq, hu, hv]
      rfl

/-- x.nt.mutual.half-of-the-ones.solution. For different odd primes `p` and `q` and `n = pq`: the
number of classes with symbol `1`, and the number of squares among them. -/
theorem halfOfTheOnes (hp : p ≠ 2) (hq : q ≠ 2) (d : p ≠ q) [NeZero (p * q)] :
    #{a : ZMod (p * q) | jacobiSym a.val (p * q : ℕ) = 1} = (p - 1) * (q - 1) / 2 ∧
    #{a : ZMod (p * q) | jacobiSym a.val (p * q : ℕ) = 1 ∧ IsSquare a} = (p - 1) * (q - 1) / 4 ∧
    #{a : ZMod (p * q) | jacobiSym a.val (p * q : ℕ) = 1} =
      2 * #{a : ZMod (p * q) | jacobiSym a.val (p * q : ℕ) = 1 ∧ IsSquare a} := by
  have op := P.out.odd_of_ne_two hp
  have oq := Q.out.odd_of_ne_two hq
  have ones : #{a : ZMod (p * q) | jacobiSym a.val (p * q : ℕ) = 1} =
      2 * ((p - 1) / 2 * ((q - 1) / 2)) := by
    simp_rw [one_iff]
    rw [filter_or, card_union_of_disjoint (disjoint_filter.mpr fun a _ e f => by
      rw [e.1] at f; norm_num at f), signs op oq d 1 1 (by simp) (by simp),
      signs op oq d (-1) (-1) (by simp) (by simp), two_mul]
  have squares : #{a : ZMod (p * q) | jacobiSym a.val (p * q : ℕ) = 1 ∧ IsSquare a} =
      (p - 1) / 2 * ((q - 1) / 2) := by
    simp_rw [square_iff d]
    exact signs op oq d 1 1 (by simp) (by simp)
  obtain ⟨k, hk⟩ := op
  obtain ⟨l, hl⟩ := oq
  have e : (p - 1) * (q - 1) = 4 * ((p - 1) / 2 * ((q - 1) / 2)) := by
    rw [show p - 1 = 2 * k by omega, show q - 1 = 2 * l by omega, Nat.mul_div_cancel_left _ two_pos,
      Nat.mul_div_cancel_left _ two_pos]
    ring
  rw [ones, squares, e]
  exact ⟨by omega, by omega, rfl⟩

end two_primes

/-- x.nt.mutual.half-of-the-ones.solution, the remark on `77 = 7 · 11`. -/
theorem seventySeven :
    #{a : ZMod (7 * 11) | jacobiSym a.val (7 * 11 : ℕ) = 1} = 30 ∧
    #{a : ZMod (7 * 11) | jacobiSym a.val (7 * 11 : ℕ) = 1 ∧ IsSquare a} = 15 := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  have h := halfOfTheOnes (p := 7) (q := 11) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h.1, h.2.1⟩

section neighbours
variable {p : ℕ} [P : Fact p.Prime]

lemma sum_χ (o : Odd p) : ∑ a : ZMod p, χ p a = 0 := (Reciprocity.Squares.half o).2.2.1

/-- Step 1: the sum of the symbols of `a(a + 1)` is `-1`. -/
lemma sum_products (o : Odd p) : ∑ a : ZMod p, χ p (a * (a + 1)) = -1 := by
  rw [← add_sum_erase _ _ (mem_univ (0 : ZMod p)), zero_mul, χ_zero, zero_add]
  have each : ∀ a ∈ univ.erase (0 : ZMod p), χ p (a * (a + 1)) = χ p (1 + a⁻¹) := by
    intro a ha
    have nz := (mem_erase.mp ha).1
    rw [show a * (a + 1) = a * a * (1 + a⁻¹) by field_simp, χ_mul,
      (χ_one_iff (a * a)).mpr ⟨mul_ne_zero nz nz, a, rfl⟩, one_mul]
  rw [sum_congr rfl each]
  -- `1 + a⁻¹` runs through all classes except `1`
  have run : ∑ a ∈ univ.erase (0 : ZMod p), χ p (1 + a⁻¹) = ∑ b ∈ univ.erase (1 : ZMod p), χ p b := by
    refine sum_bij' (fun a _ => 1 + a⁻¹) (fun b _ => (b - 1)⁻¹) ?_ ?_ ?_ ?_ ?_
    · intro a ha
      simpa using (mem_erase.mp ha).1
    · intro b hb
      simpa [sub_eq_zero] using (mem_erase.mp hb).1
    · intro a _; simp
    · intro b _; simp
    · intro a _; rfl
  rw [run, sum_erase_eq_sub (mem_univ _), sum_χ o, χ_one, zero_sub]

/-- The classes different from `0` and `-1`. -/
noncomputable def inner (p : ℕ) [Fact p.Prime] : Finset (ZMod p) := (univ.erase 0).erase (-1)

lemma mem_inner (a : ZMod p) : a ∈ inner p ↔ a ≠ 0 ∧ a + 1 ≠ 0 := by
  simp only [inner, mem_erase, mem_univ, and_true, ne_eq, eq_neg_iff_add_eq_zero]
  tauto

lemma sum_inner (f : ZMod p → ℤ) : ∑ a ∈ inner p, f a = ∑ a, f a - f 0 - f (-1) := by
  rw [inner, sum_erase_eq_sub (by simp), sum_erase_eq_sub (mem_univ _)]

/-- Step 2: `(1 + χ(a))(1 + χ(a + 1))` is `4` on the classes to be counted and `0` on the others. -/
lemma count_by_sum : 4 * (#{a : ZMod p | (a ≠ 0 ∧ IsSquare a) ∧ a + 1 ≠ 0 ∧ IsSquare (a + 1)} : ℤ) =
    ∑ a ∈ inner p, (1 + χ p a) * (1 + χ p (a + 1)) := by
  have e : ({a : ZMod p | (a ≠ 0 ∧ IsSquare a) ∧ a + 1 ≠ 0 ∧ IsSquare (a + 1)} : Finset _) =
      (inner p).filter fun a => χ p a = 1 ∧ χ p (a + 1) = 1 := by
    ext a
    simp only [mem_filter, mem_univ, true_and, mem_inner, χ_one_iff]
    tauto
  rw [e, card_filter]
  push_cast
  rw [mul_sum]
  refine sum_congr rfl fun a ha => ?_
  obtain ⟨h, k⟩ := (mem_inner a).mp ha
  rcases χ_values a h with u | u <;> rcases χ_values _ k with v | v <;> simp [u, v]

/-- Step 3: expand the product. -/
lemma expand (o : Odd p) :
    ∑ a ∈ inner p, (1 + χ p a) * (1 + χ p (a + 1)) = p - 4 - χ p (-1) := by
  have ones : ∑ _a ∈ inner p, (1 : ℤ) = p - 2 := by
    rw [sum_inner]
    simp [ZMod.card]
    ring
  have first : ∑ a ∈ inner p, χ p a = -χ p (-1) := by
    rw [sum_inner, sum_χ o, χ_zero]
    ring
  have second : ∑ a ∈ inner p, χ p (a + 1) = -1 := by
    have shift : ∑ a : ZMod p, χ p (a + 1) = ∑ a, χ p a :=
      Equiv.sum_comp (Equiv.addRight (1 : ZMod p)) (χ p)
    rw [sum_inner, shift, sum_χ o, zero_add, χ_one,
      neg_add_cancel, χ_zero]
    ring
  have both : ∑ a ∈ inner p, χ p a * χ p (a + 1) = -1 := by
    simp_rw [← χ_mul]
    rw [sum_inner, sum_products o, zero_mul, neg_add_cancel, mul_zero, χ_zero]
    ring
  have open_brackets (a : ZMod p) : (1 + χ p a) * (1 + χ p (a + 1)) =
      1 + χ p a + χ p (a + 1) + χ p a * χ p (a + 1) := by ring
  simp_rw [open_brackets]
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ones, first, second, both]
  ring

/-- x.nt.mutual.neighbours.solution. The sum of the hint, the number of classes `a` for which `a`
and `a + 1` are both nonzero squares, and its value in the two cases modulo `4`. -/
theorem neighbours (h : p ≠ 2) :
    (∑ a : ZMod p, legendreSym p (a * (a + 1)).val) = -1 ∧
    (#{a : ZMod p | (a ≠ 0 ∧ IsSquare a) ∧ a + 1 ≠ 0 ∧ IsSquare (a + 1)} : ℚ) =
      1 / 4 * (p - 4 - legendreSym p (-1)) ∧
    (p % 4 = 1 → (#{a : ZMod p | (a ≠ 0 ∧ IsSquare a) ∧ a + 1 ≠ 0 ∧ IsSquare (a + 1)} : ℚ) =
      (p - 5) / 4) ∧
    (p % 4 = 3 → (#{a : ZMod p | (a ≠ 0 ∧ IsSquare a) ∧ a + 1 ≠ 0 ∧ IsSquare (a + 1)} : ℚ) =
      (p - 3) / 4) := by
  have o := P.out.odd_of_ne_two h
  have minus : χ p (-1) = legendreSym p (-1) := by simpa using χ_cast (p := p) (-1)
  have c := (count_by_sum (p := p)).trans (expand o)
  rw [minus] at c
  have c' : 4 * (#{a : ZMod p | (a ≠ 0 ∧ IsSquare a) ∧ a + 1 ≠ 0 ∧ IsSquare (a + 1)} : ℚ) =
      p - 4 - legendreSym p (-1) := by exact_mod_cast c
  refine ⟨sum_products o, by linarith, fun e => ?_, fun e => ?_⟩
  · rw [legendreSym.at_neg_one h, ZMod.χ₄_nat_one_mod_four e] at c'
    push_cast at c'
    linarith
  · rw [legendreSym.at_neg_one h, ZMod.χ₄_nat_three_mod_four e] at c'
    push_cast at c'
    linarith

end neighbours

/-- x.nt.mutual.neighbours.solution, the remark on `p = 71`. -/
theorem seventyOne :
    #{a : ZMod 71 | (a ≠ 0 ∧ IsSquare a) ∧ a + 1 ≠ 0 ∧ IsSquare (a + 1)} = 17 := by
  have : Fact (Nat.Prime 71) := ⟨by norm_num⟩
  have h := (neighbours (p := 71) (by norm_num)).2.2.2 (by norm_num)
  norm_num at h
  exact_mod_cast h

/-- x.nt.mutual.half-of-the-ones.solution: the theorem `halfOfTheOnes` for all different odd primes,
and the remark `seventySeven`. -/
theorem halfOfTheOnesAndRemark : type_of% @halfOfTheOnes ∧ type_of% seventySeven :=
  ⟨@halfOfTheOnes, seventySeven⟩

/-- x.nt.mutual.neighbours.solution: the theorem `neighbours` for every odd prime, and the remark
`seventyOne`. -/
theorem neighboursAndRemark : type_of% @neighbours ∧ type_of% seventyOne :=
  ⟨@neighbours, seventyOne⟩

end Arche.Lessons.Next.N5Mutual.Counts
