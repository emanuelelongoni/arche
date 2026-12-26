import Arche.Lessons.Next.N8Ordinals.Swallow
import Mathlib.Data.Set.Card

open Ordinal
open scoped Ordinal

namespace Arche.Lessons.Next.N8Ordinals.FiveSums

universe u

/-- The sums of three ordinals in the six orders. -/
def sums (a b c : Ordinal.{u}) : Set Ordinal.{u} :=
  {a + b + c, a + c + b, b + a + c, b + c + a, c + a + b, c + b + a}

lemma sums_swap (a b c : Ordinal.{u}) : sums a b c = sums b a c := by
  ext x; simp only [sums, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

lemma sums_swap' (a b c : Ordinal.{u}) : sums a b c = sums a c b := by
  ext x; simp only [sums, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

/-- Finitely many small ordinals in front of a power of `ω` disappear, as in Step 1. -/
lemma gone (k : ℕ) : (ω + k : Ordinal.{u}) + ω ^ 2 = ω ^ 2 := by
  rw [Swallow.swallow_iff]
  have : (ω + k : Ordinal.{u}) ≤ ω * 2 := by
    rw [← one_add_one_eq_two, mul_add, mul_one]
    exact add_le_add_right (natCast_lt_omega0 k).le _
  calc (ω + k : Ordinal.{u}) * ω ≤ ω * 2 * ω := mul_le_mul_left this _
    _ = ω ^ 2 := by
      rw [mul_assoc, show (2 : Ordinal.{u}) = (2 : ℕ) by norm_num,
        natCast_mul_omega0 (by norm_num), pow_two]

/-- Step 1. The six sums of the example, and that they are five different ones. -/
lemma example_five :
    sums (ω ^ 2) (ω + 1) (ω + 2 : Ordinal.{u}) =
      {ω ^ 2, ω ^ 2 + ω + 1, ω ^ 2 + ω + 2, ω ^ 2 + ω * 2 + 2, ω ^ 2 + ω * 2 + 1} ∧
    (sums (ω ^ 2) (ω + 1) (ω + 2 : Ordinal.{u})).ncard = 5 := by
  have g1 : (ω + 1 : Ordinal.{u}) + ω ^ 2 = ω ^ 2 := by simpa using gone 1
  have g2 : (ω + 2 : Ordinal.{u}) + ω ^ 2 = ω ^ 2 := by simpa using gone 2
  have o1 : (1 : Ordinal.{u}) + ω = ω := one_add_omega0
  have o2 : (2 : Ordinal.{u}) + ω = ω := by
    simpa using natCast_add_omega0 2
  have two : (ω * 2 : Ordinal.{u}) = ω + ω := by
    rw [← one_add_one_eq_two, mul_add, mul_one]
  have s1 : (ω ^ 2 + (ω + 1) + (ω + 2) : Ordinal.{u}) = ω ^ 2 + ω * 2 + 2 := by
    rw [two]; simp only [add_assoc]; rw [← add_assoc 1 ω 2, o1]
  have s2 : (ω ^ 2 + (ω + 2) + (ω + 1) : Ordinal.{u}) = ω ^ 2 + ω * 2 + 1 := by
    rw [two]; simp only [add_assoc]; rw [← add_assoc 2 ω 1, o2]
  have eq : sums (ω ^ 2) (ω + 1) (ω + 2 : Ordinal.{u}) =
      {ω ^ 2, ω ^ 2 + ω + 1, ω ^ 2 + ω + 2, ω ^ 2 + ω * 2 + 2, ω ^ 2 + ω * 2 + 1} := by
    have t1 : (ω + 1 + (ω + 2) + ω ^ 2 : Ordinal.{u}) = ω ^ 2 := by rw [add_assoc, g2, g1]
    have t2 : (ω + 2 + (ω + 1) + ω ^ 2 : Ordinal.{u}) = ω ^ 2 := by rw [add_assoc, g1, g2]
    have t3 : (ω ^ 2 + (ω + 1) : Ordinal.{u}) = ω ^ 2 + ω + 1 := (add_assoc _ _ _).symm
    have t4 : (ω ^ 2 + (ω + 2) : Ordinal.{u}) = ω ^ 2 + ω + 2 := (add_assoc _ _ _).symm
    unfold sums
    rw [s1, s2, t1, t2, g1, g2, t3, t4]
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  refine ⟨eq, ?_⟩
  rw [eq]
  -- the five sums in increasing order
  have l12 : (1 : Ordinal.{u}) < 2 := one_lt_two
  have h1 : (ω ^ 2 : Ordinal.{u}) < ω ^ 2 + ω + 1 := by
    rw [add_assoc]; exact lt_add_of_pos_right _ (omega0_pos.trans_le le_self_add)
  have h2 : (ω ^ 2 + ω + 1 : Ordinal.{u}) < ω ^ 2 + ω + 2 := (add_lt_add_iff_left _).mpr l12
  have h3 : (ω ^ 2 + ω + 2 : Ordinal.{u}) < ω ^ 2 + ω * 2 + 1 := by
    rw [two, ← add_assoc]
    refine lt_of_lt_of_le ((add_lt_add_iff_left _).mpr ?_) le_self_add
    simp
  have h4 : (ω ^ 2 + ω * 2 + 1 : Ordinal.{u}) < ω ^ 2 + ω * 2 + 2 :=
    (add_lt_add_iff_left _).mpr l12
  rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem,
    Set.ncard_pair h4.ne']
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨(h3.trans h4).ne, h3.ne⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨h2.ne, (h2.trans (h3.trans h4)).ne, (h2.trans h3).ne⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨h1.ne, (h1.trans h2).ne, (h1.trans (h2.trans (h3.trans h4))).ne,
      (h1.trans (h2.trans h3)).ne⟩

/-- A set covered by a list of five has at most five members. -/
lemma at_most {S : Set Ordinal.{u}} (x₁ x₂ x₃ x₄ x₅ : Ordinal.{u})
    (h : S ⊆ {x₁, x₂, x₃, x₄, x₅}) : S.ncard ≤ 5 := by
  classical
  calc S.ncard ≤ ((({x₁, x₂, x₃, x₄, x₅} : Finset Ordinal.{u})) : Set Ordinal.{u}).ncard :=
        Set.ncard_le_ncard (by simpa using h) (Finset.finite_toSet _)
    _ = ({x₁, x₂, x₃, x₄, x₅} : Finset Ordinal.{u}).card := Set.ncard_coe_finset _
    _ ≤ 5 := Finset.card_le_five

/-- Step 2. If one summand is `0`, only two orders matter. -/
lemma with_zero (b c : Ordinal.{u}) : (sums 0 b c).ncard ≤ 5 := by
  apply at_most (b + c) (c + b) (c + b) (c + b) (c + b)
  intro x
  simp only [sums, zero_add, add_zero, Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

/-- `d` is the first exponent of the normal form of `x`: `x = ω ^ d * n + r` with an integer
`n ≥ 1` and `r < ω ^ d`. -/
def First (d x : Ordinal.{u}) : Prop :=
  ∃ (n : ℕ) (r : Ordinal.{u}), 1 ≤ n ∧ r < ω ^ d ∧ x = ω ^ d * n + r

/-- Every positive ordinal has a first exponent, by division with remainder. -/
lemma exists_first {x : Ordinal.{u}} (hx : x ≠ 0) : ∃ d, First d x := by
  have pos : ω ^ log ω x ≠ 0 := (opow_pos _ omega0_pos).ne'
  obtain ⟨n, hn⟩ := lt_omega0.mp (div_opow_log_lt x one_lt_omega0)
  refine ⟨log ω x, n, x % ω ^ log ω x, ?_, mod_lt _ pos, ?_⟩
  · have := (Ordinal.div_pos pos).mpr (opow_log_le_self ω hx)
    rw [hn] at this
    exact_mod_cast this
  · rw [← hn, div_add_mod]

/-- Step 2. A summand with a smaller first exponent disappears in front of a larger one. -/
lemma disappears {d e x y : Ordinal.{u}} (hx : First d x) (hy : First e y) (h : d < e) :
    x + y = y := by
  obtain ⟨n, r, -, hr, rfl⟩ := hx
  obtain ⟨m, s, hm, -, rfl⟩ := hy
  rw [Swallow.swallow_iff]
  have le : ω ^ d * n + r ≤ ω ^ d * (n + 1 : ℕ) := by
    rw [Nat.cast_succ, mul_add_one]
    exact add_le_add_right hr.le _
  calc (ω ^ d * n + r) * ω ≤ ω ^ d * (n + 1 : ℕ) * ω := mul_le_mul_left le _
    _ = ω ^ (d + 1) := by
      rw [mul_assoc, natCast_mul_omega0 (Nat.succ_pos n), opow_add_one]
    _ ≤ ω ^ e := (opow_le_opow_iff_right one_lt_omega0).mpr (Order.add_one_le_of_lt h)
    _ = ω ^ e * (1 : ℕ) := by simp
    _ ≤ ω ^ e * m := mul_le_mul_right (by exact_mod_cast hm) _
    _ ≤ ω ^ e * m + s := le_self_add

/-- Step 3. Only `a` has the largest first exponent. -/
lemma one_largest {d e f a b c : Ordinal.{u}} (ha : First d a) (hb : First e b) (hc : First f c)
    (he : e < d) (hf : f < d) : (sums a b c).ncard ≤ 5 := by
  have ba := disappears hb ha he
  have ca := disappears hc ha hf
  apply at_most a (a + b) (a + c) (a + b + c) (a + c + b)
  have bca : b + c + a = a := by rw [add_assoc, ca, ba]
  have cba : c + b + a = a := by rw [add_assoc, ba, ca]
  intro x
  simp only [sums, ba, ca, bca, cba, Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

/-- Step 4. Exactly `a` and `b` have the largest first exponent. -/
lemma two_largest {d f a b c : Ordinal.{u}} (ha : First d a) (hb : First d b) (hc : First f c)
    (hf : f < d) : (sums a b c).ncard ≤ 5 := by
  have ca := disappears hc ha hf
  have cb := disappears hc hb hf
  apply at_most (a + b) (b + a) (a + b + c) (b + a + c) (b + a + c)
  have acb : a + c + b = a + b := by rw [add_assoc, cb]
  have bca : b + c + a = b + a := by rw [add_assoc, ca]
  intro x
  simp only [sums, ca, cb, acb, bca, Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

/-- Step 5. A rest in front of `ω ^ d * n` disappears, by Step 2 or because it is `0`. -/
lemma rest {d r : Ordinal.{u}} (hr : r < ω ^ d) {n : ℕ} (hn : 1 ≤ n) :
    r + ω ^ d * n = ω ^ d * n := by
  rcases eq_or_ne r 0 with rfl | h0
  · rw [zero_add]
  obtain ⟨e, he⟩ := exists_first h0
  have hd : First d (ω ^ d * n) := ⟨n, 0, hn, opow_pos _ omega0_pos, by simp⟩
  refine disappears he hd ?_
  obtain ⟨m, s, hm, -, rfl⟩ := he
  refine (opow_lt_opow_iff_right one_lt_omega0).mp (lt_of_le_of_lt ?_ hr)
  calc ω ^ e = ω ^ e * (1 : ℕ) := by simp
    _ ≤ ω ^ e * m := mul_le_mul_right (by exact_mod_cast hm) _
    _ ≤ ω ^ e * m + s := le_self_add

/-- Step 5. The sum in one order keeps only the rest of the last summand. -/
lemma keep_last {d r s t : Ordinal.{u}} (hr : r < ω ^ d) (hs : s < ω ^ d) {l m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (ω ^ d * l + r) + (ω ^ d * m + s) + (ω ^ d * n + t) = ω ^ d * (l + m + n : ℕ) + t := by
  have h1 : (ω ^ d * l + r) + (ω ^ d * m + s) = ω ^ d * (l + m : ℕ) + s := by
    rw [add_assoc, ← add_assoc r, rest hr hm, ← add_assoc, ← mul_add, ← Nat.cast_add]
  rw [h1, add_assoc, ← add_assoc s, rest hs hn, ← add_assoc, ← mul_add, ← Nat.cast_add]

/-- Step 5. All three have the same first exponent. -/
lemma three_largest {d a b c : Ordinal.{u}} (ha : First d a) (hb : First d b) (hc : First d c) :
    (sums a b c).ncard ≤ 5 := by
  obtain ⟨l, r, hl, hr, rfl⟩ := ha
  obtain ⟨m, s, hm, hs, rfl⟩ := hb
  obtain ⟨n, t, hn, ht, rfl⟩ := hc
  apply at_most (ω ^ d * (l + m + n : ℕ) + r) (ω ^ d * (l + m + n : ℕ) + s)
    (ω ^ d * (l + m + n : ℕ) + t) (ω ^ d * (l + m + n : ℕ) + t) (ω ^ d * (l + m + n : ℕ) + t)
  have p1 : l + n + m = l + m + n := by omega
  have p2 : m + l + n = l + m + n := by omega
  have p3 : m + n + l = l + m + n := by omega
  have p4 : n + l + m = l + m + n := by omega
  have p5 : n + m + l = l + m + n := by omega
  intro x
  simp only [sums, keep_last hr hs hm hn, keep_last hr ht hn hm, keep_last hs hr hl hn,
    keep_last hs ht hn hl, keep_last ht hr hl hm, keep_last ht hs hm hl, p1, p2, p3, p4, p5,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

/-- Steps 3 to 5 together, when the first exponents are in falling order. -/
lemma ordered {d e f a b c : Ordinal.{u}} (ha : First d a) (hb : First e b) (hc : First f c)
    (he : e ≤ d) (hf : f ≤ e) : (sums a b c).ncard ≤ 5 := by
  rcases he.lt_or_eq with he | rfl
  · exact one_largest ha hb hc he (hf.trans_lt he)
  rcases hf.lt_or_eq with hf | rfl
  · exact two_largest ha hb hc hf
  · exact three_largest ha hb hc

/-- Part (b), by the cases of the largest first exponent. -/
lemma never_six (a b c : Ordinal.{u}) : (sums a b c).ncard ≤ 5 := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact with_zero b c
  rcases eq_or_ne b 0 with rfl | hb
  · rw [sums_swap]; exact with_zero a c
  rcases eq_or_ne c 0 with rfl | hc
  · rw [sums_swap', sums_swap]; exact with_zero a b
  obtain ⟨d, hd⟩ := exists_first ha
  obtain ⟨e, he⟩ := exists_first hb
  obtain ⟨f, hf⟩ := exists_first hc
  rcases le_total e d with h1 | h1 <;> rcases le_total f e with h2 | h2 <;>
    rcases le_total f d with h3 | h3
  · exact ordered hd he hf h1 h2
  · exact ordered hd he hf h1 h2
  · rw [sums_swap']; exact ordered hd hf he h3 h2
  · rw [sums_swap', sums_swap]; exact ordered hf hd he h3 h1
  · rw [sums_swap]; exact ordered he hd hf h1 h3
  · rw [sums_swap, sums_swap']; exact ordered he hf hd h2 h3
  · rw [sums_swap, sums_swap', sums_swap]; exact ordered hf he hd h2 h1
  · rw [sums_swap, sums_swap', sums_swap]; exact ordered hf he hd h2 h1

/-- **x.logic.ordinals.five-sums.solution.** Part (a): the sums are the five that are named, and
these are different. Part (b): there are never six different sums. -/
theorem five_sums :
    (sums (ω ^ 2) (ω + 1) (ω + 2 : Ordinal.{u}) =
        {ω ^ 2, ω ^ 2 + ω + 1, ω ^ 2 + ω + 2, ω ^ 2 + ω * 2 + 2, ω ^ 2 + ω * 2 + 1} ∧
      (sums (ω ^ 2) (ω + 1) (ω + 2 : Ordinal.{u})).ncard = 5) ∧
    ∀ a b c : Ordinal.{u}, (sums a b c).ncard ≤ 5 :=
  ⟨example_five, never_six⟩

end Arche.Lessons.Next.N8Ordinals.FiveSums
