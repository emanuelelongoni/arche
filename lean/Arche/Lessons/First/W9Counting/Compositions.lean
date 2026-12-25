import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

/-!
# Writing a number as an ordered sum

The sums with total `n` are matched with the sets of cuts in `{1, …, n - 1}`. Exchanging the cuts
and the other places (the joints) then counts the terms.
-/

namespace Arche.Lessons.First.W9Counting.Compositions

open Finset

/-- The ordered sums of positive whole numbers with total `n`. -/
def Sums (n : ℕ) : Type := {l : List ℕ // (∀ a ∈ l, 1 ≤ a) ∧ l.sum = n}

/-! ### Step 1: the sums are sets of cuts -/

/-- The cuts of a row of pieces that begins at the place `s`, from left to right:
`s + a₁`, `s + a₁ + a₂`, …, without the end of the row. -/
def cutsFrom : ℕ → List ℕ → List ℕ
  | _, [] => []
  | _, [_] => []
  | s, a :: b :: l => (s + a) :: cutsFrom (s + a) (b :: l)

/-- The lengths of the pieces from `s` to `n` when the cuts are given from left to right. -/
def pieces (n : ℕ) : ℕ → List ℕ → List ℕ
  | s, [] => [n - s]
  | s, c :: C => (c - s) :: pieces n c C

/-- The cuts of `a₁ + ⋯ + a_k` are the places `a₁ + ⋯ + a_j` with `1 ≤ j < k`. -/
theorem mem_cutsFrom (c : ℕ) : ∀ (l : List ℕ) (s : ℕ),
    c ∈ cutsFrom s l ↔ ∃ j, 1 ≤ j ∧ j < l.length ∧ c = s + (l.take j).sum
  | [], s => by simp [cutsFrom]
  | [a], s => by
    simp only [cutsFrom, List.not_mem_nil, List.length_singleton, false_iff]
    rintro ⟨j, h1, h2, -⟩
    omega
  | a :: b :: l, s => by
    rw [cutsFrom, List.mem_cons, mem_cutsFrom c (b :: l) (s + a)]
    constructor
    · rintro (rfl | ⟨j, h1, h2, h3⟩)
      · exact ⟨1, le_rfl, by simp, by simp⟩
      · exact ⟨j + 1, by omega, by simpa using h2, by simp [h3, add_assoc]⟩
    · rintro ⟨j, h1, h2, h3⟩
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · left; simpa using h3
      · exact Or.inr ⟨i, hi, by simpa using h2, by simpa [add_assoc] using h3⟩

/-- The cuts lie strictly between the two ends of the row and increase. -/
theorem cutsFrom_spec : ∀ (l : List ℕ) (s : ℕ), (∀ a ∈ l, 1 ≤ a) →
    (cutsFrom s l).Pairwise (· < ·) ∧ ∀ c ∈ cutsFrom s l, s < c ∧ c < s + l.sum
  | [], s, _ => by simp [cutsFrom]
  | [a], s, _ => by simp [cutsFrom]
  | a :: b :: l, s, h => by
    have ha : 1 ≤ a := h a (by simp)
    have hb : 1 ≤ b := h b (by simp)
    obtain ⟨h1, h2⟩ := cutsFrom_spec (b :: l) (s + a) (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rw [cutsFrom]
    refine ⟨List.pairwise_cons.2 ⟨fun c hc => (h2 c hc).1, h1⟩, ?_⟩
    intro c hc
    simp only [List.sum_cons] at h2 ⊢
    rcases List.mem_cons.1 hc with rfl | hc
    · omega
    · have := h2 c hc
      omega

/-- A sum with cuts at `|C|` places has `|C| + 1` terms. -/
theorem length_cutsFrom : ∀ (l : List ℕ) (s : ℕ), l ≠ [] → (cutsFrom s l).length + 1 = l.length
  | [], _, h => (h rfl).elim
  | [_], _, _ => rfl
  | a :: b :: l, s, _ => by
    rw [cutsFrom, List.length_cons, length_cutsFrom (b :: l) (s + a) (by simp)]
    rfl

/-- Cutting a row at the cuts of a sum gives back the sum. -/
theorem pieces_cutsFrom (n : ℕ) : ∀ (l : List ℕ) (s : ℕ), l ≠ [] → s + l.sum = n →
    pieces n s (cutsFrom s l) = l
  | [], _, h, _ => (h rfl).elim
  | [a], s, _, h => by
    simp only [List.sum_singleton] at h
    simp only [cutsFrom, pieces, List.cons.injEq, and_true]
    omega
  | a :: b :: l, s, _, h => by
    rw [cutsFrom, pieces, pieces_cutsFrom n (b :: l) (s + a) (by simp)
      (by rw [List.sum_cons] at h; omega)]
    simp

/-- The pieces between increasing cuts have positive lengths, fill the row, and have these cuts. -/
theorem pieces_spec (n : ℕ) : ∀ (C : List ℕ) (s : ℕ), s < n → C.Pairwise (· < ·) →
    (∀ c ∈ C, s < c ∧ c < n) →
    (∀ a ∈ pieces n s C, 1 ≤ a) ∧ s + (pieces n s C).sum = n ∧ cutsFrom s (pieces n s C) = C
  | [], s, hs, _, _ => by
    simp only [pieces, List.mem_singleton, forall_eq, List.sum_singleton, cutsFrom, and_true]
    omega
  | c :: C, s, hs, hC, h => by
    have hc := h c (by simp)
    obtain ⟨hC1, hC2⟩ := List.pairwise_cons.1 hC
    obtain ⟨h1, h2, h3⟩ := pieces_spec n C c hc.2 hC2
      (fun d hd => ⟨hC1 d hd, (h d (List.mem_cons_of_mem _ hd)).2⟩)
    have hcs : s + (c - s) = c := by omega
    refine ⟨?_, ?_, ?_⟩
    · intro a ha
      rcases List.mem_cons.1 ha with rfl | ha
      · omega
      · exact h1 a ha
    · rw [pieces, List.sum_cons]; omega
    · obtain ⟨b, l, hbl⟩ : ∃ b l, pieces n c C = b :: l := by cases C <;> exact ⟨_, _, rfl⟩
      rw [pieces, hbl, cutsFrom, hcs, ← hbl, h3]

theorem ne_nil {n : ℕ} (hn : 1 ≤ n) (l : Sums n) : l.1 ≠ [] := by
  intro h
  have := l.2.2
  rw [h, List.sum_nil] at this
  omega

/-- The set of cuts of a sum with total `n`, a subset of `{1, …, n - 1}`. -/
def cuts {n : ℕ} (l : Sums n) : (Icc 1 (n - 1)).powerset :=
  ⟨(cutsFrom 0 l.1).toFinset, by
    rw [mem_powerset]
    intro c hc
    have h := (cutsFrom_spec l.1 0 l.2.1).2 c (List.mem_toFinset.1 hc)
    rw [l.2.2] at h
    rw [mem_Icc]
    omega⟩

/-- `x.comb.tally.compositions.solution`, step 1: the sums with total `n` correspond to the subsets
of `{1, …, n - 1}`, by their cuts one way and by the lengths of the pieces the other way. -/
theorem cuts_bijective {n : ℕ} (hn : 1 ≤ n) : Function.Bijective (cuts (n := n)) := by
  constructor
  · intro l l' h
    have h0 : (cutsFrom 0 l.1).toFinset = (cutsFrom 0 l'.1).toFinset := congrArg Subtype.val h
    have h1 : cutsFrom 0 l.1 = cutsFrom 0 l'.1 :=
      (cutsFrom_spec l.1 0 l.2.1).1.eq_of_mem_iff (cutsFrom_spec l'.1 0 l'.2.1).1 fun c => by
        rw [← List.mem_toFinset, h0, List.mem_toFinset]
    have e := pieces_cutsFrom n l.1 0 (ne_nil hn l) (by rw [l.2.2, zero_add])
    have e' := pieces_cutsFrom n l'.1 0 (ne_nil hn l') (by rw [l'.2.2, zero_add])
    exact Subtype.ext (by rw [← e, ← e', h1])
  · rintro ⟨C, hC⟩
    rw [mem_powerset] at hC
    obtain ⟨h1, h2, h3⟩ := pieces_spec n (C.sort (· ≤ ·)) 0 hn (sortedLT_sort C).pairwise
      (fun c hc => by have := mem_Icc.1 (hC ((mem_sort _).1 hc)); omega)
    refine ⟨⟨pieces n 0 (C.sort (· ≤ ·)), h1, by omega⟩, Subtype.ext ?_⟩
    change (cutsFrom 0 (pieces n 0 (C.sort (· ≤ ·)))).toFinset = C
    rw [h3, sort_toFinset]

/-- The matching of step 1. -/
noncomputable def cutsEquiv {n : ℕ} (hn : 1 ≤ n) : Sums n ≃ (Icc 1 (n - 1)).powerset :=
  Equiv.ofBijective cuts (cuts_bijective hn)

/-- Part (a): there are `2 ^ (n - 1)` sums. -/
theorem card_sums {n : ℕ} (hn : 1 ≤ n) : Nat.card (Sums n) = 2 ^ (n - 1) := by
  rw [Nat.card_congr (cutsEquiv hn), Nat.card_eq_fintype_card, Fintype.card_coe, card_powerset,
    Nat.card_Icc, Nat.add_sub_cancel]

/-! ### Step 2: the exchange of cuts and joints -/

/-- A set `C` of cuts gives `|C| + 1` terms. -/
theorem length_eq {n : ℕ} (hn : 1 ≤ n) (l : Sums n) : l.1.length = (cuts l).1.card + 1 := by
  have h : (cuts l).1.card = (cutsFrom 0 l.1).length :=
    List.toFinset_card_of_nodup ((cutsFrom_spec l.1 0 l.2.1).1.imp fun h => h.ne)
  rw [h, length_cutsFrom l.1 0 (ne_nil hn l)]

/-- The exchange: the places without a cut become the cuts. -/
def exchange (n : ℕ) : Equiv.Perm (Icc 1 (n - 1)).powerset where
  toFun C := ⟨Icc 1 (n - 1) \ C.1, mem_powerset.2 sdiff_subset⟩
  invFun C := ⟨Icc 1 (n - 1) \ C.1, mem_powerset.2 sdiff_subset⟩
  left_inv C := Subtype.ext (Finset.sdiff_sdiff_eq_self (mem_powerset.1 C.2))
  right_inv C := Subtype.ext (Finset.sdiff_sdiff_eq_self (mem_powerset.1 C.2))

/-- The partner of a sum: it is cut exactly where the sum is not cut. This is a bijection of the
set of all sums with itself. -/
noncomputable def partner {n : ℕ} (hn : 1 ≤ n) : Equiv.Perm (Sums n) :=
  (cutsEquiv hn).trans ((exchange n).trans (cutsEquiv hn).symm)

theorem cuts_partner {n : ℕ} (hn : 1 ≤ n) (l : Sums n) :
    (cuts (partner hn l)).1 = Icc 1 (n - 1) \ (cuts l).1 :=
  congrArg Subtype.val ((cutsEquiv hn).apply_symm_apply (exchange n (cuts l)))

/-- A sum and its partner have `n + 1` terms together. -/
theorem length_add_partner {n : ℕ} (hn : 1 ≤ n) (l : Sums n) :
    l.1.length + (partner hn l).1.length = n + 1 := by
  have h := card_sdiff_add_card_eq_card (mem_powerset.1 (cuts l).2)
  rw [Nat.card_Icc] at h
  rw [length_eq hn, length_eq hn, cuts_partner]
  omega

/-- There are finitely many sums, by step 1 (for `n = 0` only the empty one). -/
noncomputable instance (n : ℕ) : Fintype (Sums n) :=
  if hn : 1 ≤ n then Fintype.ofEquiv _ (cutsEquiv hn).symm
  else
    ⟨{(⟨[], by simp, by simp; omega⟩ : Sums n)}, fun l => by
      refine mem_singleton.2 ?_
      apply Subtype.ext
      have h := l.2
      rcases hl : l.1 with _ | ⟨a, t⟩
      · rfl
      · rw [hl] at h
        have := h.1 a (by simp)
        have := h.2
        rw [List.sum_cons] at this
        omega⟩

/-- `x.comb.tally.compositions.solution`, step 2: `2 T = (n + 1) 2 ^ (n - 1)`. -/
theorem two_mul_terms {n : ℕ} (hn : 1 ≤ n) :
    2 * ∑ l : Sums n, l.1.length = (n + 1) * 2 ^ (n - 1) := by
  calc 2 * ∑ l : Sums n, l.1.length
      = ∑ l : Sums n, l.1.length + ∑ l : Sums n, (partner hn l).1.length := by
        rw [Equiv.sum_comp (partner hn) (fun l => l.1.length), two_mul]
    _ = ∑ _l : Sums n, (n + 1) := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun l _ => length_add_partner hn l
    _ = (n + 1) * 2 ^ (n - 1) := by
        rw [sum_const, card_univ, ← Nat.card_eq_fintype_card, card_sums hn, smul_eq_mul, mul_comm]

/-- Certifies `x.comb.tally.compositions.solution`: for every `n ≥ 1` there are `2 ^ (n - 1)`
ordered sums, and together they have `(n + 1) 2 ^ (n - 2)` terms. The exponent `n - 2` is an
integer, `-1` for `n = 1`. -/
theorem compositions {n : ℕ} (hn : 1 ≤ n) :
    Nat.card (Sums n) = 2 ^ (n - 1) ∧
    ((∑ l : Sums n, l.1.length : ℕ) : ℚ) = (n + 1) * 2 ^ ((n : ℤ) - 2) := by
  refine ⟨card_sums hn, ?_⟩
  have h : (2 : ℚ) * ((∑ l : Sums n, l.1.length : ℕ) : ℚ) = (n + 1) * 2 ^ (n - 1) := by
    exact_mod_cast two_mul_terms hn
  have e : (2 : ℚ) ^ (n - 1) = 2 * 2 ^ ((n : ℤ) - 2) := by
    rw [← zpow_natCast, ← zpow_one_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
    congr 1
    omega
  rw [e] at h
  linarith

/-- The case `n = 1`: one term. The case `n = 3` of the problem: eight terms. -/
theorem terms_one_three :
    ∑ l : Sums 1, l.1.length = 1 ∧ ∑ l : Sums 3, l.1.length = 8 := by
  have h1 := two_mul_terms (n := 1) le_rfl
  have h3 := two_mul_terms (n := 3) (by norm_num)
  norm_num at h1 h3
  omega

end Arche.Lessons.First.W9Counting.Compositions
