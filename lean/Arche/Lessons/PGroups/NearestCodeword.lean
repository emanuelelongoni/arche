import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Monotone.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic

set_option autoImplicit false

/-!
Block codes over an arbitrary finite alphabet, nearest codewords and the symmetric channel.
The Hamming distance is counted here directly, and its triangle inequality is proved letter by
letter, as in the prose.
-/

namespace Arche.Lessons.PGroups.NearestCodeword

open Finset

universe u

variable {A : Type u} [DecidableEq A] {n : ℕ}

/-- grp.pgroups.block-code: the number of positions in which two words differ. -/
def dist (u v : Fin n → A) : ℕ := (univ.filter fun i => u i ≠ v i).card

/-- grp.pgroups.block-code: the number `δ` is a lower bound for the distances of different
codewords, and some two codewords attain it. -/
def IsMinDist (C : Set (Fin n → A)) (δ : ℕ) : Prop :=
  (∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → δ ≤ dist c c') ∧ ∃ c ∈ C, ∃ c' ∈ C, c ≠ c' ∧ dist c c' = δ

/-- grp.pgroups.nearest-codeword-decoding: `c` is a nearest codeword to `w`. -/
def IsNearest (C : Set (Fin n → A)) (w c : Fin n → A) : Prop :=
  c ∈ C ∧ ∀ c' ∈ C, dist c w ≤ dist c' w

/-- grp.pgroups.unique-near-codeword.proof · triangle -/
theorem triangle (u v w : Fin n → A) :
    dist u v ≤ dist u w + dist w v ∧ dist u v = dist v u := by
  constructor
  · have letters : (univ.filter fun i => u i ≠ v i) ⊆
        (univ.filter fun i => u i ≠ w i) ∪ (univ.filter fun i => w i ≠ v i) := by
      intro i hi
      have hne := (mem_filter.mp hi).2
      by_cases h : u i = w i
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ i, fun h' => hne (h.trans h')⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ i, h⟩)
    exact (card_le_card letters).trans (card_union_le _ _)
  · unfold dist
    congr 1
    ext i
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨Ne.symm, Ne.symm⟩

/-- grp.pgroups.unique-near-codeword.proof · push -/
theorem push {C : Set (Fin n → A)} {δ : ℕ} (hδ : IsMinDist C δ) {w c c' : Fin n → A}
    (hc : c ∈ C) (hc' : c' ∈ C) (ne : c' ≠ c) (near : (dist c w : ℝ) < δ / 2) :
    (δ : ℝ) / 2 < dist c' w := by
  have far : (δ : ℝ) ≤ dist c c' := by exact_mod_cast hδ.1 c hc c' hc' ne.symm
  have tri : (dist c c' : ℝ) ≤ dist c w + dist c' w := by
    have h := (triangle c c' w).1
    rw [(triangle w c' w).2] at h
    exact_mod_cast h
  linarith

/-- grp.pgroups.unique-near-codeword.proof: both parts, over any alphabet. The existence of two
codewords is part of `IsMinDist`. -/
theorem unique_near_codeword {C : Set (Fin n → A)} {δ : ℕ} (hδ : IsMinDist C δ)
    (w : Fin n → A) :
    (∀ c ∈ C, ∀ c' ∈ C, (dist c w : ℝ) < δ / 2 → (dist c' w : ℝ) < δ / 2 → c = c') ∧
    (∀ c ∈ C, (dist c w : ℝ) < δ / 2 → IsNearest C w c ∧ ∀ c', IsNearest C w c' → c' = c) := by
  -- unique
  have unique : ∀ c ∈ C, ∀ c' ∈ C, (dist c w : ℝ) < δ / 2 → (dist c' w : ℝ) < δ / 2 →
      c = c' := by
    intro c hc c' hc' h h'
    by_contra ne
    exact lt_asymm h' (push hδ hc hc' (Ne.symm ne) h)
  -- nearest
  have nearest : ∀ c ∈ C, (dist c w : ℝ) < δ / 2 →
      IsNearest C w c ∧ ∀ c', IsNearest C w c' → c' = c := by
    intro c hc h
    have closer : ∀ c' ∈ C, c' ≠ c → dist c w < dist c' w := by
      intro c' hc' ne
      exact_mod_cast h.trans (push hδ hc hc' ne h)
    refine ⟨⟨hc, fun c' hc' => ?_⟩, fun c' hc' => ?_⟩
    · by_cases ne : c' = c
      · rw [ne]
      · exact (closer c' hc' ne).le
    · by_contra ne
      exact absurd (hc'.2 c hc) (not_le.mpr (closer c' hc'.1 ne))
  exact ⟨unique, nearest⟩

/-- grp.pgroups.unique-near-codeword, closing paragraph: `{0000, 1111}` has minimum distance `4`,
the word `0011` is at distance exactly `2` from both codewords, so both are nearest and no codeword
is closer than `δ/2`. -/
theorem strict_bound_needed :
    let C : Set (Fin 4 → Fin 2) := {![0, 0, 0, 0], ![1, 1, 1, 1]}
    let w : Fin 4 → Fin 2 := ![0, 0, 1, 1]
    IsMinDist C 4 ∧ (∀ c ∈ C, dist c w = 2) ∧ (∀ c ∈ C, IsNearest C w c) ∧
      ¬ ∃ c ∈ C, (dist c w : ℝ) < (4 : ℕ) / 2 := by
  intro C w
  have d01 : dist (![0, 0, 0, 0] : Fin 4 → Fin 2) ![1, 1, 1, 1] = 4 := by decide
  have d0 : dist (![0, 0, 0, 0] : Fin 4 → Fin 2) w = 2 := by decide
  have d1 : dist (![1, 1, 1, 1] : Fin 4 → Fin 2) w = 2 := by decide
  have ne : (![0, 0, 0, 0] : Fin 4 → Fin 2) ≠ ![1, 1, 1, 1] := by decide
  have both : ∀ c ∈ C, dist c w = 2 := by
    rintro c (rfl | rfl)
    · exact d0
    · exact d1
  refine ⟨⟨?_, _, Or.inl rfl, _, Or.inr rfl, ne, d01⟩, both, ?_, ?_⟩
  · rintro c (rfl | rfl) c' (rfl | rfl) h
    · exact absurd rfl h
    · exact d01.ge
    · rw [(triangle _ _ w).2]; exact d01.ge
    · exact absurd rfl h
  · intro c hc
    exact ⟨hc, fun c' hc' => by rw [both c hc, both c' hc']⟩
  · rintro ⟨c, hc, h⟩
    rw [both c hc] at h
    norm_num at h

/-- grp.pgroups.correct-one-or-detect-two.proof · correct, for every minimum distance `δ ≥ 3` -/
theorem correct_one {C : Set (Fin n → A)} {δ : ℕ} (hδ : IsMinDist C δ) (three : 3 ≤ δ)
    {c w : Fin n → A} (hc : c ∈ C) (one : dist c w ≤ 1) :
    IsNearest C w c ∧ ∀ c', IsNearest C w c' → c' = c := by
  have small : (dist c w : ℝ) < δ / 2 := by
    have h1 : (dist c w : ℝ) ≤ 1 := by exact_mod_cast one
    have h3 : (3 : ℝ) ≤ δ := by exact_mod_cast three
    linarith
  exact (unique_near_codeword hδ w).2 c hc small

/-- grp.pgroups.correct-one-or-detect-two.proof · detect, for every minimum distance `δ ≥ 3` -/
theorem detect_two {C : Set (Fin n → A)} {δ : ℕ} (hδ : IsMinDist C δ) (three : 3 ≤ δ)
    {c w : Fin n → A} (hc : c ∈ C) (lo : 1 ≤ dist c w) (hi : dist c w ≤ 2) : w ∉ C := by
  have ne : c ≠ w := by
    rintro rfl
    have : dist c c = 0 := by simp [dist]
    omega
  intro hw
  have := hδ.1 c hc w hw ne
  omega

/-- grp.pgroups.correct-one-or-detect-two.proof · between: the word with the letters of `c'` in
two of the three places `i, j, k` and the letters of `c` elsewhere. -/
theorem between {c c' : Fin n → A} (h : dist c c' = 3) :
    ∃ i j k : Fin n, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      (univ.filter fun l => c l ≠ c' l) = {i, j, k} ∧
      dist c (fun l => if l = i ∨ l = j then c' l else c l) = 2 ∧
      dist c' (fun l => if l = i ∨ l = j then c' l else c l) = 1 := by
  obtain ⟨i, j, k, ij, ik, jk, places⟩ := card_eq_three.mp h
  have differ (l : Fin n) : c l ≠ c' l ↔ l = i ∨ l = j ∨ l = k := by
    have := Finset.ext_iff.mp places l
    simpa using this
  refine ⟨i, j, k, ij, ik, jk, places, ?_, ?_⟩
  · have fromC : (univ.filter fun l => c l ≠ if l = i ∨ l = j then c' l else c l) = {i, j} := by
      ext l
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      by_cases hl : l = i ∨ l = j
      · rw [ite_eq_left hl]
        exact ⟨fun _ => hl, fun _ => (differ l).mpr (hl.elim Or.inl fun h => Or.inr (Or.inl h))⟩
      · rw [ite_eq_right hl]
        exact ⟨fun h => absurd rfl h, fun h => absurd h hl⟩
    unfold dist
    rw [fromC, card_pair ij]
  · have fromC' : (univ.filter fun l => c' l ≠ if l = i ∨ l = j then c' l else c l) = {k} := by
      ext l
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      by_cases hl : l = i ∨ l = j
      · rw [ite_eq_left hl]
        refine ⟨fun h => absurd rfl h, fun h => ?_⟩
        subst h
        rcases hl with h | h
        · exact absurd h.symm ik
        · exact absurd h.symm jk
      · rw [ite_eq_right hl]
        constructor
        · intro h
          rcases (differ l).mp (Ne.symm h) with h | h | h
          · exact absurd (Or.inl h) hl
          · exact absurd (Or.inr h) hl
          · exact h
        · intro h
          exact Ne.symm ((differ l).mpr (Or.inr (Or.inr h)))
    unfold dist
    rw [fromC', card_singleton]

/-- grp.pgroups.correct-one-or-detect-two.proof: the three parts. A decoding rule is any function
to `Option C`, with `none` for the report of an error. -/
theorem correct_one_or_detect_two {C : Set (Fin n → A)} (hC : IsMinDist C 3) :
    (∀ c ∈ C, ∀ w, dist c w ≤ 1 → IsNearest C w c ∧ ∀ c', IsNearest C w c' → c' = c) ∧
    (∀ c ∈ C, ∀ w, 1 ≤ dist c w → dist c w ≤ 2 → w ∉ C) ∧
    (∀ D : (Fin n → A) → Option C,
      (∀ (b : C) (v : Fin n → A), dist b.1 v ≤ 1 → D v = some b) →
      ∃ (c : C) (w : Fin n → A), dist c.1 w = 2 ∧ ∃ c' : C, D w = some c' ∧ c' ≠ c) := by
  refine ⟨fun c hc w h => correct_one hC le_rfl hc h,
    fun c hc w lo hi => detect_two hC le_rfl hc lo hi, fun D corrects => ?_⟩
  obtain ⟨c, hc, c', hc', ne, three⟩ := hC.2
  obtain ⟨i, j, k, -, -, -, -, two, one⟩ := between three
  -- forced
  exact ⟨⟨c, hc⟩, _, two, ⟨c', hc'⟩, corrects ⟨c', hc'⟩ _ one.le,
    fun h => ne (congrArg Subtype.val h).symm⟩

/-- grp.pgroups.correct-one-or-detect-two: part 3 applies to every nearest-codeword decoder,
because by part 1 such a decoder corrects every single error. -/
theorem nearest_decoder_corrects {C : Set (Fin n → A)} (hC : IsMinDist C 3)
    (D : (Fin n → A) → Option C)
    (decodes : ∀ (v : Fin n → A) (b : C), (IsNearest C v b.1 ∧ ∀ c', IsNearest C v c' → c' = b.1) →
      D v = some b) :
    ∃ (c : C) (w : Fin n → A), dist c.1 w = 2 ∧ ∃ c' : C, D w = some c' ∧ c' ≠ c :=
  (correct_one_or_detect_two hC).2.2 D fun b v h => decodes v b (correct_one hC le_rfl b.2 h)

/-! ### The symmetric channel -/

section Channel

variable [Fintype A]

/-- grp.pgroups.symmetric-channel: the probability that the letter `a` arrives as `b`. -/
noncomputable def letter (A : Type u) [DecidableEq A] [Fintype A] (p : ℝ) (a b : A) : ℝ :=
  if b = a then 1 - p else p / (Fintype.card A - 1)

/-- grp.pgroups.symmetric-channel: the letters are independent, so the probability of a word is a
product. -/
noncomputable def prob (p : ℝ) (c w : Fin n → A) : ℝ := ∏ i, letter A p (c i) (w i)

/-- grp.pgroups.symmetric-channel: the probabilities of one letter add up to `1`. -/
theorem letter_sum (two : 2 ≤ Fintype.card A) (p : ℝ) (a : A) : ∑ b, letter A p a b = 1 := by
  have q1 : (0 : ℝ) < Fintype.card A - 1 := by
    have : (2 : ℝ) ≤ Fintype.card A := by exact_mod_cast two
    linarith
  have wrong : ∑ b ∈ univ.erase a, letter A p a b =
      (Fintype.card A - 1) * (p / (Fintype.card A - 1)) := by
    have value : ∀ b ∈ univ.erase a, letter A p a b = p / (Fintype.card A - 1) :=
      fun b hb => ite_eq_right (ne_of_mem_erase hb)
    rw [sum_congr rfl value, sum_const,
      card_erase_of_mem (mem_univ a), card_univ, nsmul_eq_mul, Nat.cast_sub (by omega),
      Nat.cast_one]
  rw [← add_sum_erase univ _ (mem_univ a), wrong, letter, ite_eq_left rfl]
  field_simp
  ring

/-- grp.pgroups.symmetric-channel: the probabilities of the words that can arrive add up to `1`,
and for `0 ≤ p ≤ 1` none is negative. -/
theorem prob_sum (two : 2 ≤ Fintype.card A) (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1)
    (c : Fin n → A) : (∀ w, 0 ≤ prob p c w) ∧ ∑ w, prob p c w = 1 := by
  constructor
  · intro w
    refine prod_nonneg fun i _ => ?_
    have : (2 : ℝ) ≤ Fintype.card A := by exact_mod_cast two
    unfold letter
    split_ifs
    · linarith
    · exact div_nonneg h0 (by linarith)
  · unfold prob
    rw [← Fintype.piFinset_univ, sum_prod_piFinset univ fun i b => letter A p (c i) b]
    exact prod_eq_one fun i _ => letter_sum two p (c i)

/-- The probability of a word with `d` errors among `n` letters. -/
noncomputable def byErrors (n : ℕ) (s e : ℝ) (d : ℕ) : ℝ := s ^ (n - d) * e ^ d

/-- grp.pgroups.nearest-codeword-most-likely.proof · count -/
theorem count (p : ℝ) (c w : Fin n → A) :
    prob p c w = byErrors n (1 - p) (p / (Fintype.card A - 1)) (dist c w) := by
  have right : (univ.filter fun i => ¬ c i ≠ w i).card = n - dist c w := by
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) fun i => c i ≠ w i
    rw [card_univ, Fintype.card_fin] at this
    unfold dist
    omega
  have wrongLetter : ∀ i ∈ univ.filter (fun i => c i ≠ w i),
      letter A p (c i) (w i) = p / (Fintype.card A - 1) :=
    fun i hi => ite_eq_right (mem_filter.mp hi).2.symm
  have rightLetter : ∀ i ∈ univ.filter (fun i => ¬ c i ≠ w i), letter A p (c i) (w i) = 1 - p :=
    fun i hi => ite_eq_left (not_not.mp (mem_filter.mp hi).2).symm
  unfold prob byErrors
  rw [← prod_filter_mul_prod_filter_not univ fun i => c i ≠ w i, prod_congr rfl wrongLetter,
    prod_congr rfl rightLetter, prod_const, prod_const, right, mul_comm]
  rfl

omit [DecidableEq A] in
/-- grp.pgroups.nearest-codeword-most-likely.proof · factors -/
theorem factors (two : 2 ≤ Fintype.card A) (p : ℝ) :
    (p / (Fintype.card A - 1) < 1 - p ↔ p < (Fintype.card A - 1) / Fintype.card A) ∧
    (1 - p = p / (Fintype.card A - 1) ↔ p = (Fintype.card A - 1) / Fintype.card A) ∧
    (1 - p < p / (Fintype.card A - 1) ↔ (Fintype.card A - 1) / Fintype.card A < p) := by
  have q2 : (2 : ℝ) ≤ Fintype.card A := by exact_mod_cast two
  generalize (Fintype.card A : ℝ) = q at q2 ⊢
  have q1 : 0 < q - 1 := by linarith
  have q0 : 0 < q := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [div_lt_iff₀ q1, lt_div_iff₀ q0]
    constructor <;> intro h <;> linarith
  · rw [eq_div_iff q1.ne', eq_div_iff q0.ne']
    constructor <;> intro h <;> linarith
  · rw [lt_div_iff₀ q1, div_lt_iff₀ q0]
    constructor <;> intro h <;> linarith

/-- grp.pgroups.nearest-codeword-most-likely.proof · monotone: the difference made by one more
error, and the three cases. -/
theorem monotone {s e : ℝ} (hs : 0 < s) (he : 0 < e) :
    (∀ d < n, byErrors n s e d - byErrors n s e (d + 1) = s ^ (n - d - 1) * e ^ d * (s - e)) ∧
    (e < s → ∀ d d', d < d' → d' ≤ n → byErrors n s e d' < byErrors n s e d) ∧
    (s = e → ∀ d d', d < d' → d' ≤ n → byErrors n s e d' = byErrors n s e d) ∧
    (s < e → ∀ d d', d < d' → d' ≤ n → byErrors n s e d < byErrors n s e d') := by
  have one : ∀ d < n, byErrors n s e d - byErrors n s e (d + 1) =
      s ^ (n - d - 1) * e ^ d * (s - e) := by
    intro d hd
    obtain ⟨m, rfl⟩ : ∃ m, n = d + 1 + m := ⟨n - (d + 1), by omega⟩
    have h1 : d + 1 + m - d = m + 1 := by omega
    have h2 : d + 1 + m - (d + 1) = m := by omega
    unfold byErrors
    rw [h1, h2, Nat.add_sub_cancel]
    ring
  have pos (d : ℕ) : 0 < s ^ (n - d - 1) * e ^ d := mul_pos (pow_pos hs _) (pow_pos he _)
  refine ⟨one, fun h d d' lt => ?_, fun h d d' lt => ?_, fun h d d' lt => ?_⟩
  · induction d', lt using Nat.le_induction with
    | base => intro hn; have := one d hn; have := mul_pos (pos d) (sub_pos.mpr h); linarith
    | succ k _ ih =>
      intro hn
      have := one k hn; have := mul_pos (pos k) (sub_pos.mpr h); have := ih (by omega); linarith
  · induction d', lt using Nat.le_induction with
    | base => intro hn; have := one d hn; rw [h, sub_self, mul_zero] at this; rw [h]; linarith
    | succ k _ ih =>
      intro hn
      have := one k hn; rw [h, sub_self, mul_zero] at this
      have := ih (by omega); rw [h] at this ⊢; linarith
  · induction d', lt using Nat.le_induction with
    | base => intro hn; have := one d hn; have := mul_neg_of_pos_of_neg (pos d) (sub_neg.mpr h); linarith
    | succ k _ ih =>
      intro hn
      have := one k hn; have := mul_neg_of_pos_of_neg (pos k) (sub_neg.mpr h)
      have := ih (by omega); linarith

omit [Fintype A] in
theorem dist_le (u v : Fin n → A) : dist u v ≤ n := by
  have h := card_le_univ (univ.filter fun i => u i ≠ v i)
  rwa [Fintype.card_fin] at h

/-- Bayes' rule when every codeword of `C` is sent with probability `1/M`: the probability that `c`
was sent and `w` arrived, divided by the probability that `w` arrived. -/
noncomputable def posterior (C : Finset (Fin n → A)) (p : ℝ) (w c : Fin n → A) : ℝ :=
  (1 / (C.card : ℝ) * prob p c w) / ∑ b ∈ C, 1 / (C.card : ℝ) * prob p b w

/-- grp.pgroups.nearest-codeword-most-likely.proof: the four parts. -/
theorem nearest_codeword_most_likely (two : 2 ≤ Fintype.card A) (C : Finset (Fin n → A))
    (nonempty : C.Nonempty) {p : ℝ} (p0 : 0 < p) (p1 : p < 1) (w : Fin n → A) :
    (∀ c ∈ C, prob p c w =
      (1 - p) ^ (n - dist c w) * (p / (Fintype.card A - 1)) ^ dist c w) ∧
    (p < (Fintype.card A - 1) / Fintype.card A → ∀ c ∈ C,
      ((∀ c' ∈ C, prob p c' w ≤ prob p c w) ↔ IsNearest (C : Set (Fin n → A)) w c)) ∧
    (p < (Fintype.card A - 1) / Fintype.card A → 0 < ∑ b ∈ C, 1 / (C.card : ℝ) * prob p b w ∧
      ∀ c ∈ C, posterior C p w c = prob p c w / ∑ b ∈ C, prob p b w ∧
      ((∀ c' ∈ C, posterior C p w c' ≤ posterior C p w c) ↔
        IsNearest (C : Set (Fin n → A)) w c)) ∧
    (p = (Fintype.card A - 1) / Fintype.card A →
      ∀ c ∈ C, prob p c w = ((Fintype.card A : ℝ) ^ n)⁻¹) ∧
    ((Fintype.card A - 1) / Fintype.card A < p → ∀ c ∈ C,
      ((∀ c' ∈ C, prob p c' w ≤ prob p c w) ↔ ∀ c' ∈ C, dist c' w ≤ dist c w)) := by
  have q2 : (2 : ℝ) ≤ Fintype.card A := by exact_mod_cast two
  have hs : 0 < 1 - p := sub_pos.mpr p1
  have he : 0 < p / (Fintype.card A - 1) := div_pos p0 (by linarith)
  have part1 := fun c : Fin n → A => count p c w
  obtain ⟨below, atBound, above⟩ := factors two p
  obtain ⟨-, dec, -, inc⟩ := monotone (n := n) hs he
  have positive (c : Fin n → A) : 0 < prob p c w := by
    rw [part1]; exact mul_pos (pow_pos hs _) (pow_pos he _)
  -- likelihood
  have likelihood (hp : p < (Fintype.card A - 1) / Fintype.card A) (c c' : Fin n → A) :
      prob p c' w ≤ prob p c w ↔ dist c w ≤ dist c' w := by
    rw [part1, part1]
    constructor
    · intro h
      by_contra far
      exact absurd h (not_le.mpr (dec (below.mpr hp) _ _ (not_le.mp far) (dist_le c w)))
    · intro h
      rcases h.eq_or_lt with h | h
      · rw [h]
      · exact (dec (below.mpr hp) _ _ h (dist_le c' w)).le
  have part2 (hp : p < (Fintype.card A - 1) / Fintype.card A) : ∀ c ∈ C,
      ((∀ c' ∈ C, prob p c' w ≤ prob p c w) ↔ IsNearest (C : Set (Fin n → A)) w c) :=
    fun c hc => ⟨fun h => ⟨hc, fun c' hc' => (likelihood hp c c').mp (h c' hc')⟩,
      fun h c' hc' => (likelihood hp c c').mpr (h.2 c' hc')⟩
  refine ⟨fun c _ => part1 c, part2, fun hp => ?_, fun hp c _ => ?_, fun hp c _ => ?_⟩
  · -- posterior
    have M : (0 : ℝ) < 1 / C.card := one_div_pos.mpr (by exact_mod_cast nonempty.card_pos)
    have total : 0 < ∑ b ∈ C, 1 / (C.card : ℝ) * prob p b w :=
      sum_pos (fun b _ => mul_pos M (positive b)) nonempty
    have plain : 0 < ∑ b ∈ C, prob p b w := sum_pos (fun b _ => positive b) nonempty
    have cancel (c : Fin n → A) :
        posterior C p w c = prob p c w / ∑ b ∈ C, prob p b w := by
      unfold posterior
      rw [← mul_sum, mul_div_mul_left _ _ M.ne']
    refine ⟨total, fun c hc => ⟨cancel c, ?_⟩⟩
    rw [← part2 hp c hc]
    refine forall₂_congr fun c' _ => ?_
    rw [cancel, cancel, div_le_div_iff_of_pos_right plain]
  · -- at the bound
    have same := atBound.mpr hp
    have value : 1 - p = (Fintype.card A : ℝ)⁻¹ := by
      rw [hp]
      have : (Fintype.card A : ℝ) ≠ 0 := by linarith
      field_simp
      ring
    rw [part1, byErrors, ← same, value, ← pow_add, Nat.sub_add_cancel (dist_le c w), inv_pow]
  · -- above the bound
    refine forall₂_congr fun c' _ => ?_
    rw [part1, part1]
    constructor
    · intro h
      by_contra far
      exact absurd h (not_le.mpr (inc (above.mpr hp) _ _ (not_le.mp far) (dist_le c' w)))
    · intro h
      rcases h.eq_or_lt with h | h
      · rw [h]
      · exact (inc (above.mpr hp) _ _ h (dist_le c w)).le

/-- grp.pgroups.nearest-codeword-most-likely: for `p = 0` only the word that was sent can arrive. -/
theorem no_errors (c w : Fin n → A) : prob 0 c w = if c = w then 1 else 0 := by
  split_ifs with h
  · subst h
    exact prod_eq_one fun i _ => by simp [letter]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact prod_eq_zero (mem_univ i) (by simp [letter, hi.symm])

/-- grp.pgroups.nearest-codeword-most-likely: for `p = 1` only words that differ from the one sent in
every position can arrive. -/
theorem all_wrong (c w : Fin n → A) (h : 0 < prob 1 c w) (i : Fin n) : w i ≠ c i := by
  intro e
  exact h.ne' (prod_eq_zero (mem_univ i) (by simp [letter, e]))

/-- grp.pgroups.nearest-codeword-most-likely.proof, closing paragraph: with `000` sent 99 times in
100 and `p = 1/10`, the word `110` is nearer to `111`, but `000` is the more probable codeword. -/
theorem unequal_use :
    let w : Fin 3 → Fin 2 := ![1, 1, 0]
    dist ![1, 1, 1] w < dist ![0, 0, 0] w ∧
    99 / 100 * prob (1 / 10) ![0, 0, 0] w = 0.00891 ∧
    1 / 100 * prob (1 / 10) ![1, 1, 1] w = 0.00081 ∧
    1 / 100 * prob (1 / 10) ![1, 1, 1] w < 99 / 100 * prob (1 / 10) ![0, 0, 0] w := by
  intro w
  have d1 : dist (![1, 1, 1] : Fin 3 → Fin 2) w = 1 := by decide
  have d0 : dist (![0, 0, 0] : Fin 3 → Fin 2) w = 2 := by decide
  have v0 : 99 / 100 * prob (1 / 10) ![0, 0, 0] w = 0.00891 := by
    rw [count, d0, byErrors, Fintype.card_fin]; norm_num
  have v1 : 1 / 100 * prob (1 / 10) ![1, 1, 1] w = 0.00081 := by
    rw [count, d1, byErrors, Fintype.card_fin]; norm_num
  refine ⟨by rw [d1, d0]; decide, v0, v1, ?_⟩
  rw [v0, v1]
  norm_num

end Channel

end Arche.Lessons.PGroups.NearestCodeword
