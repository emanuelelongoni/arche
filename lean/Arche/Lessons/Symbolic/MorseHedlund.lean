import Arche.Lessons.Symbolic.Words

namespace Arche.Lessons.Symbolic.MorseHedlund

open Arche.Lessons.Symbolic.Words Set

variable {A : Type*} [Finite A]

section Both
variable {I : Type*} [AddCommMonoidWithOne I]

omit [Finite A] in
/-- The words of length `m` are the words of length `m + 1` without the last letter. -/
lemma image_dropLast (x : I → A) (m : ℕ) :
    List.dropLast '' (range fun k => word x k (m + 1)) = range fun k => word x k m := by
  rw [← range_comp]
  congr 1
  funext k
  simp [word_succ]

/-- Step 1: `p_x(m) ≤ p_x(m+1)`. -/
lemma complexity_le_succ (x : I → A) (m : ℕ) : complexity x m ≤ complexity x (m + 1) := by
  rw [complexity, ← image_dropLast]
  exact ncard_image_le (words_finite x _)

/-- Step 1: if `p_x(n) ≤ n` for some `n ≥ 1`, the number stays the same at some length. -/
lemma exists_no_growth (x : I → A) {n : ℕ} (h : complexity x n ≤ n) :
    ∃ m, complexity x m = complexity x (m + 1) := by
  by_contra! ne
  have grow (k : ℕ) : k + 1 ≤ complexity x k := by
    induction k with
    | zero => rw [complexity_zero]
    | succ k ih => have := (complexity_le_succ x k).lt_of_ne (ne k); omega
  have := grow n
  omega

/-- Step 1: without growth every word of length `m` is continued to the right by the same letter
at all places. Leaving out the last letter is a surjection between finite sets of equal size. -/
lemma next_letter (x : I → A) {m : ℕ} (e : complexity x m = complexity x (m + 1)) {k l : I}
    (h : word x k m = word x l m) : word x k (m + 1) = word x l (m + 1) := by
  have inj : InjOn List.dropLast (range fun k => word x k (m + 1)) := by
    apply injOn_of_ncard_image_eq _ (words_finite x _)
    rw [image_dropLast]
    exact e
  exact inj ⟨k, rfl⟩ ⟨l, rfl⟩ (by simpa [word_succ] using h)

/-- Steps 2 and 3: some word of length `m` occurs at two places `i < j`, and from there on the
two continuations agree. -/
lemma two_places (x : I → A) {m : ℕ} (e : complexity x m = complexity x (m + 1)) :
    ∃ i j : ℕ, i < j ∧
      ∀ k : ℕ, word x ((i : I) + (k : I)) (m + 1) = word x ((j : I) + (k : I)) (m + 1) := by
  have := (words_finite x m).to_subtype
  obtain ⟨i, j, ne, h⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun i : ℕ => (⟨word x (i : I) m, (i : I), rfl⟩ : range fun k => word x k m))
  replace h := congrArg Subtype.val h
  wlog lt : i < j generalizing i j
  · exact this j i ne.symm h.symm (by omega)
  refine ⟨i, j, lt, fun k => next_letter x e ?_⟩
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have := next_letter x e ih
    rw [word_succ', word_succ'] at this
    simpa [add_assoc] using (List.cons.inj this).2

omit [Finite A] in
lemma head_eq {x : I → A} {k l : I} {m : ℕ} (h : word x k (m + 1) = word x l (m + 1)) :
    x k = x l := by
  rw [word_succ', word_succ'] at h
  exact (List.cons.inj h).1

omit [Finite A] in
/-- Step 4: a bounded complexity is at most `n` at some `n ≥ 1`. -/
lemma small_of_bounded {x : I → A} (h : ∃ C, ∀ n, complexity x n ≤ C) :
    ∃ n ≥ 1, complexity x n ≤ n :=
  let ⟨C, h⟩ := h
  ⟨max C 1, le_max_right _ _, (h _).trans (le_max_left _ _)⟩

end Both

/-- Step 2: a sequence with a beginning is periodic from some place on. -/
lemma periodic_nat (x : ℕ → A) (h : ∃ n ≥ 1, complexity x n ≤ n) :
    ∃ q ≥ 1, ∃ k₀, ∀ k ≥ k₀, x (k + q) = x k := by
  obtain ⟨n, -, h⟩ := h
  obtain ⟨m, e⟩ := exists_no_growth x h
  obtain ⟨i, j, lt, h⟩ := two_places x e
  refine ⟨j - i, by omega, i, fun k hk => ?_⟩
  have := head_eq (h (k - i))
  simp only [Nat.cast_id] at this
  rw [show k + (j - i) = j + (k - i) by omega, ← this, show i + (k - i) = k by omega]

/-- Step 3: without growth the letter before a word of length `m` is determined too. -/
lemma letter_before (x : ℤ → A) {m : ℕ} (e : complexity x m = complexity x (m + 1)) {k l : ℤ}
    (h : word x (k + 1) m = word x (l + 1) m) : word x k (m + 1) = word x l (m + 1) := by
  have im : List.tail '' (range fun k => word x k (m + 1)) = range fun k => word x k m := by
    ext w
    constructor
    · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
      exact ⟨k + 1, by simp [word_succ']⟩
    · rintro ⟨k, rfl⟩
      exact ⟨_, ⟨k - 1, rfl⟩, by simp [word_succ']⟩
  have inj : InjOn List.tail (range fun k => word x k (m + 1)) := by
    apply injOn_of_ncard_image_eq _ (words_finite x _)
    rw [im]
    exact e
  exact inj ⟨k, rfl⟩ ⟨l, rfl⟩ (by simpa [word_succ'] using h)

/-- Step 3: a doubly infinite sequence is periodic. -/
lemma periodic_int (x : ℤ → A) (h : ∃ n ≥ 1, complexity x n ≤ n) :
    ∃ q : ℕ, 1 ≤ q ∧ ∀ k : ℤ, x (k + q) = x k := by
  obtain ⟨n, -, h⟩ := h
  obtain ⟨m, e⟩ := exists_no_growth x h
  obtain ⟨i, j, lt, h⟩ := two_places x e
  have left (k : ℕ) : word x ((i : ℤ) - k) (m + 1) = word x ((j : ℤ) - k) (m + 1) := by
    induction k with
    | zero => simpa using h 0
    | succ k ih =>
      apply letter_before x e
      rw [word_succ, word_succ] at ih
      have := (List.append_inj ih (by simp)).1
      push_cast
      rwa [show (i : ℤ) - (k + 1) + 1 = i - k by ring, show (j : ℤ) - (k + 1) + 1 = j - k by ring]
  refine ⟨j - i, by omega, fun k => ?_⟩
  rw [Nat.cast_sub lt.le, show k + ((j : ℤ) - i) = j + (k - i) by ring]
  rcases le_total (i : ℤ) k with hk | hk
  · obtain ⟨t, ht⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hk)
    have := head_eq (h t)
    rw [ht, ← this, ← ht]
    congr 1
    ring
  · obtain ⟨t, ht⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hk)
    have := head_eq (left t)
    rw [show (j : ℤ) + (k - i) = j - t by omega, ← this]
    congr 1
    omega

omit [Finite A] in
/-- Step 4: a word at a place `k ≥ k₀` depends only on `k - k₀` modulo `q`. -/
lemma bounded_nat (x : ℕ → A) (h : ∃ q ≥ 1, ∃ k₀, ∀ k ≥ k₀, x (k + q) = x k) :
    ∃ C, ∀ n, complexity x n ≤ C := by
  obtain ⟨q, hq, k₀, h⟩ := h
  refine ⟨k₀ + q, fun n => ?_⟩
  have back (k : ℕ) (hk : k₀ ≤ k) (t : ℕ) : word x (k + q * t) n = word x k n := by
    refine word_eq_iff.mpr fun i _ => ?_
    simp only [Nat.cast_id]
    induction t with
    | zero => simp
    | succ t ih =>
      rw [← ih, ← h (k + q * t + i) (by omega)]
      congr 1
      ring
  have sub : (range fun k => word x k n) ⊆ (fun k => word x k n) '' (Finset.range (k₀ + q)) := by
    rintro _ ⟨k, rfl⟩
    rcases lt_or_ge k (k₀ + q) with hk | hk
    · exact ⟨k, by simpa using hk, rfl⟩
    · refine ⟨k₀ + (k - k₀) % q, by simpa using Nat.mod_lt _ hq, ?_⟩
      have := back (k₀ + (k - k₀) % q) (by omega) ((k - k₀) / q)
      rw [show k₀ + (k - k₀) % q + q * ((k - k₀) / q) = k by
        have := Nat.mod_add_div (k - k₀) q; omega] at this
      exact this.symm
  refine (ncard_le_ncard sub (toFinite _)).trans ((ncard_image_le (toFinite _)).trans ?_)
  rw [ncard_coe_finset, Finset.card_range]

omit [Finite A] in
/-- Step 4 for doubly infinite sequences: `p_x(n) ≤ q`. -/
lemma bounded_int (x : ℤ → A) (h : ∃ q : ℕ, 1 ≤ q ∧ ∀ k : ℤ, x (k + q) = x k) :
    ∃ C, ∀ n, complexity x n ≤ C := by
  obtain ⟨q, hq, h⟩ := h
  refine ⟨q, fun n => ?_⟩
  have per : Function.Periodic x (q : ℤ) := h
  have sub : (range fun k => word x k n) ⊆
      (fun k : ℕ => word x (k : ℤ) n) '' (Finset.range q) := by
    rintro _ ⟨k, rfl⟩
    have pos : (0 : ℤ) < q := by exact_mod_cast hq
    have nn := Int.emod_nonneg k pos.ne'
    have lt := Int.emod_lt_of_pos k pos
    refine ⟨(k % q).toNat, by simp; omega, word_eq_iff.mpr fun i _ => ?_⟩
    rw [Int.toNat_of_nonneg nn]
    have := per.int_mul (k / q) (k % q + i)
    rw [← this]
    congr 1
    have := Int.emod_add_mul_ediv k q
    simp only [Int.cast_id]
    linarith
  refine (ncard_le_ncard sub (toFinite _)).trans ((ncard_image_le (toFinite _)).trans ?_)
  rw [ncard_coe_finset, Finset.card_range]

/-- `top.symbolic.morse-hedlund.proof`: `p_x(0) = 1` for all sequences, the equivalences (a) for
`x ∈ A^ℕ` and (b) for `x ∈ A^ℤ`, and the bound `p_x(n) ≥ n + 1` for all `n` if `x ∈ A^ℕ` is not
periodic from any place on. -/
theorem morse_hedlund :
    ((∀ x : ℕ → A, complexity x 0 = 1) ∧ ∀ x : ℤ → A, complexity x 0 = 1) ∧
    (∀ x : ℕ → A, List.TFAE [
      ∃ C, ∀ n, complexity x n ≤ C,
      ∃ n ≥ 1, complexity x n ≤ n,
      ∃ q ≥ 1, ∃ k₀, ∀ k ≥ k₀, x (k + q) = x k]) ∧
    (∀ x : ℤ → A, List.TFAE [
      ∃ C, ∀ n, complexity x n ≤ C,
      ∃ n ≥ 1, complexity x n ≤ n,
      ∃ q : ℕ, 1 ≤ q ∧ ∀ k : ℤ, x (k + q) = x k]) ∧
    ∀ x : ℕ → A, (¬ ∃ q ≥ 1, ∃ k₀, ∀ k ≥ k₀, x (k + q) = x k) →
      ∀ n, n + 1 ≤ complexity x n := by
  refine ⟨⟨complexity_zero, complexity_zero⟩, fun x => ?_, fun x => ?_, fun x h n => ?_⟩
  · tfae_have 1 → 2 := small_of_bounded
    tfae_have 2 → 3 := periodic_nat x
    tfae_have 3 → 1 := bounded_nat x
    tfae_finish
  · tfae_have 1 → 2 := small_of_bounded
    tfae_have 2 → 3 := periodic_int x
    tfae_have 3 → 1 := bounded_int x
    tfae_finish
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [complexity_zero]
    · by_contra! lt
      exact h (periodic_nat x ⟨n, hn, by omega⟩)

end Arche.Lessons.Symbolic.MorseHedlund
