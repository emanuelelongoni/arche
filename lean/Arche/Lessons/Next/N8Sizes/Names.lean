import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Basic.Countable.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-! `set.match.names`: a set is countable exactly if its elements can be named by words. -/

namespace Arche.Lessons.Next.N8Sizes.Names

open Function

/-- The number whose binary expansion is `1` followed by the word. The expansion is written with
the leading digit first, and `Nat.ofDigits` wants the last digit first. -/
def number (w : List Bool) : ℕ := Nat.ofDigits 2 ((true :: w).reverse.map Bool.toNat)

/-- Step 1. The binary expansion of `number w` is `1w`. -/
lemma digits_number (w : List Bool) :
    Nat.digits 2 (number w) = (true :: w).reverse.map Bool.toNat := by
  refine Nat.digits_ofDigits 2 (by norm_num) _ ?_ ?_
  · intro l hl
    obtain ⟨b, -, rfl⟩ := List.mem_map.mp hl
    cases b <;> decide
  · intro h
    simp

lemma toNat_inj : Injective Bool.toNat := by decide

/-- Step 1. The word is recovered by leaving out the first digit. -/
lemma number_injective : Injective number := by
  intro v w h
  have e := digits_number v
  rw [h, digits_number w] at e
  have := List.reverse_injective (toNat_inj.list_map e)
  exact (List.cons.inj this).2.symm

lemma number_pos (w : List Bool) : 0 < number w := by
  rcases Nat.eq_zero_or_pos (number w) with h | h
  · have e := digits_number w
    rw [h] at e
    simp at e
  · exact h

/-- Step 1. Every positive number has a binary expansion that begins with `1`. -/
lemma number_onto (n : ℕ) (hn : 0 < n) : ∃ w, number w = n := by
  have hne : Nat.digits 2 n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hn.ne'
  have hlast : (Nat.digits 2 n).getLast hne = 1 := by
    have h0 := Nat.getLast_digit_ne_zero 2 hn.ne'
    have h2 : (Nat.digits 2 n).getLast hne < 2 :=
      Nat.digits_lt_base (by norm_num) (List.getLast_mem hne)
    omega
  refine ⟨((Nat.digits 2 n).dropLast.map (fun d => d == 1)).reverse, ?_⟩
  have key : (true :: ((Nat.digits 2 n).dropLast.map (fun d => d == 1)).reverse).reverse.map
      Bool.toNat = Nat.digits 2 n := by
    have h1 : ((Nat.digits 2 n).dropLast.map (fun d => d == 1)).map Bool.toNat
        = (Nat.digits 2 n).dropLast := by
      rw [List.map_map]
      conv_rhs => rw [← List.map_id (Nat.digits 2 n).dropLast]
      refine List.map_congr_left fun d hd => ?_
      have : d < 2 := Nat.digits_lt_base (by norm_num) (List.mem_of_mem_dropLast hd)
      interval_cases d <;> rfl
    rw [List.reverse_cons, List.reverse_reverse, List.map_append, h1]
    conv_rhs => rw [← List.dropLast_append_getLast hne, hlast]
    rfl
  rw [number, key, Nat.ofDigits_digits]

/-- Step 1. The words correspond to the numbers `1, 2, 3, …`. -/
lemma number_bijective : Bijective (fun w => (⟨number w, number_pos w⟩ : {n : ℕ // 0 < n})) :=
  ⟨fun _ _ h => number_injective (congrArg Subtype.val h),
    fun n => (number_onto n.1 n.2).imp fun _ h => Subtype.ext h⟩

/-- Step 2. Part (b) for the letters `0` and `1`. -/
lemma binary_names (X : Type*) : Countable X ↔ ∃ f : X → List Bool, Injective f := by
  constructor
  · rintro ⟨g, hg⟩
    -- an injective map to the numbers `1, 2, 3, …`
    let g' : X → {n : ℕ // 0 < n} := fun x => ⟨g x + 1, Nat.succ_pos _⟩
    have hg' : Injective g' := fun x y h => hg (Nat.succ_injective (congrArg Subtype.val h))
    let e := Equiv.ofBijective _ number_bijective
    exact ⟨fun x => e.symm (g' x), e.symm.injective.comp hg'⟩
  · rintro ⟨f, hf⟩
    exact ⟨fun x => number (f x), number_injective.comp hf⟩

section Alphabet

variable {A : Type*}

/-- Step 3. Replace each letter by its block of `k` binary letters. -/
def encode {k : ℕ} (c : A → Fin k → Bool) (w : List A) : List Bool :=
  w.flatMap fun a => List.ofFn (c a)

/-- Step 3. A word of length `n` becomes a word of length `kn`. -/
lemma length_encode {k : ℕ} (c : A → Fin k → Bool) (w : List A) :
    (encode c w).length = k * w.length := by
  induction w with
  | nil => simp [encode]
  | cons a w ih =>
    have : encode c (a :: w) = List.ofFn (c a) ++ encode c w := by simp [encode]
    rw [this, List.length_append, ih, List.length_ofFn, List.length_cons]
    ring

/-- Step 3. Cutting into blocks of length `k` gives the letters back. -/
lemma encode_injective {k : ℕ} (hk : 0 < k) (c : A → Fin k → Bool) (hc : Injective c) :
    Injective (encode c) := by
  intro v w h
  have hl : v.length = w.length := by
    have := congrArg List.length h
    rw [length_encode, length_encode] at this
    exact Nat.eq_of_mul_eq_mul_left hk this
  induction v generalizing w with
  | nil => exact (List.length_eq_zero_iff.mp hl.symm).symm
  | cons a v ih =>
    cases w with
    | nil => simp at hl
    | cons b w =>
      have h' : List.ofFn (c a) ++ encode c v = List.ofFn (c b) ++ encode c w := by
        simpa [encode] using h
      obtain ⟨h1, h2⟩ := List.append_inj h' (by simp)
      rw [hc (List.ofFn_injective h1), ih h2 (by simpa using hl)]

/-- Step 3. Words in a finite alphabet with at least two letters inject into binary words. -/
lemma to_binary [Fintype A] (hA : 2 ≤ Fintype.card A) :
    ∃ f : List A → List Bool, Injective f := by
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card A ≤ 2 ^ k := ⟨_, Nat.lt_two_pow_self.le⟩
  have hpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | h
    · simp at hk; omega
    · exact h
  obtain ⟨c⟩ : Nonempty (A ↪ (Fin k → Bool)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hk)
  exact ⟨encode c, encode_injective hpos c c.injective⟩

/-- Step 3. Two of the letters play the roles of `0` and `1`. -/
lemma from_binary [Fintype A] (hA : 2 ≤ Fintype.card A) :
    ∃ f : List Bool → List A, Injective f := by
  obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp hA
  refine ⟨List.map fun t => if t then b else a, Injective.list_map ?_⟩
  intro s t h
  cases s <;> cases t <;> simp_all [eq_comm]

end Alphabet

/-- `set.match.names.proof`. The words in `0` and `1` correspond to `1, 2, 3, …` by the binary
expansion `1w`; (a), (b), and (c) both statements for every finite alphabet with at least two
letters. -/
theorem names :
    -- the map of Step 1, with its first values
    (Bijective (fun w => (⟨number w, number_pos w⟩ : {n : ℕ // 0 < n})) ∧
      number [] = 1 ∧ number [false] = 2 ∧ number [true] = 3 ∧ number [false, false] = 4) ∧
    -- (a)
    (Countable (List Bool) ∧ Infinite (List Bool)) ∧
    -- (b)
    (∀ X : Type*, Countable X ↔ ∃ f : X → List Bool, Injective f) ∧
    -- (c)
    (∀ (A : Type*) [Fintype A], 2 ≤ Fintype.card A →
      (Countable (List A) ∧ Infinite (List A)) ∧
      ∀ X : Type*, Countable X ↔ ∃ f : X → List A, Injective f) := by
  have cB : Countable (List Bool) := ⟨number, number_injective⟩
  have iB : Infinite (List Bool) := by
    refine Infinite.of_injective (fun n : ℕ => (number_onto (n + 1) n.succ_pos).choose) ?_
    intro m n h
    have hm := (number_onto (m + 1) m.succ_pos).choose_spec
    have hn := (number_onto (n + 1) n.succ_pos).choose_spec
    have h' : (number_onto (m + 1) m.succ_pos).choose = (number_onto (n + 1) n.succ_pos).choose := h
    rw [h', hn] at hm
    omega
  refine ⟨⟨number_bijective, by decide, by decide, by decide, by decide⟩, ⟨cB, iB⟩,
    fun X => binary_names X, ?_⟩
  intro A _ hA
  obtain ⟨f, hf⟩ := to_binary hA
  obtain ⟨g, hg⟩ := from_binary hA
  refine ⟨⟨⟨number ∘ f, number_injective.comp hf⟩, Infinite.of_injective g hg⟩, fun X => ?_⟩
  constructor
  · intro hX
    obtain ⟨h, hh⟩ := (binary_names X).mp hX
    exact ⟨g ∘ h, hg.comp hh⟩
  · rintro ⟨h, hh⟩
    exact (binary_names X).mpr ⟨f ∘ h, hf.comp hh⟩

end Arche.Lessons.Next.N8Sizes.Names
