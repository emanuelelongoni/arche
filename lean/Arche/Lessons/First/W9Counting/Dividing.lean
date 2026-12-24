import Arche.Lessons.First.W9Counting.MultinomialTheorem
import Mathlib.Data.Sym.Card

/-!
# Dividing by the number of orders

The number of selections with repetition is not `n ^ k / k!`, because the fibres of the map from
words to selections have different sizes (`comb.tally.false-divide`).
-/

namespace Arche.Lessons.First.W9Counting.Dividing

open Finset Words Multinomial MultinomialTheorem

/-- Selections with repetition of `k` elements out of `n`: how often each element is taken. -/
abbrev Selection (n k : ℕ) := {m : Fin n → ℕ // ∑ i, m i = k}

/-- The refuted claim: there are `n ^ k / k!` selections with repetition. -/
def Claim : Prop :=
  ∀ n k : ℕ, 1 ≤ n → (Nat.card (Selection n k) : ℚ) = (n : ℚ) ^ k / k.factorial

/-- The selection to which a word belongs. -/
noncomputable def select {n k : ℕ} (w : Fin k → Fin n) : Selection n k := ⟨counts w, sum_counts w⟩

/-- A selection belongs to `k! / (m₁! ⋯ mₙ!)` words. -/
theorem card_words_of_selection {n k : ℕ} (m : Selection n k) :
    (Nat.card {w : Fin k → Fin n // select w = m} : ℚ) =
      k.factorial / ∏ i, ((m.1 i).factorial : ℚ) := by
  rw [← formula_by_names m.2.symm, multinom]
  exact congrArg _ (Nat.card_congr
    (Equiv.subtypeEquivRight fun w => Subtype.ext_iff.trans funext_iff))

/-- The true number of selections, by stars and bars. -/
theorem card_selections (n k : ℕ) (hn : 1 ≤ n) :
    Nat.card (Selection n k) = (n + k - 1).choose (n - 1) := by
  classical
  have h : Nat.card (Selection n k) = #(piAntidiag (univ : Finset (Fin n)) k) := by
    rw [← Nat.card_eq_finsetCard]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun m => (mem_index k m).symm)
  rw [h, ← map_sym_eq_piAntidiag, card_map, sym_univ, card_univ, Sym.card_sym_eq_choose,
    Fintype.card_fin]
  exact Nat.choose_symm_of_eq_add (by omega)

/-- The selections `a` twice, `a` and `b` once each, `b` twice. -/
def twiceA : Selection 2 2 := ⟨![2, 0], by simp⟩
@[inherit_doc twiceA] def onceEach : Selection 2 2 := ⟨![1, 1], by simp⟩
@[inherit_doc twiceA] def twiceB : Selection 2 2 := ⟨![0, 2], by simp⟩

/-- There are no other selections of two elements out of two. -/
theorem three_selections (m : Selection 2 2) : m = twiceA ∨ m = onceEach ∨ m = twiceB := by
  obtain ⟨m, hm⟩ := m
  rw [Fin.sum_univ_two] at hm
  have h : m 0 = 2 ∧ m 1 = 0 ∨ m 0 = 1 ∧ m 1 = 1 ∨ m 0 = 0 ∧ m 1 = 2 := by omega
  simpa [twiceA, onceEach, twiceB, funext_iff, Fin.forall_fin_two] using h

theorem distinct : twiceA ≠ onceEach ∧ onceEach ≠ twiceB ∧ twiceA ≠ twiceB := by
  simp [twiceA, onceEach, twiceB]

theorem card_selections_two : Nat.card (Selection 2 2) = 3 := by
  classical
  have e : (Set.univ : Set (Selection 2 2)) = ({twiceA, onceEach, twiceB} : Finset _) := by
    ext m
    simpa using three_selections m
  obtain ⟨h1, h2, h3⟩ := distinct
  rw [← Set.ncard_univ, e, Set.ncard_coe_finset]
  simp [h1, h2, h3]

theorem counts_eq {n k : ℕ} (w : Fin k → Fin n) (i : Fin n) : counts w i = #{p | w p = i} := by
  rw [counts, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- `aa` belongs to the first selection, `ab` and `ba` to the second, `bb` to the third. -/
theorem words_two : select ![0, 0] = twiceA ∧ select ![0, 1] = onceEach ∧
    select ![1, 0] = onceEach ∧ select ![1, 1] = twiceB := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine Subtype.ext (funext fun i => ?_) <;>
    refine (counts_eq _ i).trans ?_ <;> revert i <;> decide

/-- Exchanging the two places turns `ab` into another word, but `aa` into itself. -/
theorem exchange : (![0, 1] : Fin 2 → Fin 2) ∘ Equiv.swap 0 1 = ![1, 0] ∧
    (![0, 1] : Fin 2 → Fin 2) ≠ ![1, 0] ∧
    (![0, 0] : Fin 2 → Fin 2) ∘ Equiv.swap 0 1 = ![0, 0] := by decide

/-- The fibres of the map from words to selections have the sizes `1, 2, 1`. -/
theorem fibre_sizes :
    Nat.card {w : Fin 2 → Fin 2 // select w = twiceA} = 1 ∧
    Nat.card {w : Fin 2 → Fin 2 // select w = onceEach} = 2 ∧
    Nat.card {w : Fin 2 → Fin 2 // select w = twiceB} = 1 := by
  have h (m : Selection 2 2) (c : ℕ)
      (hc : (Nat.factorial 2 : ℚ) / ∏ i, ((m.1 i).factorial : ℚ) = c) :
      Nat.card {w : Fin 2 → Fin 2 // select w = m} = c := by
    exact_mod_cast (card_words_of_selection m).trans hc
  refine ⟨h _ 1 ?_, h _ 2 ?_, h _ 1 ?_⟩ <;>
    norm_num [twiceA, onceEach, twiceB, Fin.prod_univ_two, Nat.factorial]

/-- For selections without repetition the division by `k!` is right: one starts from the
arrangements, and each subset with `k` elements belongs to `k!` of them. -/
theorem without_repetition (n k : ℕ) :
    Nat.card (Arrangement k (Fin n)) =
      k.factorial * Nat.card {s : Finset (Fin n) // #s = k} := by
  classical
  refine card_of_fibres (fun a : Arrangement k (Fin n) =>
    (⟨univ.image a.1, by simp [card_image_of_injective _ a.2]⟩ :
      {s : Finset (Fin n) // #s = k})) _ ?_
  rintro ⟨s, hs⟩
  rw [← card_bijections (X := s) (by simpa using hs)]
  symm
  refine Nat.card_eq_of_bijective (fun c => ⟨⟨fun i => (c i : Fin n),
    Subtype.val_injective.comp c.injective⟩, ?_⟩) ⟨fun c c' h => ?_, ?_⟩
  · apply Subtype.ext
    ext x
    simp only [mem_image, mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ => hi ▸ (c i).2, fun hx => ⟨c.symm ⟨x, hx⟩, by simp⟩⟩
  · ext i : 2
    exact congrFun (congrArg (fun a => a.1.1) h) i
  · rintro ⟨a, ha⟩
    have ha' : univ.image a.1 = s := congrArg Subtype.val ha
    have hm (i) : a.1 i ∈ s := ha' ▸ mem_image_of_mem _ (mem_univ i)
    have hinj : Function.Injective fun i => (⟨a.1 i, hm i⟩ : s) :=
      fun i j h => a.2 (congrArg Subtype.val h)
    exact ⟨Equiv.ofBijective _ (hinj.bijective_of_nat_card_le (by simp [hs])), rfl⟩

/-- `comb.tally.false-divide.witness`. The claim is false. For `n = k = 2` it gives `2`, but there
are `3` selections, with fibres of the sizes `1, 2, 1`. For `n = 2`, `k = 3` it gives `8 / 6`, which
is not a whole number. In general a selection belongs to `k! / (m₁! ⋯ mₙ!)` words, there are
`(n + k - 1).choose (n - 1)` selections, which is `3` for `n = k = 2`, and the division by `k!` is
right for selections without repetition. -/
theorem witness :
    ¬ Claim ∧
    ((2 : ℚ) ^ 2 / (Nat.factorial 2 : ℚ) = 2 ∧ Nat.card (Selection 2 2) = 3) ∧
    ((select ![0, 0] = twiceA ∧ select ![0, 1] = onceEach ∧
      select ![1, 0] = onceEach ∧ select ![1, 1] = twiceB) ∧
      ((![0, 1] : Fin 2 → Fin 2) ∘ Equiv.swap 0 1 = ![1, 0] ∧
        (![0, 1] : Fin 2 → Fin 2) ≠ ![1, 0] ∧
        (![0, 0] : Fin 2 → Fin 2) ∘ Equiv.swap 0 1 = ![0, 0])) ∧
    (Nat.card {w : Fin 2 → Fin 2 // select w = twiceA} = 1 ∧
      Nat.card {w : Fin 2 → Fin 2 // select w = onceEach} = 2 ∧
      Nat.card {w : Fin 2 → Fin 2 // select w = twiceB} = 1) ∧
    ((2 : ℚ) ^ 3 / (Nat.factorial 3 : ℚ) = 8 / 6 ∧ ¬ ∃ z : ℤ, (z : ℚ) = 8 / 6) ∧
    (∀ (n k : ℕ) (m : Selection n k), (Nat.card {w : Fin k → Fin n // select w = m} : ℚ) =
      k.factorial / ∏ i, ((m.1 i).factorial : ℚ)) ∧
    (∀ n k : ℕ, 1 ≤ n → Nat.card (Selection n k) = (n + k - 1).choose (n - 1)) ∧
    Nat.choose (2 + 2 - 1) (2 - 1) = 3 ∧
    (∀ n k : ℕ, (Nat.card {s : Finset (Fin n) // #s = k} : ℚ) =
      (∏ i ∈ range k, ((n : ℚ) - i)) / k.factorial) := by
  refine ⟨fun h => ?_, ⟨by norm_num [Nat.factorial], card_selections_two⟩,
    ⟨words_two, exchange⟩, fibre_sizes,
    ⟨by norm_num [Nat.factorial], ?_⟩, fun _ _ => card_words_of_selection, card_selections,
    by decide, fun n k => ?_⟩
  · have := h 2 2 (by norm_num)
    rw [card_selections_two] at this
    norm_num [Nat.factorial] at this
  · rintro ⟨z, hz⟩
    have : (6 * z : ℚ) = 8 := by rw [hz]; norm_num
    have : 6 * z = 8 := by exact_mod_cast this
    omega
  · have h := card_arrangements (X := Fin n) k
    rw [without_repetition, Nat.card_fin] at h
    have h' := congrArg (Int.cast : ℤ → ℚ) h
    push_cast at h'
    rw [← h', mul_div_cancel_left₀]
    exact_mod_cast k.factorial_ne_zero

end Arche.Lessons.First.W9Counting.Dividing
