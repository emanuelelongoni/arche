import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic

/-!
# Words, arrangements, permutations and subsets

The numbers of words, arrangements, permutations and subsets of a finite set, found by forgetting
the last letter (`comb.tally.maps`).
-/

namespace Arche.Lessons.First.W9Counting.Words

open Function

/-- The rule of equal fibres, `comb.tally.rules` (c), in the form in which it is cited. -/
theorem card_of_fibres {A B : Type*} [Finite A] [Finite B] (f : A → B) (m : ℕ)
    (h : ∀ b, Nat.card {a // f a = b} = m) : Nat.card A = m * Nat.card B := by
  have := Fintype.ofFinite B
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma]
  simp [h, mul_comm]

/-- An arrangement of `k` elements of `X`: a word of length `k` in which no letter occurs twice. -/
abbrev Arrangement (k : ℕ) (X : Type*) := {w : Fin k → X // Injective w}

variable {X : Type*} [Finite X]

omit [Finite X] in
/-- Step 1. The words that continue `w` by one letter correspond to the letters. -/
theorem card_continuations (k : ℕ) (w : Fin k → X) :
    Nat.card {v : Fin (k + 1) → X // (fun i : Fin k => v i.castSucc) = w} = Nat.card X := by
  refine Nat.card_eq_of_bijective (fun v => v.1 (Fin.last k)) ⟨?_, fun x => ?_⟩
  · rintro ⟨v, hv⟩ ⟨v', hv'⟩ h
    ext i
    refine Fin.lastCases h (fun j => ?_) i
    exact (congrFun hv j).trans (congrFun hv' j).symm
  · exact ⟨⟨Fin.snoc (α := fun _ => X) w x, by ext i; simp⟩, by simp⟩

/-- Step 1. There are `n ^ k` words of length `k`. -/
theorem card_words (k : ℕ) : Nat.card (Fin k → X) = Nat.card X ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [card_of_fibres (fun (v : Fin (k + 1) → X) (i : Fin k) => v i.castSucc) _
      (card_continuations k), ih, pow_succ, mul_comm]

/-- Forget the last letter of an arrangement. -/
def forgetLast (k : ℕ) (v : Arrangement (k + 1) X) : Arrangement k X :=
  ⟨fun i => v.1 i.castSucc, v.2.comp (Fin.castSucc_injective k)⟩

omit [Finite X] in
/-- Step 2. An arrangement is continued by the elements that it does not contain. -/
theorem card_continuations_arrangement (k : ℕ) (w : Arrangement k X) :
    Nat.card {v : Arrangement (k + 1) X // forgetLast k v = w} =
      Nat.card {x : X // x ∉ Set.range w.1} := by
  have key (v : {v : Arrangement (k + 1) X // forgetLast k v = w}) (i : Fin k) :
      v.1.1 i.castSucc = w.1 i := congrFun (congrArg Subtype.val v.2) i
  refine Nat.card_eq_of_bijective (fun v => ⟨v.1.1 (Fin.last k), ?_⟩) ⟨?_, ?_⟩
  · rintro ⟨i, hi⟩
    rw [← key v i] at hi
    exact (Fin.castSucc_lt_last i).ne (v.1.2 hi)
  · intro v v' h
    apply Subtype.ext
    apply Subtype.ext
    ext i
    refine Fin.lastCases (congrArg Subtype.val h) (fun j => ?_) i
    rw [key v, key v']
  · rintro ⟨x, hx⟩
    refine ⟨⟨⟨Fin.snoc (α := fun _ => X) w.1 x, ?_⟩, ?_⟩, by simp⟩
    · exact Fin.snoc_injective_iff.2 ⟨w.2, hx⟩
    · apply Subtype.ext
      ext i
      simp [forgetLast]

/-- An arrangement of `k` letters exists only if `k ≤ n`; then it leaves out `n - k` elements. -/
theorem card_left_out (k : ℕ) (w : Arrangement k X) :
    k ≤ Nat.card X ∧ Nat.card {x : X // x ∉ Set.range w.1} = Nat.card X - k := by
  classical
  have := Fintype.ofFinite X
  have h : Nat.card (Set.range w.1) = k := by
    rw [Nat.card_congr (Equiv.ofInjective w.1 w.2).symm, Nat.card_fin]
  refine ⟨by simpa using Nat.card_le_card_of_injective w.1 w.2, ?_⟩
  have h2 := Fintype.card_subtype_compl (fun x => x ∈ Set.range w.1)
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at h2
  exact h2.trans (congrArg _ h)

/-- Step 2. The number of arrangements is the falling product `n (n - 1) ⋯ (n - k + 1)`, with its
`k` factors taken in the integers. -/
theorem card_arrangements (k : ℕ) :
    (Nat.card (Arrangement k X) : ℤ) = ∏ i ∈ Finset.range k, ((Nat.card X : ℤ) - i) := by
  induction k with
  | zero =>
    have : Unique (Arrangement 0 X) :=
      ⟨⟨⟨Fin.elim0, fun i => i.elim0⟩⟩, fun a => Subtype.ext (funext fun i => i.elim0)⟩
    simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ← ih]
    rcases le_or_gt k (Nat.card X) with hk | hk
    · rw [card_of_fibres (forgetLast k) (Nat.card X - k) fun w => by
        rw [card_continuations_arrangement, (card_left_out k w).2]]
      push_cast [Nat.cast_sub hk]
      ring
    · -- there are no arrangements of `k` or of `k + 1` elements
      have h0 : IsEmpty (Arrangement k X) := ⟨fun w => absurd (card_left_out k w).1 (by omega)⟩
      have h1 : IsEmpty (Arrangement (k + 1) X) := ⟨fun w => h0.false (forgetLast k w)⟩
      simp

/-- The falling product with `n` factors is `n!`. -/
theorem falling_self (n : ℕ) : ∏ i ∈ Finset.range n, ((n : ℤ) - i) = (n.factorial : ℤ) := by
  rw [← Nat.descFactorial_self, Nat.descFactorial_eq_prod_range, Nat.cast_prod]
  exact Finset.prod_congr rfl fun i hi => (Nat.cast_sub (Finset.mem_range.1 hi).le).symm

/-- There are `n!` arrangements of all elements of a set with `n` elements. -/
theorem card_full_arrangements {n : ℕ} (hn : Nat.card X = n) :
    Nat.card (Arrangement n X) = n.factorial := by
  have h := card_arrangements (X := X) n
  rw [hn, falling_self] at h
  exact_mod_cast h

omit [Finite X] in
/-- An injective map between sets with the same finite number of elements is bijective. -/
theorem bijective_of_arrangement {n : ℕ} [Finite X] (hn : Nat.card X = n) (w : Arrangement n X) :
    Bijective w.1 :=
  w.2.bijective_of_nat_card_le (by simp [hn])

/-- Step 3. There are `n!` bijections from `{1, …, n}` to a set with `n` elements. -/
theorem card_bijections {n : ℕ} (hn : Nat.card X = n) :
    Nat.card (Fin n ≃ X) = n.factorial := by
  rw [← card_full_arrangements hn]
  refine Nat.card_eq_of_bijective (fun c => ⟨c, c.injective⟩) ⟨fun c c' h => ?_, fun w => ?_⟩
  · exact DFunLike.coe_injective (congrArg Subtype.val h)
  · exact ⟨Equiv.ofBijective w.1 (bijective_of_arrangement hn w), rfl⟩

/-- Step 3. With a fixed bijection `c`, the map `s ↦ s ∘ c` matches permutations and bijections. -/
theorem card_permutations : Nat.card (Equiv.Perm X) = (Nat.card X).factorial := by
  rw [← card_bijections (X := X) rfl]
  have c : Fin (Nat.card X) ≃ X := (Finite.equivFin X).symm
  refine Nat.card_eq_of_bijective (fun s => c.trans s) ⟨fun s s' h => ?_, fun d => ?_⟩
  · ext x
    simpa using DFunLike.congr_fun h (c.symm x)
  · exact ⟨c.symm.trans d, by ext; simp⟩

open Classical in
/-- Step 4. A subset is given by the word whose `i`-th letter is `1` exactly if `c i ∈ A`. -/
theorem card_subsets : Nat.card (Set X) = 2 ^ Nat.card X := by
  have c : Fin (Nat.card X) ≃ X := (Finite.equivFin X).symm
  have h : Nat.card (Fin (Nat.card X) → Fin 2) = 2 ^ Nat.card X := by
    rw [card_words, Nat.card_fin]
  rw [← h]
  refine Nat.card_eq_of_bijective (fun A i => if c i ∈ A then 1 else 0) ⟨fun A B h => ?_, fun w => ?_⟩
  · ext x
    have := congrFun h (c.symm x)
    by_cases hA : x ∈ A <;> by_cases hB : x ∈ B <;> simp_all
  · refine ⟨{x | w (c.symm x) = 1}, ?_⟩
    ext i
    have : w i = 0 ∨ w i = 1 := by omega
    rcases this with h | h <;> simp [h]

/-- `comb.tally.maps.proof`: a set with `n` elements has `n ^ k` words of length `k`,
`n (n - 1) ⋯ (n - k + 1)` arrangements of `k` elements, `n!` permutations and `2 ^ n` subsets. -/
theorem maps (X : Type*) [Finite X] (n : ℕ) (hn : Nat.card X = n) :
    (∀ k : ℕ, Nat.card (Fin k → X) = n ^ k) ∧
    (∀ k : ℕ, (Nat.card {w : Fin k → X // Injective w} : ℤ) =
      ∏ i ∈ Finset.range k, ((n : ℤ) - i)) ∧
    Nat.card (Equiv.Perm X) = n.factorial ∧
    Nat.card (Set X) = 2 ^ n := by
  subst hn
  exact ⟨card_words, card_arrangements, card_permutations, card_subsets⟩

end Arche.Lessons.First.W9Counting.Words
