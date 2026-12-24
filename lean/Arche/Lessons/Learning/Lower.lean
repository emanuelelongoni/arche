import Arche.Lessons.Learning.Shatter
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Infinite dimension prevents learning for all distributions

`prob.learning.lower.proof`. A learner is an arbitrary map from the sequences of `n` examples to
the functions with two values. Probabilities for `n` independent uniform points of a finite set
`T` are counts in `T ^ n`, divided by `|T| ^ n`.
-/

namespace Arche.Lessons.Learning.Lower

open Finset Shatter

open scoped Classical in
/-- The error of `g` against `f` for the uniform distribution on `T`. -/
noncomputable def err {X : Type*} (T : Finset X) (g f : X → Bool) : ℝ :=
  (#{t ∈ T | g t ≠ f t} : ℝ) / #T

/-- What the learner answers for the points `x` with the labels of `f`. -/
def answer {X : Type*} {n : ℕ} (L : (Fin n → X × Bool) → X → Bool) (f : X → Bool)
    {T : Finset X} (x : Fin n → T) : X → Bool := L fun i => (x i, f (x i))

open scoped Classical in
/-- The probability of a property of `n` independent points with the uniform distribution on `T`. -/
noncomputable def prob {X : Type*} {n : ℕ} (T : Finset X) (E : (Fin n → T) → Prop) : ℝ :=
  (#{x | E x} : ℝ) / (#T : ℝ) ^ n

variable {X : Type*} {n : ℕ}

theorem err_le_one (T : Finset X) (g f : X → Bool) : err T g f ≤ 1 :=
  div_le_one_of_le₀ (Nat.cast_le.2 (card_filter_le _ _)) (Nat.cast_nonneg _)

open scoped Classical in
/-- Step 1. Let `f B` have the values of the labelling `B` on `T`, where `T` has `2 n` points.
For every sample the mean of the error over all labellings is at least `1 / 4`. -/
theorem mean_labellings (L : (Fin n → X × Bool) → X → Bool) {T : Finset X} (hT : #T = 2 * n)
    (hn : 1 ≤ n) (f : Finset X → X → Bool) (hf : ∀ B, ∀ t ∈ T, f B t = decide (t ∈ B))
    (x : Fin n → T) :
    (1 / 4 : ℝ) * #T.powerset ≤ ∑ B ∈ T.powerset, err T (answer L (f B) x) (f B) := by
  -- a point outside the sample is labelled wrongly for exactly half of the labellings
  have half : ∀ t ∈ T, (∀ i, (x i : X) ≠ t) →
      ∑ B ∈ T.powerset, (if answer L (f B) x t ≠ f B t then (1 : ℝ) else 0) =
        2 ^ (2 * n - 1) := by
    intro t ht hx
    have split : ∀ F : Finset X → ℝ, ∑ B ∈ T.powerset, F B =
        ∑ B ∈ (T.erase t).powerset, (F B + F (insert t B)) := by
      intro F
      conv_lhs => rw [← insert_erase ht]
      rw [sum_powerset_insert (notMem_erase t T), ← sum_add_distrib]
    rw [split]
    have pair : ∀ B ∈ (T.erase t).powerset,
        ((if answer L (f B) x t ≠ f B t then (1 : ℝ) else 0) +
          if answer L (f (insert t B)) x t ≠ f (insert t B) t then (1 : ℝ) else 0) = 1 := by
      intro B hB
      have hB : t ∉ B := fun h => notMem_erase t T (mem_powerset.1 hB h)
      have same : answer L (f (insert t B)) x = answer L (f B) x := by
        unfold answer
        congr 1
        funext i
        rw [hf _ _ (x i).2, hf _ _ (x i).2]
        simp [hx i]
      rw [same, hf _ t ht, hf _ t ht]
      cases answer L (f B) x t <;> simp [hB]
    rw [sum_congr rfl pair, sum_const, card_powerset, card_erase_of_mem ht, hT]
    simp
  -- at least `n` points lie outside the sample
  set U : Finset X := T \ univ.image fun i => (x i : X)
  have hU : n ≤ #U := by
    have h1 : #(univ.image fun i => (x i : X)) ≤ n := by
      simpa using card_image_le (s := (univ : Finset (Fin n))) (f := fun i => (x i : X))
    have h2 : #T - #(univ.image fun i => (x i : X)) ≤ #U := le_card_sdiff _ _
    omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have count : (n : ℝ) * 2 ^ (2 * n - 1) ≤
      ∑ B ∈ T.powerset, (#{t ∈ T | answer L (f B) x t ≠ f B t} : ℝ) := by
    calc (n : ℝ) * 2 ^ (2 * n - 1) ≤ #U * 2 ^ (2 * n - 1) := by gcongr
      _ = ∑ t ∈ U, ∑ B ∈ T.powerset, (if answer L (f B) x t ≠ f B t then (1 : ℝ) else 0) := by
          rw [sum_congr rfl fun t ht => half t (mem_sdiff.1 ht).1 fun i e =>
            (mem_sdiff.1 ht).2 (mem_image.2 ⟨i, mem_univ _, e⟩), sum_const, nsmul_eq_mul]
      _ ≤ ∑ t ∈ T, ∑ B ∈ T.powerset, (if answer L (f B) x t ≠ f B t then (1 : ℝ) else 0) := by
          refine sum_le_sum_of_subset_of_nonneg sdiff_subset fun t _ _ => sum_nonneg fun B _ => ?_
          split_ifs <;> norm_num
      _ = _ := by
          rw [sum_comm]
          refine sum_congr rfl fun B _ => ?_
          rw [sum_boole]
  have hp : (2 : ℝ) ^ (2 * n) = 2 * 2 ^ (2 * n - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  simp only [err]
  rw [← sum_div, le_div_iff₀ (by rw [hT]; push_cast; positivity), card_powerset, hT]
  push_cast
  rw [hp]
  linarith

/-- `prob.learning.lower.proof`. If the class `H` has infinite dimension, then for every `n ≥ 1`
and every learner `L` there are a finite set `T` and a function in `H` for which the error of the
answer is at least `1 / 8` with a probability of at least `1 / 7`. -/
theorem lower (H : Set (X → Bool)) (hH : DimInfinite (setsOf H)) (n : ℕ) (hn : 1 ≤ n)
    (L : (Fin n → X × Bool) → X → Bool) :
    ∃ T : Finset X, T.Nonempty ∧ ∃ f ∈ H,
      1 / 7 ≤ prob T fun x : Fin n → T => 1 / 8 ≤ err T (answer L f x) f := by
  classical
  obtain ⟨T, hT, hc⟩ := hH.exists_card_eq (2 * n)
  have hne : T.Nonempty := card_pos.1 (by omega)
  choose g hgH hg using (shatters_setsOf_iff H T).1 hT
  set f : Finset X → X → Bool := fun B => g fun t => decide (t ∈ B)
  have s1 := mean_labellings L hc hn f fun B t ht => hg _ t ht
  -- Step 2: exchange the two means
  obtain ⟨B, _, hB⟩ : ∃ B ∈ T.powerset,
      (1 / 4 : ℝ) * (#T : ℝ) ^ n ≤ ∑ x : Fin n → T, err T (answer L (f B) x) (f B) := by
    apply exists_le_of_sum_le ⟨∅, empty_mem_powerset T⟩
    rw [sum_comm, sum_const, nsmul_eq_mul]
    calc (#T.powerset : ℝ) * (1 / 4 * (#T : ℝ) ^ n)
        = ∑ _x : Fin n → T, (1 / 4 : ℝ) * #T.powerset := by
          rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_coe]
          push_cast
          ring
      _ ≤ _ := sum_le_sum fun x _ => s1 x
  refine ⟨T, hne, f B, hgH _, ?_⟩
  -- Step 3: from the mean to the probability
  have hT0 : (0 : ℝ) < (#T : ℝ) ^ n := pow_pos (Nat.cast_pos.2 (card_pos.2 hne)) _
  set c : ℝ := (#{x : Fin n → T | 1 / 8 ≤ err T (answer L (f B) x) (f B)} : ℝ)
  have up : ∑ x : Fin n → T, err T (answer L (f B) x) (f B) ≤ 1 / 8 * (#T : ℝ) ^ n + 7 / 8 * c := by
    calc ∑ x : Fin n → T, err T (answer L (f B) x) (f B)
        ≤ ∑ x : Fin n → T, ((1 / 8 : ℝ) +
            7 / 8 * if 1 / 8 ≤ err T (answer L (f B) x) (f B) then 1 else 0) := by
          refine sum_le_sum fun x _ => ?_
          split_ifs with h
          · have := err_le_one T (answer L (f B) x) (f B)
            linarith
          · linarith
      _ = _ := by
          rw [sum_add_distrib, ← mul_sum, sum_boole, sum_const, nsmul_eq_mul, card_univ,
            Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
          push_cast
          ring
  rw [prob, le_div_iff₀ hT0]
  change 1 / 7 * (#T : ℝ) ^ n ≤ c
  linarith

/-- The first consequence in `prob.learning.lower`: for no `n` is there a method that has an error
below `1 / 8` with a probability above `6 / 7` for all finite sets `T` and all `f` in `H`. -/
theorem no_method (H : Set (X → Bool)) (hH : DimInfinite (setsOf H)) (n : ℕ) (hn : 1 ≤ n) :
    ¬ ∃ L : (Fin n → X × Bool) → X → Bool, ∀ T : Finset X, T.Nonempty → ∀ f ∈ H,
      6 / 7 < prob T fun x : Fin n → T => err T (answer L f x) f < 1 / 8 := by
  classical
  rintro ⟨L, h⟩
  obtain ⟨T, hT, f, hf, h1⟩ := lower H hH n hn L
  have h2 := h T hT f hf
  have hT0 : (0 : ℝ) < (#T : ℝ) ^ n := pow_pos (Nat.cast_pos.2 (card_pos.2 hT)) _
  rw [prob, le_div_iff₀ hT0] at h1
  rw [prob, lt_div_iff₀ hT0] at h2
  have h3 := card_filter_add_card_filter_not (s := (univ : Finset (Fin n → T)))
    (fun x => err T (answer L f x) f < 1 / 8)
  simp only [not_lt, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] at h3
  have h4 : (_ : ℝ) = _ := congrArg (Nat.cast (R := ℝ)) h3
  push_cast at h4
  linarith

/-- The last remark in `prob.learning.lower`: for the distribution on one point the learner that
repeats the label of a single example makes no error. -/
theorem one_point (a : X) (f : X → Bool) (x : Fin 1 → ({a} : Finset X)) :
    err {a} (answer (fun e _ => (e 0).2) f x) f = 0 := by
  have : (x 0 : X) = a := mem_singleton.1 (x 0).2
  simp [err, answer, this]

end Arche.Lessons.Learning.Lower
