import Arche.Lessons.Next.N8Choice.Prediction

/-!
# Hats in a line, and a look into the future
-/

open Set

namespace Arche.Lessons.Next.N8Choice.Forecast

open Prediction

universe v

variable {C : Type v}

/-! ### Step 1: the persons `0, 1, 2, …`, each of whom sees the larger numbers -/

/-- A set of natural numbers of which every non-empty part has a largest number is finite. -/
lemma finite_of_largest {E : Set ℕ} (h : ∀ F ⊆ E, F.Nonempty → ∃ m, IsGreatest F m) :
    E.Finite := by
  rcases E.eq_empty_or_nonempty with rfl | ne
  · exact finite_empty
  · obtain ⟨m, hm⟩ := h E subset_rfl ne
    exact (finite_Iic m).subset fun n hn => hm.2 hn

/-- Part (a). -/
lemma line_of_hats (C : Type v) :
    ∃ f : (n : ℕ) → (Ioi n → C) → C, ∀ h : ℕ → C, {n | f n (fun m => h m) ≠ h n}.Finite := by
  rcases isEmpty_or_nonempty C with hC | hC
  · exact ⟨fun n g => g ⟨n + 1, Nat.lt_succ_self n⟩, fun h => (hC.false (h 0)).elim⟩
  -- the reverse order: `m` is before `n` if `m > n`
  obtain ⟨G, hG⟩ := (prediction ℕᵒᵈ C).1
  refine ⟨fun n g => G (OrderDual.toDual n) fun m => g ⟨OrderDual.ofDual m.1, m.2⟩,
    fun h => finite_of_largest fun F hF ne => ?_⟩
  obtain ⟨m, hm, least⟩ := hG (fun n => h (OrderDual.ofDual n)) (OrderDual.ofDual ⁻¹' F)
    (fun n hn => hF hn) ne
  exact ⟨OrderDual.ofDual m, hm, fun n hn => least (a := OrderDual.toDual n) hn⟩

/-! ### Step 2: one person for each integer -/

/-- Part (b), the method: the errors have a least element or there are none. So all persons far to
the left are right. -/
lemma integers [Nonempty C] {G : Forecaster ℤ C} (hG : ∀ h, WellOrdered (errors G h)) (h : ℤ → C) :
    (errors G h = ∅ ∨ ∃ m, IsLeast (errors G h) m) ∧
      ∃ k : ℤ, ∀ n < k, G n (past h n) = h n := by
  rcases (errors G h).eq_empty_or_nonempty with e | ne
  · refine ⟨.inl e, 0, fun n _ => ?_⟩
    by_contra c
    exact (e ▸ (show n ∈ errors G h from c) : n ∈ (∅ : Set ℤ))
  · obtain ⟨m, hm⟩ := hG h _ subset_rfl ne
    refine ⟨.inr ⟨m, hm⟩, m, fun n hn => ?_⟩
    by_contra c
    exact absurd (hm.2 (show n ∈ errors G h from c)) (not_le.2 hn)

/-- The numbers `0, 1, 2, …` are a well-ordered set of integers. -/
lemma naturals_wellOrdered : WellOrdered {n : ℤ | 0 ≤ n} := by
  intro F hF ne
  obtain ⟨m, hm, least⟩ := Int.exists_least_of_bdd (P := (· ∈ F)) ⟨0, fun z hz => hF hz⟩ ne
  exact ⟨m, hm, fun z hz => least z hz⟩

/-- Part (b), the limit: with two colours no method excludes infinitely many errors to the
right. -/
lemma errors_to_the_right (two : ∃ a b : C, a ≠ b) (G : Forecaster ℤ C) :
    ∃ h : ℤ → C, (∀ n, 0 ≤ n → G n (past h n) ≠ h n) ∧ (errors G h).Infinite := by
  obtain ⟨h, hh⟩ := prediction_sharp ℤ C two G _ naturals_wellOrdered
  exact ⟨h, hh, (Ici_infinite (0 : ℤ)).mono hh⟩

/-! ### Step 3: a look ahead -/

/-- The moments at which the history `k t`, named at the moment `t`, is wrong in every interval
`[t, t + ε)`. -/
def bad (k : ℝ → ℝ → C) (h : ℝ → C) : Set ℝ :=
  {t | ∀ ε > 0, ∃ s, t ≤ s ∧ s < t + ε ∧ k t s ≠ h s}

section
variable [Nonempty C] (r : (ℝ → C) → (ℝ → C) → Prop) [IsWellOrder (ℝ → C) r]

/-- If `t` is bad and `t < u`, then `h_t` comes strictly before `h_u`. -/
lemma bad_before (h : ℝ → C) {t u : ℝ} (lt : t < u)
    (ht : t ∈ bad (fun t => believed r t (past h t)) h) :
    r (believed r t (past h t)) (believed r u (past h u)) := by
  refine believed_before r h lt fun e => ?_
  obtain ⟨s, -, hs, ne⟩ := ht (u - t) (sub_pos.2 lt)
  apply ne
  change believed r t (past h t) s = h s
  rw [e, believed_past r h (by linarith)]

lemma bad_countable (h : ℝ → C) : (bad (fun t => believed r t (past h t)) h).Countable :=
  WellOrderedReals.countable_of_wellOrdered _ <|
    wellOrdered_of_increasing r (fun t => believed r t (past h t))
      fun _ hs _ _ lt => bad_before r h lt hs

end

/-- Certifies `x.set.choice.forecast.solution`. (a) The persons `0, 1, 2, …`, of whom `n` sees all
`m > n`, have a method with only finitely many errors. (b) For the integers, where `n` sees all
`m < n`, there is a method whose errors have a least element or do not occur, so that all persons
far to the left are right; and if there are two colours, then for every method there are hats with
errors at all of `0, 1, 2, …`. (c) There is a rule that names at each moment `t`, from the past
alone, a whole history, so that for each true history all moments `t` with at most countably many
exceptions have some `ε > 0` for which the named colours are right on `[t, t + ε)`. -/
theorem forecast (C : Type v) :
    (∃ f : (n : ℕ) → (Ioi n → C) → C, ∀ h : ℕ → C, {n | f n (fun m => h m) ≠ h n}.Finite) ∧
    ((∃ f : (n : ℤ) → (Iio n → C) → C, ∀ h : ℤ → C,
        ({n | f n (fun m => h m) ≠ h n} = ∅ ∨ ∃ m, IsLeast {n | f n (fun m => h m) ≠ h n} m) ∧
        ∃ k : ℤ, ∀ n < k, f n (fun m => h m) = h n) ∧
      ((∃ a b : C, a ≠ b) → ∀ f : (n : ℤ) → (Iio n → C) → C, ∃ h : ℤ → C,
        (∀ n, 0 ≤ n → f n (fun m => h m) ≠ h n) ∧ {n | f n (fun m => h m) ≠ h n}.Infinite)) ∧
    ∃ F : (t : ℝ) → (Iio t → C) → ℝ → C, ∀ h : ℝ → C,
      {t | ¬ ∃ ε > 0, ∀ s, t ≤ s → s < t + ε → F t (fun q => h q) s = h s}.Countable := by
  refine ⟨line_of_hats C, ⟨?_, fun two f => errors_to_the_right two f⟩, ?_⟩
  · rcases isEmpty_or_nonempty C with hC | hC
    · exact ⟨fun n g => g ⟨n - 1, by simp⟩, fun h => (hC.false (h 0)).elim⟩
    · obtain ⟨G, hG⟩ := (prediction ℤ C).1
      exact ⟨G, fun h => integers hG h⟩
  · rcases isEmpty_or_nonempty C with hC | hC
    · exact ⟨fun t g _ => g ⟨t - 1, by simp⟩, fun h => (hC.false (h 0)).elim⟩
    · refine ⟨fun t g => believed WellOrderingRel t g, fun h => ?_⟩
      refine Countable.mono ?_ (bad_countable WellOrderingRel h)
      intro t ht ε hε
      by_contra! c
      exact ht ⟨ε, hε, c⟩

end Arche.Lessons.Next.N8Choice.Forecast
