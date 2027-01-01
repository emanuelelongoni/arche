import Arche.Developments.MissingBorder.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Rat.Cast.Order

set_option autoImplicit false

namespace Arche.Developments.MissingBorder.Claim13

/-!
Certificate for the claim `m13` of `dev.ana.line.supremum.the-missing-border`, stated in the solution of
the problem "Every cut has a border".
-/

/-- Every number is in one of the two crowds `L` and `U`, neither is empty, and each number of `L` is
smaller than each number of `U`. (In an ordered field no number is smaller than itself, so there no
number is in both.) -/
def Cut {K : Type*} [LT K] (L U : Set K) : Prop :=
  L.Nonempty ∧ U.Nonempty ∧ L ∪ U = Set.univ ∧ ∀ l ∈ L, ∀ u ∈ U, l < u

/-- Never both: the number in the middle between a last one below and a first one above would be in
neither crowd. -/
theorem not_both {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {L U : Set K}
    (h : Cut L U) : ¬ ((∃ l, IsGreatest L l) ∧ ∃ u, IsLeast U u) := by
  rintro ⟨⟨l, hl, a⟩, u, hu, b⟩
  have lt := h.2.2.2 l hl u hu
  have m : (l + u) / 2 ∈ L ∪ U := h.2.2.1 ▸ Set.mem_univ _
  rcases m with m | m
  · linarith [a m]
  · linarith [b m]

/-- The fractions that are not positive, and the positive ones whose square is less than 2. -/
def below : Set ℚ := {r | r ≤ 0 ∨ r ^ 2 < 2}

/-- The positive fractions whose square is greater than 2. -/
def beyond : Set ℚ := {r | 0 < r ∧ 2 < r ^ 2}

theorem paper : Cut below beyond := by
  refine ⟨⟨0, .inl le_rfl⟩, ⟨2, by norm_num, by norm_num⟩, ?_, ?_⟩
  · ext r
    simp only [below, beyond, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    rcases le_or_gt r 0 with h | h
    · exact .inl (.inl h)
    · rcases lt_or_gt_of_ne (no_fraction r) with k | k
      · exact .inl (.inr k)
      · exact .inr ⟨h, k⟩
  · rintro l (hl | hl) u ⟨p, hu⟩
    · linarith
    · exact lt_of_pow_lt_pow_left₀ 2 p.le (hl.trans hu)

/-- The claim `m13`. -/
theorem certificate :
    -- the real numbers: a last one below or a first one above, and not both
    (∀ L U : Set ℝ, Cut L U →
      ((∃ l, IsGreatest L l) ∨ ∃ u, IsLeast U u) ∧ ¬ ((∃ l, IsGreatest L l) ∧ ∃ u, IsLeast U u)) ∧
    -- the fractions: never both
    (∀ L U : Set ℚ, Cut L U → ¬ ((∃ l, IsGreatest L l) ∧ ∃ u, IsLeast U u)) ∧
    -- and each of the three other cases occurs: only a last one, only a first one, neither
    (∃ L U : Set ℚ, Cut L U ∧ (∃ l, IsGreatest L l) ∧ ¬ ∃ u, IsLeast U u) ∧
    (∃ L U : Set ℚ, Cut L U ∧ (¬ ∃ l, IsGreatest L l) ∧ ∃ u, IsLeast U u) ∧
    (∃ L U : Set ℚ, Cut L U ∧ (¬ ∃ l, IsGreatest L l) ∧ ¬ ∃ u, IsLeast U u) := by
  refine ⟨fun L U h => ⟨?_, not_both h⟩, fun L U h => not_both h, ?_, ?_, ?_⟩
  · obtain ⟨ne, ⟨u, hu⟩, all, lt⟩ := h
    have lub : IsLUB L (sSup L) := isLUB_csSup ne ⟨u, fun l hl => (lt l hl u hu).le⟩
    have m : sSup L ∈ L ∪ U := all ▸ Set.mem_univ _
    rcases m with m | m
    · exact .inl ⟨_, m, lub.1⟩
    · exact .inr ⟨_, m, fun v hv => lub.2 fun l hl => (lt l hl v hv).le⟩
  · have c : Cut (Set.Iic (0 : ℚ)) (Set.Ioi 0) :=
      ⟨⟨0, Set.mem_Iic.2 le_rfl⟩, ⟨1, Set.mem_Ioi.2 one_pos⟩, Set.Iic_union_Ioi, fun _ hl _ hu => lt_of_le_of_lt hl hu⟩
    have g : ∃ l, IsGreatest (Set.Iic (0 : ℚ)) l := ⟨0, isGreatest_Iic⟩
    exact ⟨_, _, c, g, fun u => not_both c ⟨g, u⟩⟩
  · have c : Cut (Set.Iio (0 : ℚ)) (Set.Ici 0) :=
      ⟨⟨-1, by norm_num⟩, ⟨0, Set.mem_Ici.2 le_rfl⟩, Set.Iio_union_Ici, fun _ hl _ hu => lt_of_lt_of_le hl hu⟩
    have g : ∃ u, IsLeast (Set.Ici (0 : ℚ)) u := ⟨0, isLeast_Ici⟩
    exact ⟨_, _, c, fun l => not_both c ⟨l, g⟩, g⟩
  · refine ⟨below, beyond, paper, ?_, ?_⟩
    · rintro ⟨l, hl, a⟩
      have one : (1 : ℚ) ≤ l := a (.inr (by norm_num))
      have sq : l ^ 2 < 2 := hl.resolve_left (by linarith)
      have s := step_up one_lt_two (by linarith) sq
      exact absurd (a (.inr s.2)) (not_le.2 s.1)
    · rintro ⟨u, hu, b⟩
      have s := step_down one_lt_two hu.1 hu.2
      exact absurd (b ⟨step_pos one_lt_two hu.1, s.2⟩) (not_le.2 s.1)

end Arche.Developments.MissingBorder.Claim13
