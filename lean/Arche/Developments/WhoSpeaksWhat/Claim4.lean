import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Order.Bounds.Basic

set_option autoImplicit false

namespace Arche.Developments.WhoSpeaksWhat.Claim4

/-!
Certificate for the claim `m4` of `dev.alg.closure.from-relation.who-speaks-what`, stated in the section
"Numbers out of a table". For a set `A` of rational numbers `upperBounds A` is the set of all its rational
upper bounds, and `lowerBounds B` the set of all rational lower bounds of `B`.
-/

/-- The rational numbers `x ≤ r`, for a real number `r`. -/
def upTo (r : ℝ) : Set ℚ := {x | (x : ℝ) ≤ r}

/-- All fractions `x` with `x < 0` or `x² < 2`. -/
def gap : Set ℚ := {x | x < 0 ∨ x ^ 2 < 2}

/-- The other side: all fractions `y > 0` with `y² > 2`. -/
def above : Set ℚ := {y | 0 < y ∧ 2 < y ^ 2}

/-- The sets `x ≤ r` come back unchanged: between `r` and a larger `x` there is a fraction. -/
theorem upTo_closed (r : ℝ) : lowerBounds (upperBounds (upTo r)) = upTo r := by
  refine Set.Subset.antisymm (fun x hx => ?_) (subset_lowerBounds_upperBounds _)
  by_contra h
  have hr : r < x := not_le.1 h
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn hr
  have : x ≤ q := hx fun z hz => by exact_mod_cast (le_trans hz h1.le : (z : ℝ) ≤ q)
  exact absurd (Rat.cast_lt.1 h2) (not_lt.2 this)

/-- A closed set that is neither empty nor everything is bounded, and consists of all fractions up to its
real supremum. -/
theorem eq_upTo {A : Set ℚ} (h : lowerBounds (upperBounds A) = A) (h0 : A.Nonempty)
    (h1 : A ≠ Set.univ) : ∃ r : ℝ, A = upTo r := by
  have hb : (upperBounds A).Nonempty := by
    rw [← Set.ne_empty_iff_nonempty]
    intro e
    rw [e, lowerBounds_empty] at h
    exact h1 h.symm
  obtain ⟨b, hb⟩ := hb
  have bdd : BddAbove ((fun x : ℚ => (x : ℝ)) '' A) :=
    ⟨b, Set.forall_mem_image.2 fun x hx => Rat.cast_le.2 (hb hx)⟩
  refine ⟨sSup ((fun x : ℚ => (x : ℝ)) '' A), Set.Subset.antisymm
    (fun x hx => le_csSup bdd (Set.mem_image_of_mem _ hx)) fun x hx => ?_⟩
  rw [← h]
  intro y hy
  have : sSup ((fun x : ℚ => (x : ℝ)) '' A) ≤ y :=
    csSup_le (h0.image _) (Set.forall_mem_image.2 fun z hz => Rat.cast_le.2 (hy hz))
  exact Rat.cast_le.1 (le_trans hx this)

theorem upTo_mono {r s : ℝ} (h : upTo r ⊆ upTo s) : r ≤ s := by
  by_contra hn
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn (not_le.1 hn)
  exact absurd (h (show q ∈ upTo r from h2.le)) (not_le.2 h1)

theorem mem_above (y : ℚ) : y ∈ above ↔ √2 < y := by
  constructor
  · rintro ⟨h0, h⟩
    exact (Real.sqrt_lt' (by exact_mod_cast h0)).2 (by exact_mod_cast h)
  · intro h
    have h0 : (0 : ℝ) < y := (Real.sqrt_nonneg 2).trans_lt h
    exact ⟨by exact_mod_cast h0, by exact_mod_cast (Real.sqrt_lt' h0).1 h⟩

theorem mem_gap (x : ℚ) : x ∈ gap ↔ (x : ℝ) < √2 := by
  rcases lt_or_ge x 0 with h | h
  · exact ⟨fun _ => lt_of_lt_of_le (by exact_mod_cast h) (Real.sqrt_nonneg 2), fun _ => .inl h⟩
  · rw [Real.lt_sqrt (by exact_mod_cast h)]
    exact ⟨fun hx => by exact_mod_cast hx.resolve_left (not_lt.2 h), fun hx => .inr (by exact_mod_cast hx)⟩

theorem ne_sqrt (x : ℚ) : (x : ℝ) ≠ √2 := fun h => irrational_sqrt_two ⟨x, h⟩

theorem gap_eq : gap = upTo √2 := by
  ext x
  exact (mem_gap x).trans ⟨le_of_lt, fun h => lt_of_le_of_ne h (ne_sqrt x)⟩

theorem upper_gap : upperBounds gap = above := by
  ext y
  rw [mem_above]
  refine ⟨fun hy => ?_, fun hy x hx => ?_⟩
  · by_contra h
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn (lt_of_le_of_ne (not_lt.1 h) (ne_sqrt y))
    exact absurd (hy ((mem_gap q).2 h2)) (not_le.2 (Rat.cast_lt.1 h1))
  · exact (Rat.cast_lt.1 (((mem_gap x).1 hx).trans hy)).le

/-- Claim m4. A set `A` of fractions is the set of the lower bounds of its upper bounds exactly when it is
empty, or all of `ℚ`, or the set of all fractions `x ≤ r` for a real number `r`. Different `r` give
different sets, and none of these is empty or all of `ℚ`. The upper bounds of the set of all `x` with
`x < 0` or `x² < 2` are the `y > 0` with `y² > 2`, and the lower bounds of these are the set again; it has
no largest element, and its counterpart has no smallest one. The set of all `x < 1/2` is not closed: there
and back gives all `x ≤ 1/2`. -/
theorem certificate :
    (∀ A : Set ℚ, lowerBounds (upperBounds A) = A ↔
      A = ∅ ∨ A = Set.univ ∨ ∃ r : ℝ, A = {x : ℚ | (x : ℝ) ≤ r}) ∧
    (∀ r s : ℝ, r ≠ s → {x : ℚ | (x : ℝ) ≤ r} ≠ {x : ℚ | (x : ℝ) ≤ s}) ∧
    (∀ r : ℝ, {x : ℚ | (x : ℝ) ≤ r} ≠ ∅ ∧ {x : ℚ | (x : ℝ) ≤ r} ≠ Set.univ) ∧
    (upperBounds {x : ℚ | x < 0 ∨ x ^ 2 < 2} = {y : ℚ | 0 < y ∧ 2 < y ^ 2} ∧
      lowerBounds {y : ℚ | 0 < y ∧ 2 < y ^ 2} = {x : ℚ | x < 0 ∨ x ^ 2 < 2} ∧
      (¬ ∃ m, IsGreatest {x : ℚ | x < 0 ∨ x ^ 2 < 2} m) ∧
      ¬ ∃ m, IsLeast {y : ℚ | 0 < y ∧ 2 < y ^ 2} m) ∧
    lowerBounds (upperBounds {x : ℚ | x < 1 / 2}) = {x : ℚ | x ≤ 1 / 2} := by
  refine ⟨fun A => ⟨fun h => ?_, ?_⟩, fun r s h e => h (le_antisymm (upTo_mono e.subset)
    (upTo_mono e.symm.subset)), fun r => ⟨fun e => ?_, fun e => ?_⟩, ⟨upper_gap, ?_, ?_, ?_⟩, ?_⟩
  · rcases A.eq_empty_or_nonempty with h0 | h0
    · exact .inl h0
    · by_cases h1 : A = Set.univ
      · exact .inr (.inl h1)
      · exact .inr (.inr (eq_upTo h h0 h1))
  · rintro (rfl | rfl | ⟨r, rfl⟩)
    · rw [upperBounds_empty, NoBotOrder.lowerBounds_univ]
    · rw [NoTopOrder.upperBounds_univ, lowerBounds_empty]
    · exact upTo_closed r
  · obtain ⟨q, hq⟩ := exists_rat_lt r
    exact (e.subset hq.le : q ∈ (∅ : Set ℚ))
  · obtain ⟨q, hq⟩ := exists_rat_gt r
    exact absurd (e.symm.subset (Set.mem_univ q)) (not_le.2 hq)
  · change lowerBounds above = gap
    rw [← upper_gap, gap_eq, upTo_closed]
  · rintro ⟨m, hm, h⟩
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn ((mem_gap m).1 hm)
    exact absurd (h ((mem_gap q).2 h2)) (not_le.2 (Rat.cast_lt.1 h1))
  · rintro ⟨m, hm, h⟩
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn ((mem_above m).1 hm)
    exact absurd (h ((mem_above q).2 h1)) (not_le.2 (Rat.cast_lt.1 h2))
  · have : upperBounds {x : ℚ | x < 1 / 2} = Set.Ici (1 / 2) := upperBounds_Iio
    rw [this, lowerBounds_Ici]
    rfl

end Arche.Developments.WhoSpeaksWhat.Claim4
