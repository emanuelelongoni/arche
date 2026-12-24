import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

open Set

namespace Arche.Lessons.Recognition.Line

variable {X : Type*} [LinearOrder X]

/-- Step 1. The countable part is a copy of the rational numbers. -/
lemma countablePart [Nonempty X] (ends : ∀ x : X, ∃ y z, y < x ∧ x < z)
    (D : Set X) (hD : D.Countable) (between : ∀ x y : X, x < y → ∃ d ∈ D, x < d ∧ d < y) :
    Nonempty (D ≃o ℚ) := by
  have : Countable D := hD.to_subtype
  have dense : DenselyOrdered D := ⟨fun p q h => by
    obtain ⟨d, hd, h₁, h₂⟩ := between p q h
    exact ⟨⟨d, hd⟩, h₁, h₂⟩⟩
  have noMin : NoMinOrder D := ⟨fun d => by
    obtain ⟨y, _, hy, _⟩ := ends d
    obtain ⟨e, he, _, h⟩ := between y d hy
    exact ⟨⟨e, he⟩, h⟩⟩
  have noMax : NoMaxOrder D := ⟨fun d => by
    obtain ⟨_, z, _, hz⟩ := ends d
    obtain ⟨e, he, h, _⟩ := between d z hz
    exact ⟨⟨e, he⟩, h⟩⟩
  have nonempty : Nonempty D := by
    obtain ⟨x⟩ := ‹Nonempty X›
    obtain ⟨y, _, hy, _⟩ := ends x
    obtain ⟨e, he, _⟩ := between y x hy
    exact ⟨⟨e, he⟩⟩
  exact Order.iso_of_countable_dense D ℚ

variable {D : Set X}

/-- The values at the elements of `D` that lie below `x`. -/
def below (φ : D ≃o ℚ) (x : X) : Set ℝ := {r | ∃ d : D, (d : X) < x ∧ r = φ d}

/-- The map of step 2. -/
noncomputable def value (φ : D ≃o ℚ) (x : X) : ℝ := sSup (below φ x)

lemma below_nonempty (ends : ∀ x : X, ∃ y z, y < x ∧ x < z)
    (between : ∀ x y : X, x < y → ∃ d ∈ D, x < d ∧ d < y) (φ : D ≃o ℚ) (x : X) :
    (below φ x).Nonempty := by
  obtain ⟨y, _, hy, _⟩ := ends x
  obtain ⟨d, hd, _, h⟩ := between y x hy
  exact ⟨_, ⟨d, hd⟩, h, rfl⟩

lemma below_le (φ : D ≃o ℚ) {x : X} {e : D} (h : x ≤ e) :
    (φ e : ℝ) ∈ upperBounds (below φ x) := by
  rintro _ ⟨d, hd, rfl⟩
  exact_mod_cast φ.monotone (show d ≤ e from (hd.trans_le h).le)

lemma below_bdd (ends : ∀ x : X, ∃ y z, y < x ∧ x < z)
    (between : ∀ x y : X, x < y → ∃ d ∈ D, x < d ∧ d < y) (φ : D ≃o ℚ) (x : X) :
    BddAbove (below φ x) := by
  obtain ⟨_, z, _, hz⟩ := ends x
  obtain ⟨e, he, h, _⟩ := between x z hz
  exact ⟨_, below_le φ (e := ⟨e, he⟩) h.le⟩

/-- Step 2. The map preserves the strict order. -/
lemma value_lt (ends : ∀ x : X, ∃ y z, y < x ∧ x < z)
    (between : ∀ x y : X, x < y → ∃ d ∈ D, x < d ∧ d < y) (φ : D ≃o ℚ) {x y : X} (h : x < y) :
    value φ x < value φ y := by
  obtain ⟨d, hd, xd, dy⟩ := between x y h
  obtain ⟨e, he, de, ey⟩ := between d y dy
  calc value φ x ≤ φ ⟨d, hd⟩ :=
        csSup_le (below_nonempty ends between φ x) (below_le φ (e := ⟨d, hd⟩) xd.le)
    _ < φ ⟨e, he⟩ := by exact_mod_cast φ.strictMono (show (⟨d, hd⟩ : D) < ⟨e, he⟩ from de)
    _ ≤ value φ y := le_csSup (below_bdd ends between φ y) ⟨⟨e, he⟩, ey, rfl⟩

/-- Step 3. The map is surjective. -/
lemma value_surjective (ends : ∀ x : X, ∃ y z, y < x ∧ x < z)
    (complete : ∀ S : Set X, S.Nonempty → BddAbove S → ∃ x, IsLUB S x)
    (between : ∀ x y : X, x < y → ∃ d ∈ D, x < d ∧ d < y) (φ : D ≃o ℚ) :
    Function.Surjective (value φ) := by
  intro r
  let S : Set X := {x | ∃ d : D, (d : X) = x ∧ (φ d : ℝ) < r}
  have upper (s : ℚ) (hs : r < s) : ((φ.symm s : D) : X) ∈ upperBounds S := by
    rintro _ ⟨d, rfl, hd⟩
    have : φ d < s := by exact_mod_cast hd.trans hs
    exact (φ.lt_symm_apply.mpr this).le
  obtain ⟨q, hq⟩ := exists_rat_lt r
  obtain ⟨p, hp⟩ := exists_rat_gt r
  obtain ⟨x, hx⟩ := complete S ⟨_, φ.symm q, rfl, by simpa using hq⟩ ⟨_, upper p hp⟩
  refine ⟨x, le_antisymm ?_ ?_⟩
  · refine le_of_forall_gt_imp_ge_of_dense fun u hu => ?_
    obtain ⟨s, rs, su⟩ := exists_rat_btwn hu
    refine le_trans ?_ su.le
    have xs : x ≤ (φ.symm s : D) := hx.2 (upper s rs)
    simpa [value] using csSup_le (below_nonempty ends between φ x) (below_le φ xs)
  · refine le_of_forall_lt_imp_le_of_dense fun u hu => ?_
    obtain ⟨s, us, sr⟩ := exists_rat_btwn hu
    obtain ⟨t, st, tr⟩ := exists_rat_btwn sr
    refine us.le.trans ?_
    have h₁ : ((φ.symm s : D) : X) < (φ.symm t : D) :=
      φ.symm.strictMono (by exact_mod_cast st)
    have h₂ : ((φ.symm t : D) : X) ≤ x := hx.1 ⟨φ.symm t, rfl, by simpa using tr⟩
    exact le_csSup (below_bdd ends between φ x) ⟨φ.symm s, h₁.trans_le h₂, by simp⟩

/-- top.characterisations.line.proof. A nonempty total order without ends that is complete and has
a countable subset between any two points is isomorphic to the order of the real numbers. -/
theorem line {X : Type*} [LinearOrder X] [Nonempty X]
    (ends : ∀ x : X, ∃ y z, y < x ∧ x < z)
    (complete : ∀ S : Set X, S.Nonempty → BddAbove S → ∃ x, IsLUB S x)
    (countable : ∃ D : Set X, D.Countable ∧ ∀ x y : X, x < y → ∃ d ∈ D, x < d ∧ d < y) :
    ∃ f : X → ℝ, Function.Bijective f ∧ ∀ x y, x < y ↔ f x < f y := by
  obtain ⟨D, hD, between⟩ := countable
  obtain ⟨φ⟩ := countablePart ends D hD between
  have mono : StrictMono (value φ) := fun _ _ h => value_lt ends between φ h
  exact ⟨value φ, ⟨mono.injective, value_surjective ends complete between φ⟩,
    fun _ _ => mono.lt_iff_lt.symm⟩

end Arche.Lessons.Recognition.Line
