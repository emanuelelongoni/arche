import Arche.Lessons.InfiniteSets.Hartogs
import Arche.Lessons.OrdinalSets.OmegaOne

/-! The least ordinal that does not fit into a set (`logic.ordinals.next`). The ordinal `α`, read as
the set of all smaller ordinals, is `Set.Iio α`. -/

namespace Arche.Lessons.Next.N8Ordinals.NextSize

open Set Function
open scoped Ordinal

universe u v w

/-- There is an injective map from `A` to `B`. -/
def Fits (A : Type v) (B : Type w) : Prop := ∃ i : A → B, Injective i

/-- `A` is smaller than `B`: it has an injective map to `B`, and `B` has none to `A`. -/
def Smaller (A : Type v) (B : Type w) : Prop := Fits A B ∧ ¬ Fits B A

lemma Fits.trans {A : Type u} {B : Type v} {C : Type w} : Fits A B → Fits B C → Fits A C :=
  fun ⟨i, hi⟩ ⟨j, hj⟩ => ⟨j ∘ i, hj.comp hi⟩

/-- An ordinal is a subset of each ordinal that is not smaller. -/
lemma fits_of_le {α β : Ordinal.{u}} (h : α ≤ β) : Fits (Iio α) (Iio β) :=
  ⟨inclusion (Iio_subset_Iio h), inclusion_injective _⟩

/-- A well-ordered set can be replaced by an ordinal. -/
lemma replace {A : Type u} (r : A → A → Prop) [IsWellOrder A r] :
    ∃ ξ : Ordinal.{u}, Fits A (Iio ξ) ∧ Fits (Iio ξ) A :=
  ⟨Ordinal.type r, ⟨(Ordinal.enum r).symm, (Ordinal.enum r).symm.injective⟩,
    ⟨Ordinal.enum r, (Ordinal.enum r).injective⟩⟩

/-- Every set can be well-ordered, so it can be replaced by an ordinal. -/
lemma line (A : Type u) : ∃ ξ : Ordinal.{u}, Fits A (Iio ξ) ∧ Fits (Iio ξ) A :=
  replace (WellOrderingRel : A → A → Prop)

variable {X : Type u}

/-- Step 1: there is a least ordinal without an injective map to `X`. -/
lemma exists_least (X : Type u) : ∃ η : Ordinal.{u}, IsLeast {α : Ordinal.{u} | ¬ Fits (Iio α) X} η := by
  obtain ⟨Y, r, _, none⟩ := InfiniteSets.Hartogs.hartogs X
  obtain ⟨ξ, hξ, _⟩ := replace r
  have ne : {α : Ordinal.{u} | ¬ Fits (Iio α) X}.Nonempty :=
    ⟨ξ, fun h => (hξ.trans h).elim fun i hi => none.false ⟨i, hi⟩⟩
  exact ⟨_, wellFounded_lt.min_mem _ ne, fun α hα => not_lt.mp (wellFounded_lt.not_lt_min _ hα)⟩

/-- Step 2: `X` is smaller than `η`. -/
lemma smaller {η : Ordinal.{u}} (hη : IsLeast {α : Ordinal.{u} | ¬ Fits (Iio α) X} η) :
    Smaller X (Iio η) := by
  obtain ⟨ξ, there, back⟩ := line X
  have lt : ξ < η := by
    by_contra h
    exact hη.1 ((fits_of_le (not_lt.mp h)).trans back)
  exact ⟨there.trans (fits_of_le lt.le), hη.1⟩

/-- Step 3: `η` has an injective map to each set that is larger than `X`. -/
lemma fits_larger {η : Ordinal.{u}} (hη : IsLeast {α : Ordinal.{u} | ¬ Fits (Iio α) X} η)
    {Y : Type u} (hY : Smaller X Y) : Fits (Iio η) Y := by
  obtain ⟨ζ, there, back⟩ := line Y
  have le : η ≤ ζ := by
    by_contra h
    have fits : Fits (Iio ζ) X := by
      by_contra q
      exact h (hη.2 q)
    exact hY.2 (there.trans fits)
  exact (fits_of_le le).trans back

/-- Step 4: for `X = ℕ` the ordinal `η` is the set of all finite or countable ordinals. -/
lemma naturals {η : Ordinal.{0}} (hη : IsLeast {α : Ordinal.{0} | ¬ Fits (Iio α) ℕ} η) :
    Iio η = {α : Ordinal.{0} | (Iio α).Countable} := by
  have key : ∀ α : Ordinal.{0}, Fits (Iio α) ℕ ↔ (Iio α).Countable := fun α =>
    (countable_iff_exists_injective _).symm.trans countable_coe_iff
  ext α
  constructor
  · intro h
    by_contra q
    exact not_le.mpr h (hη.2 fun f => q ((key α).mp f))
  · intro h
    by_contra q
    exact hη.1 ((fits_of_le (not_lt.mp q)).trans ((key α).mpr h))

/-- **logic.ordinals.next.proof**. Among the ordinals without an injective map to `X` there is a least
one, `η`. (a) `X` is smaller than `η`. (b) `η` has an injective map to every set `Y` that is larger
than `X`, so no size lies between those of `X` and of `η`. For `X = ℕ` the ordinal `η` is the set of all
finite or countable ordinals, that is `ω₁`, and it has an injective map to `ℝ`. -/
theorem next_size :
    (∀ X : Type u, ∃ η : Ordinal.{u}, IsLeast {α : Ordinal.{u} | ¬ Fits (Iio α) X} η ∧
      Smaller X (Iio η) ∧
      (∀ Y : Type u, Smaller X Y → Fits (Iio η) Y) ∧
      ¬ ∃ Y : Type u, Smaller X Y ∧ Smaller Y (Iio η)) ∧
    ∀ η : Ordinal.{0}, IsLeast {α : Ordinal.{0} | ¬ Fits (Iio α) ℕ} η →
      Iio η = {α : Ordinal.{0} | (Iio α).Countable} ∧ η = ω₁ ∧ Fits (Iio η) ℝ := by
  constructor
  · intro X
    obtain ⟨η, hη⟩ := exists_least X
    exact ⟨η, hη, smaller hη, fun Y hY => fits_larger hη hY,
      fun ⟨Y, hY, small⟩ => small.2 (fits_larger hη hY)⟩
  · intro η hη
    refine ⟨naturals hη, Iio_injective ?_, fits_larger hη ⟨⟨_, Nat.cast_injective⟩, fun h => ?_⟩⟩
    · rw [naturals hη]
      ext α
      exact OrdinalSets.OmegaOne.smallOrd α
    · exact not_countable ((countable_iff_exists_injective ℝ).mpr h)

end Arche.Lessons.Next.N8Ordinals.NextSize
