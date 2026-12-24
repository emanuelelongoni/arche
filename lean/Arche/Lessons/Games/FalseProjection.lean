import Arche.Lessons.Games.AnalyticMeasurable

namespace Arche.Lessons.Games.FalseProjection
open Set MeasureTheory Hierarchy
open scoped ENNReal

/-- The projection of a subset of a product to the first factor. -/
def proj {X Y : Type*} (B : Set (X × Y)) : Set X := {x | ∃ y, (x,y) ∈ B}

lemma proj_eq {X Y : Type*} (B : Set (X × Y)) : proj B = Prod.fst '' B := by
  ext x
  simp [proj]

/-- The false claim: projections of Borel sets are Borel sets. -/
def Claim : Prop := ∀ (X Y : Type) [TopologicalSpace X] [PolishSpace X] [TopologicalSpace Y]
  [PolishSpace Y] (B : Set (X × Y)), MeasurableSet[borel (X × Y)] B → MeasurableSet[borel X] (proj B)

/-- A closed set whose projection is no Borel set. -/
lemma closedSet : ∃ F : Set (N × N), IsClosed F ∧ MeasurableSet[borel (N × N)] F ∧
    ¬ MeasurableSet[borel N] (proj F) := by
  obtain ⟨A,hA,-,no⟩ := Analytic.diagonalSet
  obtain ⟨F,cl,rfl⟩ := (Analytic.projection A).mp hA
  let := borel (N × N)
  have : BorelSpace (N × N) := ⟨rfl⟩
  exact ⟨F,cl,cl.measurableSet,no⟩

/-- The set `{(x,y) : y > n}` in the plane. -/
def above (n : ℕ) : Set (ℝ × ℝ) := {p | p.2 > n}

/-- The rule that fails: these sets decrease and have no common point,
but each projection is the whole line. -/
lemma wrongRule : Antitone above ∧ (⋂ n, above n) = ∅ ∧ ∀ n, proj (above n) = univ := by
  refine ⟨fun a b h p hp => ?_,?_,fun n => eq_univ_of_forall fun x => ⟨n+1,?_⟩⟩
  · exact (Nat.cast_le.mpr h).trans_lt (show (b:ℝ) < p.2 from hp)
  · refine eq_empty_iff_forall_notMem.mpr fun p hp => ?_
    obtain ⟨n,hn⟩ := exists_nat_gt p.2
    exact lt_asymm hn (mem_iInter.mp hp n)
  · exact lt_add_one (n : ℝ)

section
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

lemma openSets {B : Set (X × Y)} (h : IsOpen B) : IsOpen (proj B) := by
  rw [proj_eq]
  exact isOpenMap_fst B h

lemma compactSets {B : Set (X × Y)} (h : IsCompact B) : IsCompact (proj B) := by
  rw [proj_eq]
  exact h.image continuous_fst

variable [PolishSpace X] [PolishSpace Y]

lemma injective {B : Set (X × Y)} (h : MeasurableSet[borel (X × Y)] B)
    (inj : InjOn Prod.fst B) : MeasurableSet[borel X] (proj B) := by
  let := borel X
  have : BorelSpace X := ⟨rfl⟩
  let := borel (X × Y)
  have : BorelSpace (X × Y) := ⟨rfl⟩
  rw [proj_eq]
  exact h.image_of_continuousOn_injOn continuous_fst.continuousOn inj

lemma analytic {B : Set (X × Y)} (h : MeasurableSet[borel (X × Y)] B) : AnalyticSet (proj B) := by
  rw [proj_eq]
  exact (Analytic.borelPair h).1.image_of_continuous continuous_fst
end

/-- `logic.games.false-projection.witness`. There is a closed subset of `𝒩 × 𝒩`, so a Borel set,
whose projection is no Borel set, so the claim is false; the rule on intersections of decreasing
sets fails; and what is true: projections of open sets are open, projections of compact sets are
compact, and for Borel subsets of products of Polish spaces the projection is a Borel set if it is
injective on the set, and it is always analytic and measurable for each finite Borel measure. -/
theorem falseProjection :
    (∃ F : Set (N × N), IsClosed F ∧ MeasurableSet[borel (N × N)] F ∧
      ¬ MeasurableSet[borel N] (proj F)) ∧
    ¬ Claim ∧
    (Antitone above ∧ (⋂ n, above n) = ∅ ∧ ∀ n, proj (above n) = univ) ∧
    (∀ (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] (B : Set (X × Y)),
      (IsOpen B → IsOpen (proj B)) ∧ (IsCompact B → IsCompact (proj B))) ∧
    (∀ (X Y : Type*) [TopologicalSpace X] [PolishSpace X] [TopologicalSpace Y] [PolishSpace Y]
      (B : Set (X × Y)), MeasurableSet[borel (X × Y)] B →
      (InjOn Prod.fst B → MeasurableSet[borel X] (proj B)) ∧ AnalyticSet (proj B) ∧
      ∀ [MeasurableSpace X] [BorelSpace X] (μ : Measure X), μ univ < ∞ →
        ∃ C D, MeasurableSet C ∧ MeasurableSet D ∧ C ⊆ proj B ∧ proj B ⊆ D ∧ μ (D \ C) = 0) := by
  refine ⟨closedSet,fun claim => ?_,wrongRule,fun X Y _ _ B => ⟨openSets,compactSets⟩,
    fun X Y _ _ _ _ B hB => ⟨injective hB,analytic hB,fun μ fin => ?_⟩⟩
  · obtain ⟨F,-,borel,no⟩ := closedSet
    exact no (claim N N F borel)
  · exact (AnalyticMeasurable.measurable.1 X μ fin (proj B) (analytic hB)).2

end Arche.Lessons.Games.FalseProjection
