import Mathlib

open MeasureTheory Filter Set Topology
open scoped ENNReal Pointwise

namespace Arche.Lessons.MeasureTheory.Generator

variable {X : Type*} {E : Set (Set X)}

structure Good (E D : Set (Set X)) : Prop where
  base : E ⊆ D
  diff : ∀ {A B}, A ∈ D → B ∈ D → A ⊆ B → B \ A ∈ D
  inc : ∀ s : ℕ → Set X, Monotone s → (∀ n, s n ∈ D) → (⋃ n, s n) ∈ D

def least (E : Set (Set X)) := {A | ∀ D, Good E D → A ∈ D}

lemma minimal : Good E (least E) where
  base := fun _ h _D g => g.base h
  diff := fun h k sub D g => g.diff (h D g) (k D g) sub
  inc := fun s m h D g => g.inc s m fun n => h n D g

lemma slice {B : Set X} (base : ∀ A ∈ E, A ∩ B ∈ least E)
    {A} (h : A ∈ least E) : A ∩ B ∈ least E := by
  let D := {S | S ∈ least E ∧ S ∩ B ∈ least E}
  have good : Good E D := by
    constructor
    · exact fun S hs => ⟨minimal.base hs, base S hs⟩
    · intro S T hs ht sub
      refine ⟨minimal.diff hs.1 ht.1 sub, ?_⟩
      rw [show (T \ S) ∩ B = (T ∩ B) \ (S ∩ B) by grind]
      exact minimal.diff hs.2 ht.2 (inter_subset_inter sub Subset.rfl)
    · intro s m hs
      refine ⟨minimal.inc s m (fun n => (hs n).1), ?_⟩
      rw [iUnion_inter]
      exact minimal.inc _ (fun _ _ hij => inter_subset_inter (m hij) Subset.rfl)
        fun n => (hs n).2
  exact (h D good).2

/-- ana.measure.generator.proof (a). Slice twice, then take increasing finite unions. -/
theorem generator (u : univ ∈ E) (i : ∀ A ∈ E, ∀ B ∈ E, A ∩ B ∈ E)
    {D} (g : Good E D) {A} (h : MeasurableSet[MeasurableSpace.generateFrom E] A) : A ∈ D := by
  have inter {S T} (s : S ∈ least E) (t : T ∈ least E) : S ∩ T ∈ least E := by
    apply slice _ s
    intro B hb
    rw [inter_comm]
    exact slice (fun C hc => minimal.base (i C hc B hb)) t
  have comp {S} (s : S ∈ least E) : Sᶜ ∈ least E := by
    simpa [Set.sdiff_eq] using minimal.diff s (minimal.base u) (subset_univ S)
  have union {S T} (s : S ∈ least E) (t : T ∈ least E) : S ∪ T ∈ least E := by
    simpa using comp (inter (comp s) (comp t))
  suffices A ∈ least E from this D g
  refine MeasurableSpace.generateFrom_induction E (fun S _ => S ∈ least E)
    (fun _ hs _ => minimal.base hs) (by simpa using comp (minimal.base u))
    (fun _ _ => comp) ?_ A h
  intro s _ hs
  rw [← iUnion_accumulate]
  apply minimal.inc _ monotone_accumulate
  intro n
  induction n with
  | zero => simpa [accumulate] using hs 0
  | succ n ih => rw [accumulate_succ]; exact union ih (hs _)

/-- ana.measure.generator.proof (b). The measurable agreement class is good. -/
theorem uniqueness [m : MeasurableSpace X] (gen : m = MeasurableSpace.generateFrom E)
    (u : univ ∈ E) (i : ∀ A ∈ E, ∀ B ∈ E, A ∩ B ∈ E)
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (agree : ∀ A ∈ E, μ A = ν A) : μ = ν := by
  let D := {A | MeasurableSet A ∧ μ A = ν A}
  have g : Good E D := by
    constructor
    · intro A h
      exact ⟨by rw [gen]; exact MeasurableSpace.measurableSet_generateFrom h, agree A h⟩
    · intro A B a b sub
      refine ⟨b.1.diff a.1, ?_⟩
      rw [measure_sdiff sub a.1.nullMeasurableSet (measure_ne_top μ _),
        measure_sdiff sub a.1.nullMeasurableSet (measure_ne_top ν _), a.2, b.2]
    · intro s mono hs
      refine ⟨.iUnion fun n => (hs n).1, ?_⟩
      rw [mono.measure_iUnion, mono.measure_iUnion]
      exact iSup_congr fun n => (hs n).2
  ext A h
  exact (generator u i g (gen ▸ h : MeasurableSet[MeasurableSpace.generateFrom E] A)).2


/-- ana.measure.generator.proof. Closure and uniqueness on the generated sigma algebra. -/
theorem both (u : univ ∈ E) (i : ∀ A ∈ E, ∀ B ∈ E, A ∩ B ∈ E) :
    (∀ D, Good E D → ∀ A, MeasurableSet[MeasurableSpace.generateFrom E] A → A ∈ D) ∧
    (∀ [m : MeasurableSpace X], m = MeasurableSpace.generateFrom E →
      ∀ μ ν : Measure X, IsFiniteMeasure μ → IsFiniteMeasure ν →
        (∀ A ∈ E, μ A = ν A) → μ = ν) :=
  ⟨fun _ g _ => generator u i g, fun gen μ ν _ _ => uniqueness gen u i μ ν⟩

end Arche.Lessons.MeasureTheory.Generator
