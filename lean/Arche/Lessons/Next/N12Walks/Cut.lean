import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic

/-!
# Independent steps begin afresh

`seq ν` is the law of an endless sequence of independent steps, each with the law `ν`. What happens
in the first `j` steps is independent of the later steps, and these have again the law `seq ν`.
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N12Walks.Cut
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

variable {D : Type*} [MeasurableSpace D] (ν : Measure D) [IsProbabilityMeasure ν]

/-- The law of endless independent steps with the law `ν`. -/
abbrev seq : Measure (ℕ → D) := Measure.infinitePi fun _ : ℕ => ν

/-- The steps after the first `j`. -/
def later (j : ℕ) (w : ℕ → D) : ℕ → D := fun i => w (j + i)

lemma measurable_later (j : ℕ) : Measurable (later (D := D) j) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

lemma coordinates : iIndepFun (fun (i : ℕ) (w : ℕ → D) => w i) (seq ν) :=
  iIndepFun_infinitePi (X := fun _ d => d) fun _ => measurable_id

lemma coordinate_law (i : ℕ) : (seq ν).map (fun w => w i) = ν :=
  (measurePreserving_eval_infinitePi (fun _ : ℕ => ν) i).map_eq

omit [IsProbabilityMeasure ν] in
/-- Any independent steps with the law `ν`, on any space, have the law `seq ν` together. -/
lemma law {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {s : ℕ → Ω → D} (hm : ∀ i, Measurable (s i)) (hi : iIndepFun s μ)
    (hl : ∀ i, μ.map (s i) = ν) : μ.map (fun ω i => s i ω) = seq ν := by
  rw [hi.map_fun_eq_infinitePi_map hm]
  simp_rw [hl]

/-- The later steps have the same law. -/
lemma later_law (j : ℕ) : (seq ν).map (later j) = seq ν :=
  law ν (fun _ => measurable_pi_apply _)
    ((coordinates ν).precomp (g := fun i => j + i) (add_right_injective j))
    fun i => coordinate_law ν (j + i)

/-- The event `A` is determined by the first `j` steps. -/
def Early (j : ℕ) (A : Set (ℕ → D)) : Prop :=
  MeasurableSet A ∧ ∀ w w' : ℕ → D, (∀ i < j, w i = w' i) → w ∈ A → w' ∈ A

/-- What is determined by the first `j` steps is independent of what the later steps do, and these
begin afresh. -/
theorem cut {j : ℕ} {A B : Set (ℕ → D)} (hA : Early j A)
    (hB : MeasurableSet B) : seq ν (A ∩ later j ⁻¹' B) = seq ν A * seq ν B := by
  classical
  obtain ⟨d⟩ : Nonempty D := nonempty_of_isProbabilityMeasure ν
  let first : (ℕ → D) → ℕ → D := fun w i => if i < j then w i else d
  have eA : first ⁻¹' A = A := by
    ext w
    constructor
    · exact fun h => hA.2 _ _ (fun i hi => by simp [first, hi]) h
    · exact fun h => hA.2 _ _ (fun i hi => by simp [first, hi]) h
  have ind : IndepFun first (later j) (seq ν) := by
    have k := indep_iSup_of_disjoint (fun i => (measurable_pi_apply (X := fun _ : ℕ => D) i).comap_le)
      (coordinates ν) (S := {i | i < j}) (T := {i | j ≤ i})
      (Set.disjoint_left.2 fun i (a : i < j) (b : j ≤ i) => by omega)
    refine indep_of_indep_of_le_left (indep_of_indep_of_le_right k ?_) ?_
    · rw [← measurable_iff_comap_le]
      refine @Measurable.of_eval _ _ _ (_) _ _ fun i => ?_
      refine Measurable.mono (comap_measurable fun w : ℕ → D => w (j + i)) ?_ le_rfl
      exact le_iSup₂_of_le (j + i) (show j ≤ j + i by omega) le_rfl
    · rw [← measurable_iff_comap_le]
      refine @Measurable.of_eval _ _ _ (_) _ _ fun i => ?_
      by_cases hi : i < j
      · simp only [first, hi, ite_true]
        refine Measurable.mono (comap_measurable fun w : ℕ → D => w i) ?_ le_rfl
        exact le_iSup₂_of_le i hi le_rfl
      · simp only [first, hi, ite_false]
        exact measurable_const
  have := ind.measure_inter_preimage_eq_mul A B hA.1 hB
  rwa [eA, ← Measure.map_apply (measurable_later j) hB, later_law] at this

end Arche.Lessons.Next.N12Walks.Cut
