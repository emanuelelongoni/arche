import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! The definition `ana.recurrence.times` and the cycle that avoids a set of times. -/

open MeasureTheory Set
open scoped ENNReal
namespace Arche.Lessons.Next.N14Return.Times

/-- `ana.recurrence.times`. The set `R` is unavoidable. The spaces are types in the lowest universe;
`Unavoidable.everywhere` shows that the same then holds in every universe. -/
def Unavoidable (R : Set ℕ) : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (T : X → X),
    MeasurePreserving T μ μ → ∀ A : Set X, MeasurableSet A → 0 < μ A →
      ∃ n ∈ R, 0 < μ (A ∩ T^[n] ⁻¹' A)

/-! ### Passing from a space in any universe to sequences of zeros and ones -/

/-- The shift on sequences. -/
def shift (x : ℕ → Bool) : ℕ → Bool := fun i => x (i+1)

/-- The sequences that begin with `1`. -/
def one : Set (ℕ → Bool) := {x | x 0 = true}

lemma measurable_shift : Measurable shift := Measurable.of_eval fun i => measurable_pi_apply (i+1)

lemma measurableSet_one : MeasurableSet one :=
  measurable_pi_apply (X := fun _ : ℕ => Bool) 0 (measurableSet_singleton true)

open Classical in
/-- The times at which the orbit of `x` is in `A`, as a sequence. -/
noncomputable def code {X : Type*} (T : X → X) (A : Set X) (x : X) : ℕ → Bool :=
  fun i => decide (T^[i] x ∈ A)

/-- Every system with a set `A` is carried to the shift with the set `one`, and `T^{-n}(A)` is the
preimage of `shift^{-n}(one)`. -/
lemma coded {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X}
    (hT : MeasurePreserving T μ μ) {A : Set X} (hA : MeasurableSet A) :
    ∃ ν : Measure (ℕ → Bool), IsProbabilityMeasure ν ∧ MeasurePreserving shift ν ν ∧
      MeasurePreserving (code T A) μ ν ∧ ∀ n, code T A ⁻¹' (shift^[n] ⁻¹' one) = T^[n] ⁻¹' A := by
  classical
  have mc : Measurable (code T A) := by
    refine Measurable.of_eval fun i => ?_
    refine measurable_to_bool ?_
    convert (hT.measurable.iterate i) hA
    ext x
    simp [code]
  have semi : shift ∘ code T A = code T A ∘ T := by
    funext x i
    rfl
  refine ⟨μ.map (code T A), (Measure.isProbabilityMeasure_map_iff mc.aemeasurable).mpr ‹_›,
    ⟨measurable_shift, ?_⟩, ⟨mc, rfl⟩, fun n => ?_⟩
  · rw [Measure.map_map measurable_shift mc, semi, ← Measure.map_map mc hT.measurable, hT.map_eq]
  · have it (n : ℕ) (y : ℕ → Bool) : shift^[n] y = fun i => y (i+n) := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply', ih]
        funext i
        exact congrArg y (by omega)
    ext x
    simp [it, one, code]

/-- An unavoidable set is unavoidable for spaces in every universe. -/
theorem Unavoidable.everywhere {R : Set ℕ} (h : Unavoidable R) {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X} (hT : MeasurePreserving T μ μ) {A : Set X}
    (hA : MeasurableSet A) (pos : 0 < μ A) : ∃ n ∈ R, 0 < μ (A ∩ T^[n] ⁻¹' A) := by
  obtain ⟨ν, _, inv, pc, pre⟩ := coded hT hA
  have e0 : code T A ⁻¹' one = A := pre 0
  have p : 0 < ν one := by
    rwa [← pc.measure_preimage measurableSet_one.nullMeasurableSet, e0]
  obtain ⟨n, hn, hp⟩ := h _ ν shift inv one measurableSet_one p
  refine ⟨n, hn, ?_⟩
  rwa [← pc.measure_preimage (measurableSet_one.inter
    ((measurable_shift.iterate n) measurableSet_one)).nullMeasurableSet, preimage_inter, e0,
    pre n] at hp

/-! ### How a set is avoided -/

/-- The measure on a finite set that gives each of the `q` points the weight `1/q`. -/
noncomputable def uniform (X : Type*) [Fintype X] [MeasurableSpace X] : Measure X :=
  (Fintype.card X : ℝ≥0∞)⁻¹ • Measure.count

lemma uniform_singleton {X : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (x : X) : uniform X {x} = (Fintype.card X : ℝ≥0∞)⁻¹ := by
  simp [uniform]

lemma uniform_prob {X : Type*} [Fintype X] [Nonempty X] [MeasurableSpace X]
    [MeasurableSingletonClass X] : IsProbabilityMeasure (uniform X) := by
  refine ⟨?_⟩
  simp only [uniform, smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card]
  exact ENNReal.inv_mul_cancel (by simp) (by simp)

/-- A permutation preserves this measure. -/
lemma uniform_preserved {X : Type*} [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    (e : X ≃ X) : MeasurePreserving e (uniform X) (uniform X) := by
  refine ⟨Measurable.of_discrete, ?_⟩
  refine Measure.ext_of_singleton fun x => ?_
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton x),
    show e ⁻¹' {x} = {e.symm x} by ext y; simp [Equiv.eq_symm_apply], uniform_singleton,
    uniform_singleton]

/-- `ana.recurrence.times`, how a set is avoided. Let `q` points be moved round in one cycle. A single
point meets itself only after multiples of `q` steps, so a set without a multiple of `q` is avoided. -/
theorem avoided_by_cycle {q : ℕ} (hq : 2 ≤ q) {R : Set ℕ} (h : ∀ n ∈ R, ¬ q ∣ n) :
    ¬ Unavoidable R := by
  intro un
  have : NeZero q := ⟨by omega⟩
  let _ : MeasurableSpace (ZMod q) := ⊤
  have : DiscreteMeasurableSpace (ZMod q) := ⟨fun _ => trivial⟩
  have := uniform_prob (X := ZMod q)
  obtain ⟨n, hn, pos⟩ := un (ZMod q) (uniform (ZMod q)) (Equiv.addRight (1 : ZMod q))
    (uniform_preserved _) {0} (measurableSet_singleton _)
    (by rw [uniform_singleton]; simp)
  have it (n : ℕ) (x : ZMod q) : (Equiv.addRight (1 : ZMod q))^[n] x = x + n := by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', ih]; simp [add_assoc]
  refine pos.ne' ?_
  convert measure_empty (μ := uniform (ZMod q))
  rw [eq_empty_iff_forall_notMem]
  rintro x ⟨rfl, hx⟩
  rw [mem_preimage, it, mem_singleton_iff, zero_add, ZMod.natCast_eq_zero_iff] at hx
  exact h n hn hx

end Arche.Lessons.Next.N14Return.Times
