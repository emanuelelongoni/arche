import Mathlib.ModelTheory.Satisfiability
import Mathlib.Tactic

namespace Arche.Lessons.Next.N8Compact.OneSentence

open FirstOrder FirstOrder.Language FirstOrder.Language.Theory
universe u v w

/-- The compactness theorem for a theory and a sequence of further sentences: it is enough that
`T` and the first `n` sentences have a model for each `n`. -/
theorem satisfiable_of_initial {L : FirstOrder.Language.{u, v}} (T : L.Theory) (p : ℕ → L.Sentence)
    (h : ∀ n, IsSatisfiable (T ∪ {φ | ∃ i ≤ n, p i = φ} : L.Theory)) :
    IsSatisfiable (T ∪ Set.range p : L.Theory) := by
  have e : (T ∪ Set.range p : L.Theory) = ⋃ n, (T ∪ {φ | ∃ i ≤ n, p i = φ} : L.Theory) := by
    ext φ
    simp only [Set.mem_union, Set.mem_range, Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro (h | ⟨i, rfl⟩)
      · exact ⟨0, .inl h⟩
      · exact ⟨i, .inr ⟨i, le_rfl, rfl⟩⟩
    · rintro ⟨n, h | ⟨i, _, rfl⟩⟩
      · exact .inl h
      · exact .inr ⟨i, rfl⟩
  rw [e, isSatisfiable_directed_union_iff]
  · exact h
  · refine Monotone.directed_le fun m n hmn => Set.union_subset_union_right _ ?_
    rintro φ ⟨i, hi, rfl⟩
    exact ⟨i, hi.trans hmn, rfl⟩

variable {L : FirstOrder.Language.{u, v}}

/-- Step 2: two theories without a common model have finite parts without a common model. -/
theorem finite_parts (T T' : L.Theory)
    (h : ∀ (M : Type (max u v w)) [L.Structure M] [Nonempty M], ¬ (M ⊨ T ∧ M ⊨ T')) :
    ∃ T₀ T₀' : Finset L.Sentence, (T₀ : L.Theory) ⊆ T ∧ (T₀' : L.Theory) ⊆ T' ∧
      ∀ (M : Type (max u v w)) [L.Structure M] [Nonempty M],
        ¬ (M ⊨ (T₀ : L.Theory) ∧ M ⊨ (T₀' : L.Theory)) := by
  classical
  -- no structure is a model of the union
  have bad : ¬ IsSatisfiable (T ∪ T') := by
    rintro ⟨M⟩
    let M' := ModelType.ulift.{u, v, max u v, w} M
    exact h M' (model_union_iff.mp M'.is_model)
  rw [isSatisfiable_iff_isFinitelySatisfiable, IsFinitelySatisfiable] at bad
  push Not at bad
  obtain ⟨s, hs, hn⟩ := bad
  refine ⟨s.filter (· ∈ T), s.filter (· ∈ T'), fun φ hφ => (Finset.mem_filter.mp hφ).2,
    fun φ hφ => (Finset.mem_filter.mp hφ).2, fun M _ _ ⟨h1, h2⟩ => hn ?_⟩
  have : M ⊨ (s : L.Theory) := by
    refine ⟨fun φ hφ => ?_⟩
    rcases hs hφ with h | h
    · exact h1.realize_of_mem φ (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hφ, h⟩))
    · exact h2.realize_of_mem φ (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hφ, h⟩))
  exact Model.isSatisfiable M

/-- The conjunction of finitely many sentences; for the empty set it is `⊤`, that is `¬⊥`. -/
noncomputable def conj (s : Finset L.Sentence) : L.Sentence :=
  Formula.iInf fun φ : s => φ.1

theorem conj_iff (s : Finset L.Sentence) (M : Type*) [L.Structure M] :
    M ⊨ conj s ↔ M ⊨ (s : L.Theory) := by
  rw [model_iff]
  unfold Sentence.Realize conj
  rw [Formula.realize_iInf]
  exact ⟨fun h φ hφ => h ⟨φ, hφ⟩, fun h φ => h φ.1 φ.2⟩

/-- The equivalence of (a) and (b) for a class `K` of structures. -/
theorem equivalence (K : ∀ (M : Type (max u v w)) [L.Structure M], Prop) :
    (∃ φ : L.Sentence, ∀ (M : Type (max u v w)) [L.Structure M] [Nonempty M], M ⊨ φ ↔ K M) ↔
    ∃ T T' : L.Theory, ∀ (M : Type (max u v w)) [L.Structure M] [Nonempty M],
      (M ⊨ T ↔ K M) ∧ (M ⊨ T' ↔ ¬ K M) := by
  constructor
  · -- Step 1
    rintro ⟨φ, h⟩
    refine ⟨{φ}, {φ.not}, fun M _ _ => ?_⟩
    rw [model_singleton_iff, model_singleton_iff, Sentence.realize_not, h M]
    exact ⟨Iff.rfl, Iff.rfl⟩
  · -- Step 2
    rintro ⟨T, T', h⟩
    obtain ⟨T₀, T₀', h0, h0', no⟩ := finite_parts.{u, v, w} T T'
      fun M _ _ hM => (h M).2.mp hM.2 ((h M).1.mp hM.1)
    refine ⟨conj T₀, fun M _ _ => ?_⟩
    rw [conj_iff]
    constructor
    · intro hM
      by_contra hK
      exact no M ⟨hM, ((h M).2.mpr hK).mono h0'⟩
    · exact fun hK => ((h M).1.mpr hK).mono h0

/-- The example: the sentences "there are at least `n` elements" have the infinite sets as
models. -/
theorem infinite_sets (M : Type w) [Language.empty.Structure M] :
    M ⊨ (Set.range (Sentence.cardGe Language.empty) : Language.empty.Theory) ↔ Infinite M :=
  model_infiniteTheory_iff Language.empty

/-- The example: no set of sentences has the finite sets as models. -/
theorem finite_sets : ¬ ∃ T : Language.empty.Theory,
    ∀ (M : Type) [Language.empty.Structure M] [Nonempty M], M ⊨ T ↔ Finite M := by
  rintro ⟨T, h⟩
  obtain ⟨M⟩ := satisfiable_of_initial T (Sentence.cardGe Language.empty) fun n => by
    let : Language.empty.Structure (Fin (n + 1)) := Language.emptyStructure
    have hT : Fin (n + 1) ⊨ T := (h _).mpr inferInstance
    have : Fin (n + 1) ⊨ (T ∪ {φ | ∃ i ≤ n, Sentence.cardGe Language.empty i = φ} :
        Language.empty.Theory) := by
      refine model_union_iff.mpr ⟨hT, ⟨?_⟩⟩
      rintro _ ⟨i, hi, rfl⟩
      rw [Sentence.realize_cardGe, Cardinal.mk_fin]
      exact_mod_cast (by omega : i ≤ n + 1)
    exact Model.isSatisfiable (Fin (n + 1))
  obtain ⟨h1, h2⟩ := model_union_iff.mp M.is_model
  exact not_finite_iff_infinite.mpr ((infinite_sets M).mp h2) ((h M).mp h1)

/-- logic.compact.one-sentence.proof. The equivalence for each class `K`, and the example: the
infinite sets are the models of the sentences "at least `n` elements", the finite sets are not the
models of any set of sentences, and no single sentence says "infinite". -/
theorem one_sentence :
    (∀ (L : FirstOrder.Language.{u, v}) (K : ∀ (M : Type (max u v w)) [L.Structure M], Prop),
      (∃ φ : L.Sentence, ∀ (M : Type (max u v w)) [L.Structure M] [Nonempty M], M ⊨ φ ↔ K M) ↔
      ∃ T T' : L.Theory, ∀ (M : Type (max u v w)) [L.Structure M] [Nonempty M],
        (M ⊨ T ↔ K M) ∧ (M ⊨ T' ↔ ¬ K M)) ∧
    (∀ (M : Type w) [Language.empty.Structure M],
      M ⊨ (Set.range (Sentence.cardGe Language.empty) : Language.empty.Theory) ↔ Infinite M) ∧
    (¬ ∃ T : Language.empty.Theory,
      ∀ (M : Type) [Language.empty.Structure M] [Nonempty M], M ⊨ T ↔ Finite M) ∧
    ¬ ∃ φ : Language.empty.Sentence,
      ∀ (M : Type) [Language.empty.Structure M] [Nonempty M], M ⊨ φ ↔ Infinite M := by
  refine ⟨fun L K => equivalence.{u, v, w} K, fun M _ => infinite_sets M, finite_sets, fun h => ?_⟩
  obtain ⟨_, T', hT⟩ := (equivalence.{0, 0, 0} (L := Language.empty) fun M _ => Infinite M).mp h
  exact finite_sets ⟨T', fun M _ _ => (hT M).2.trans not_infinite_iff_finite⟩

end Arche.Lessons.Next.N8Compact.OneSentence
