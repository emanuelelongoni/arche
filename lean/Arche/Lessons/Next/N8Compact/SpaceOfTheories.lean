import Arche.Lessons.TruthInStructures.Compactness

/-!
# The space of all theories

Certificate for `logic.compact.space-of-theories.proof`. The other files of this folder that speak about
the space of theories import the definitions from here.
-/

namespace Arche.Lessons.Next.N8Compact.SpaceOfTheories

open FirstOrder FirstOrder.Language Set
open Arche.Lessons.TruthInStructures

universe u v w

variable (L : FirstOrder.Language.{u, v})

/-- `S`: the set of all `Th(M)`, for nonempty structures `M` in the universe of the language. By
`exists_point` larger or smaller universes give no further points. -/
def Space : Type max u v :=
  {t : L.Theory // ∃ (M : Type max u v) (_ : L.Structure M), Nonempty M ∧ L.completeTheory M = t}

variable {L}

/-- `[φ]`, the set of the points that contain `φ`. -/
def basic (φ : L.Sentence) : Set (Space L) := {t | φ ∈ t.1}

/-- The points `t` with `T ⊆ t`. -/
def models (T : L.Theory) : Set (Space L) := {t | T ⊆ t.1}

/-- The theory of a nonempty structure in any universe is a point: it has a model in the universe of the
language, and this model has the same true sentences. -/
theorem exists_point (M : Type w) [L.Structure M] [Nonempty M] :
    ∃ t : Space L, t.1 = L.completeTheory M := by
  obtain ⟨N⟩ := Theory.Model.isSatisfiable (T := L.completeTheory M) M
  refine ⟨⟨L.completeTheory N, N, inferInstance, inferInstance, rfl⟩, ?_⟩
  ext φ
  exact realize_iff_of_model_completeTheory M N φ

/-- The point of a structure. -/
noncomputable def pointOf (L : FirstOrder.Language.{u, v}) (M : Type w) [L.Structure M]
    [Nonempty M] : Space L := (exists_point (L := L) M).choose

theorem mem_pointOf (M : Type w) [L.Structure M] [Nonempty M] (φ : L.Sentence) :
    pointOf L M ∈ basic φ ↔ M ⊨ φ := by
  rw [basic, mem_ofPred_eq, pointOf, (exists_point (L := L) M).choose_spec, mem_completeTheory]

theorem exists_model (t : Space L) :
    ∃ (M : Type max u v) (_ : L.Structure M) (_ : Nonempty M), t = pointOf L M := by
  obtain ⟨_, M, i, hM, rfl⟩ := t
  exact ⟨M, i, hM, Subtype.ext (exists_point (L := L) M).choose_spec.symm⟩

/-! ### Step 1 -/

theorem basic_and (φ ψ : L.Sentence) : basic (φ ⊓ ψ) = basic φ ∩ basic ψ := by
  ext t
  obtain ⟨M, _, _, rfl⟩ := exists_model t
  simp only [mem_inter_iff, mem_pointOf]
  exact Formula.realize_inf

theorem basic_or (φ ψ : L.Sentence) : basic (φ ⊔ ψ) = basic φ ∪ basic ψ := by
  ext t
  obtain ⟨M, _, _, rfl⟩ := exists_model t
  simp only [mem_union, mem_pointOf]
  exact Formula.realize_sup

theorem basic_not (φ : L.Sentence) : basic (∼φ) = (basic φ)ᶜ := by
  ext t
  obtain ⟨M, _, _, rfl⟩ := exists_model t
  simp only [mem_compl_iff, mem_pointOf]
  exact Formula.realize_not

theorem basic_bot : basic (⊥ : L.Sentence) = ∅ := by
  ext t
  obtain ⟨M, _, _, rfl⟩ := exists_model t
  simp only [mem_pointOf, mem_empty_iff_false, iff_false]
  exact id

theorem basic_not_bot : basic (∼(⊥ : L.Sentence)) = univ := by rw [basic_not, basic_bot, compl_empty]

/-- The unions of sets `[φ]` are the open sets of a topology. -/
instance topology : TopologicalSpace (Space L) where
  IsOpen U := ∃ A : Set L.Sentence, U = ⋃ φ ∈ A, basic φ
  isOpen_univ := ⟨{∼⊥}, by rw [biUnion_singleton, basic_not_bot]⟩
  isOpen_inter := by
    rintro _ _ ⟨A, rfl⟩ ⟨B, rfl⟩
    refine ⟨{χ | ∃ φ ∈ A, ∃ ψ ∈ B, χ = φ ⊓ ψ}, ?_⟩
    ext t
    simp only [mem_inter_iff, mem_iUnion₂]
    constructor
    · rintro ⟨⟨φ, hφ, h1⟩, ψ, hψ, h2⟩
      exact ⟨_, ⟨φ, hφ, ψ, hψ, rfl⟩, by rw [basic_and]; exact ⟨h1, h2⟩⟩
    · rintro ⟨_, ⟨φ, hφ, ψ, hψ, rfl⟩, h⟩
      rw [basic_and] at h
      exact ⟨⟨φ, hφ, h.1⟩, ψ, hψ, h.2⟩
  isOpen_sUnion := by
    intro s hs
    choose! A hA using hs
    refine ⟨⋃ U ∈ s, A U, ?_⟩
    ext t
    simp only [mem_sUnion, mem_iUnion]
    constructor
    · rintro ⟨U, hU, h⟩
      rw [hA U hU] at h
      obtain ⟨φ, hφ, h⟩ := mem_iUnion₂.1 h
      exact ⟨φ, ⟨U, hU, hφ⟩, h⟩
    · rintro ⟨φ, ⟨U, hU, hφ⟩, h⟩
      exact ⟨U, hU, by rw [hA U hU]; exact mem_iUnion₂.2 ⟨φ, hφ, h⟩⟩

theorem isOpen_iff {U : Set (Space L)} : IsOpen U ↔ ∃ A : Set L.Sentence, U = ⋃ φ ∈ A, basic φ :=
  Iff.rfl

theorem isOpen_basic (φ : L.Sentence) : IsOpen (basic φ) := ⟨{φ}, by rw [biUnion_singleton]⟩

theorem isClosed_basic (φ : L.Sentence) : IsClosed (basic φ) :=
  ⟨by rw [← basic_not]; exact isOpen_basic _⟩

/-- A point of an open set lies in some `[φ]` inside the set. -/
theorem exists_basic {U : Set (Space L)} (hU : IsOpen U) {t : Space L} (ht : t ∈ U) :
    ∃ φ, t ∈ basic φ ∧ basic φ ⊆ U := by
  obtain ⟨A, rfl⟩ := hU
  obtain ⟨φ, hφ, h⟩ := mem_iUnion₂.1 ht
  exact ⟨φ, h, subset_biUnion_of_mem (u := basic) hφ⟩

/-! ### Step 2: part (a) -/

theorem hausdorff : T2Space (Space L) := by
  refine ⟨fun t t' ne => ?_⟩
  -- some sentence is in one of them and not in the other
  have h : ∃ φ, ¬ (φ ∈ t.1 ↔ φ ∈ t'.1) := by
    by_contra! h
    exact ne (Subtype.ext (Set.ext h))
  obtain ⟨φ, h⟩ := h
  have hd : Disjoint (basic φ) (basic (∼φ)) := by rw [basic_not]; exact disjoint_compl_right
  by_cases h1 : t ∈ basic φ
  · have h2 : t' ∈ basic (∼φ) := by rw [basic_not]; exact fun h2 => h (iff_of_true h1 h2)
    exact ⟨_, _, isOpen_basic _, isOpen_basic _, h1, h2, hd⟩
  · have h2 : t' ∈ basic φ := by_contra fun h2 => h (iff_of_false h1 h2)
    exact ⟨_, _, isOpen_basic _, isOpen_basic _, by rw [basic_not]; exact h1, h2, hd.symm⟩

/-- `T` has a model exactly if some point contains `T`. -/
theorem isSatisfiable_iff (T : L.Theory) : T.IsSatisfiable ↔ (models T).Nonempty := by
  constructor
  · rintro ⟨M⟩
    refine ⟨pointOf L M, fun φ hφ => ?_⟩
    exact (mem_pointOf M φ).2 (Theory.realize_sentence_of_mem T hφ)
  · rintro ⟨t, ht⟩
    obtain ⟨M, _, _, rfl⟩ := exists_model t
    have : M ⊨ T := (Theory.model_iff T).2 fun φ hφ => (mem_pointOf M φ).1 (ht hφ)
    exact Theory.Model.isSatisfiable M

/-- `S` is the union of the `[φ]`, `φ ∈ A`, exactly if the negations have no model. -/
theorem covers_iff (A : Set L.Sentence) :
    ⋃ φ ∈ A, basic φ = univ ↔ ¬ Theory.IsSatisfiable ((fun φ => ∼φ) '' A) := by
  rw [isSatisfiable_iff, not_nonempty_iff_eq_empty, ← compl_inj_iff, compl_univ]
  refine Eq.congr (ext fun t => ?_) rfl
  simp only [mem_compl_iff, mem_iUnion₂, not_exists]
  constructor
  · rintro h
    rintro _ ⟨φ, hφ, rfl⟩
    have : t ∈ basic (∼φ) := by rw [basic_not]; exact h φ hφ
    exact this
  · intro h φ hφ h1
    have h2 : t ∈ basic (∼φ) := h ⟨φ, hφ, rfl⟩
    rw [basic_not] at h2
    exact h2 h1

/-- It is enough to look at coverings by sets `[φ]`. -/
theorem compact_of_basic (h : ∀ A : Set L.Sentence, ⋃ φ ∈ A, basic φ = univ →
    ∃ A₀ : Finset L.Sentence, (A₀ : Set L.Sentence) ⊆ A ∧ ⋃ φ ∈ (A₀ : Set L.Sentence), basic φ = univ) :
    CompactSpace (Space L) := by
  classical
  refine ⟨isCompact_of_finite_subcover fun {ι} U hU hc => ?_⟩
  obtain ⟨A₀, h1, h2⟩ := h {φ | ∃ i, basic φ ⊆ U i} (eq_univ_of_forall fun t => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hc (mem_univ t))
    obtain ⟨φ, h1, h2⟩ := exists_basic (hU i) hi
    exact mem_iUnion₂.2 ⟨φ, ⟨i, h2⟩, h1⟩)
  choose i hi using h1
  refine ⟨A₀.attach.image fun φ => i φ.2, fun t _ => ?_⟩
  obtain ⟨φ, hφ, ht⟩ := mem_iUnion₂.1 (h2 ▸ mem_univ t)
  exact mem_iUnion₂.2 ⟨i hφ, Finset.mem_image.2 ⟨⟨φ, hφ⟩, Finset.mem_attach _ _, rfl⟩, hi hφ ht⟩

/-- `S` is compact, by the compactness theorem. -/
theorem compact : CompactSpace (Space L) := by
  classical
  refine compact_of_basic fun A hA => ?_
  have h1 := mt Compactness.compact ((covers_iff A).1 hA)
  unfold Theory.IsFinitelySatisfiable at h1
  push Not at h1
  obtain ⟨B, hB, hn⟩ := h1
  -- the finite part `B` of the negations comes from a finite part of `A`
  obtain ⟨A₀, h2, rfl⟩ := Finset.subset_set_image_iff.1 hB
  exact ⟨A₀, h2, (covers_iff _).2 (by rwa [Finset.coe_image] at hn)⟩

/-! ### Step 3: part (b) -/

theorem models_eq (T : L.Theory) : models T = ⋂ φ ∈ T, basic φ := by
  ext t
  simp only [mem_iInter₂]
  rfl

theorem closed_iff (C : Set (Space L)) : IsClosed C ↔ ∃ T : L.Theory, C = models T := by
  constructor
  · rintro ⟨A, hA⟩
    refine ⟨(fun φ => ∼φ) '' A, ?_⟩
    rw [models_eq, biInter_image, ← compl_compl C, hA, compl_iUnion₂]
    simp only [basic_not]
  · rintro ⟨T, rfl⟩
    rw [models_eq]
    exact isClosed_biInter fun φ _ => isClosed_basic φ

/-! ### Step 4: part (c) -/

/-- The disjunction of finitely many sentences; it is `⊥` if there are none. -/
theorem exists_or (A₀ : Finset L.Sentence) :
    ∃ χ : L.Sentence, basic χ = ⋃ φ ∈ (A₀ : Set L.Sentence), basic φ := by
  classical
  induction A₀ using Finset.induction_on with
  | empty => exact ⟨⊥, by simp [basic_bot]⟩
  | insert φ A₀ _ ih =>
    obtain ⟨χ, h⟩ := ih
    exact ⟨φ ⊔ χ, by rw [basic_or, h, Finset.coe_insert, biUnion_insert]⟩

theorem clopen_iff (C : Set (Space L)) : IsClopen C ↔ ∃ φ, C = basic φ := by
  constructor
  · rintro ⟨h1, A, rfl⟩
    have := compact (L := L)
    obtain ⟨A₀, h2, h3⟩ := h1.isCompact.elim_finite_subcover_image (b := A) (c := basic)
      (fun φ _ => isOpen_basic φ) subset_rfl
    obtain ⟨χ, hχ⟩ := exists_or h3.1.toFinset
    refine ⟨χ, hχ.symm ▸ ?_⟩
    rw [h3.1.coe_toFinset]
    exact h3.2.antisymm (biUnion_subset_biUnion_left h2)
  · rintro ⟨φ, rfl⟩
    exact ⟨isClosed_basic φ, isOpen_basic φ⟩

/-! ### Step 5 -/

/-- The compactness theorem follows from the compactness of `S`. The proof does not use the compactness
theorem. -/
theorem compactness_of_compact (hS : CompactSpace (Space L)) (T : L.Theory)
    (hT : ∀ T₀ : Finset L.Sentence, (T₀ : L.Theory) ⊆ T → Theory.IsSatisfiable (T₀ : L.Theory)) :
    T.IsSatisfiable := by
  classical
  by_contra hn
  -- the sets `[¬φ]`, `φ ∈ T`, cover `S`
  have cover : ∀ T' : L.Theory, ¬ T'.IsSatisfiable ↔ univ ⊆ ⋃ φ ∈ T', basic (∼φ) := by
    intro T'
    rw [isSatisfiable_iff, not_nonempty_iff_eq_empty, models_eq, univ_subset_iff, ← compl_inj_iff,
      compl_iInter₂, compl_empty]
    simp only [basic_not]
  obtain ⟨b, h1, h2, h3⟩ := isCompact_univ.elim_finite_subcover_image (b := T)
    (c := fun φ => basic (∼φ)) (fun φ _ => isOpen_basic _) ((cover T).1 hn)
  refine (cover b).2 h3 ?_
  have := hT h2.toFinset (by rwa [h2.coe_toFinset])
  rwa [h2.coe_toFinset] at this

/-- Certifies `logic.compact.space-of-theories.proof`. For every language `L`:
* the points of `Space L` are the sets `Th(M)`, for nonempty structures `M` of any universe `w`;
* the open sets are the unions of sets `[φ]`;
* (a) the space is compact and Hausdorff;
* (b) the closed sets are the sets `{t : T ⊆ t}`;
* (c) the open and closed sets are the sets `[φ]`;
* conversely, if the space is compact, then a set of sentences has a model as soon as each finite part of
  it has one. -/
theorem space_of_theories (L : FirstOrder.Language.{u, v}) :
    ((∀ t : Space L, ∃ (M : Type max u v) (_ : L.Structure M) (_ : Nonempty M),
        t.1 = L.completeTheory M) ∧
      ∀ (M : Type w) [L.Structure M] [Nonempty M], ∃ t : Space L, t.1 = L.completeTheory M) ∧
    (∀ U : Set (Space L), IsOpen U ↔ ∃ A : Set L.Sentence, U = ⋃ φ ∈ A, {t | φ ∈ t.1}) ∧
    (CompactSpace (Space L) ∧ T2Space (Space L)) ∧
    (∀ C : Set (Space L), IsClosed C ↔ ∃ T : L.Theory, C = {t | T ⊆ t.1}) ∧
    (∀ C : Set (Space L), IsClopen C ↔ ∃ φ : L.Sentence, C = {t | φ ∈ t.1}) ∧
    (CompactSpace (Space L) → ∀ T : L.Theory,
      (∀ T₀ : Finset L.Sentence, (T₀ : L.Theory) ⊆ T → Theory.IsSatisfiable (T₀ : L.Theory)) →
        T.IsSatisfiable) :=
  ⟨⟨fun ⟨_, M, i, hM, h⟩ => ⟨M, i, hM, h.symm⟩, fun M _ _ => exists_point M⟩, fun _ => Iff.rfl,
    ⟨compact, hausdorff⟩, closed_iff, clopen_iff, compactness_of_compact⟩

end Arche.Lessons.Next.N8Compact.SpaceOfTheories
