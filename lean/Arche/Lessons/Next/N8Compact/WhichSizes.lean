import Arche.Lessons.Next.N8Compact.Sizes

/-!
# Which sets of sizes can be described?

Certificate for `x.logic.compact.which-sizes.solution`.
-/

namespace Arche.Lessons.Next.N8Compact.WhichSizes

open FirstOrder FirstOrder.Language Set
open SpaceOfTheories Sizes

universe w

/-- `M` is a set with `n ∈ A` elements. -/
def SizeIn (A : Set ℕ+) (M : Type w) : Prop := ∃ n ∈ A, Nat.card M = n

/-- The models of `T` among the sets, in terms of points. -/
theorem models_iff (T : E.Theory) (M : Type w) [Nonempty M] : M ⊨ T ↔ pointOf E M ∈ models T :=
  (Theory.model_iff T).trans (forall₂_congr fun φ _ => (mem_pointOf M φ).symm)

/-- There is a set with `n` elements in each universe. -/
theorem exists_size (n : ℕ+) : ∃ (M : Type w) (_ : Nonempty M) (_ : Finite M), Nat.card M = n :=
  ⟨ULift (Fin n), inferInstance, inferInstance, by simp⟩

theorem sizeIn_iff {A : Set ℕ+} {M : Type w} {n : ℕ+} (h : Nat.card M = n) :
    SizeIn A M ↔ n ∈ A :=
  ⟨fun ⟨_, hm, e⟩ => PNat.coe_injective (h.symm.trans e) ▸ hm, fun hn => ⟨n, hn, h⟩⟩

/-- The finite models of `T` are the sets with `n ∈ A` elements exactly if `A` is the set of the `n`
with `t_n ∈ {t : T ⊆ t}`. -/
theorem finite_models_iff (A : Set ℕ+) (T : E.Theory) :
    (∀ (M : Type w) [Nonempty M] [Finite M], M ⊨ T ↔ SizeIn A M) ↔
      ∀ n, fin n ∈ models T ↔ n ∈ A := by
  constructor
  · intro h n
    obtain ⟨M, _, _, hM⟩ := exists_size.{w} n
    rw [← point_finite hM, ← models_iff, h M, sizeIn_iff hM]
  · intro h M _ _
    obtain ⟨n, hM⟩ : ∃ n : ℕ+, Nat.card M = n := ⟨⟨Nat.card M, Nat.card_pos⟩, rfl⟩
    rw [models_iff, point_finite hM, h, sizeIn_iff hM]

theorem models_singleton (φ : E.Sentence) : models {φ} = basic φ := by
  rw [models_eq, biInter_singleton]

/-! ### Step 1: part (a) -/

/-- A sentence is true in almost all `t_n` or false in almost all. -/
theorem finite_or_cofinite (φ : E.Sentence) :
    {n | fin n ∈ basic φ}.Finite ∨ {n | fin n ∈ basic φ}ᶜ.Finite := by
  by_cases h : inf ∈ basic φ
  · exact Or.inr (almost_all h)
  · have h1 : inf ∈ basic (∼φ) := by rw [basic_not]; exact h
    have h2 := almost_all h1
    simp only [basic_not, mem_compl_iff, not_not] at h2
    exact Or.inl h2

/-- For a finite set `A` the disjunction of the `ε_n`, `n ∈ A`. -/
theorem describe_finite {A : Set ℕ+} (hA : A.Finite) :
    ∃ φ : E.Sentence, ∀ n, fin n ∈ basic φ ↔ n ∈ A := by
  classical
  obtain ⟨χ, hχ⟩ := exists_or (hA.toFinset.image fun n => exactly (n : ℕ+))
  refine ⟨χ, fun n => ?_⟩
  rw [hχ, Finset.coe_image, biUnion_image, Finite.coe_toFinset]
  simp [fin_mem_exactly]

theorem part_a (A : Set ℕ+) :
    (∃ φ : E.Sentence, ∀ (M : Type w) [Nonempty M] [Finite M], M ⊨ φ ↔ SizeIn A M) ↔
      A.Finite ∨ Aᶜ.Finite := by
  have key : ∀ φ : E.Sentence, (∀ (M : Type w) [Nonempty M] [Finite M], M ⊨ φ ↔ SizeIn A M) ↔
      ∀ n, fin n ∈ basic φ ↔ n ∈ A := fun φ => by
    rw [← models_singleton, ← finite_models_iff.{w}]
    simp only [Theory.model_singleton_iff]
  simp only [key]
  constructor
  · rintro ⟨φ, h⟩
    have : {n | fin n ∈ basic φ} = A := Set.ext h
    exact this ▸ finite_or_cofinite φ
  · rintro (h | h)
    · exact describe_finite h
    · -- the negation of the sentence for the complement
      obtain ⟨φ, hφ⟩ := describe_finite h
      refine ⟨∼φ, fun n => ?_⟩
      rw [basic_not, mem_compl_iff, hφ, mem_compl_iff, not_not]

/-! ### Step 2: part (b) -/

theorem all_models_iff (A : Set ℕ+) (T : E.Theory) :
    (∀ (M : Type w) [Nonempty M], M ⊨ T ↔ SizeIn A M) ↔ models T = fin '' A := by
  constructor
  · intro h
    have h1 := (finite_models_iff.{w} A T).1 fun M _ _ => h M
    ext t
    rcases point_cases t with ⟨n, rfl⟩ | rfl
    · rw [h1, Sizes.fin_injective.mem_set_image]
    · refine iff_of_false (fun h2 => ?_) fun ⟨n, _, e⟩ => fin_ne_inf n e
      rw [← point_infinite (ULift.{w} ℕ), ← models_iff, h] at h2
      obtain ⟨n, -, e⟩ := h2
      rw [Nat.card_eq_zero_of_infinite] at e
      exact n.ne_zero e.symm
  · intro h M _
    rw [models_iff, h]
    rcases finite_or_infinite M with hf | hf
    · obtain ⟨n, hM⟩ : ∃ n : ℕ+, Nat.card M = n := ⟨⟨Nat.card M, Nat.card_pos⟩, rfl⟩
      rw [point_finite hM, Sizes.fin_injective.mem_set_image, sizeIn_iff hM]
    · rw [point_infinite]
      refine iff_of_false (fun ⟨n, _, e⟩ => fin_ne_inf n e) ?_
      rintro ⟨n, -, e⟩
      rw [Nat.card_eq_zero_of_infinite] at e
      exact n.ne_zero e.symm

theorem part_b (A : Set ℕ+) :
    (∃ T : E.Theory, ∀ (M : Type w) [Nonempty M], M ⊨ T ↔ SizeIn A M) ↔ A.Finite := by
  simp only [all_models_iff]
  -- the sets of models are the closed sets
  have h1 : (∃ T : E.Theory, models T = fin '' A) ↔ IsClosed (fin '' A) :=
    (exists_congr fun _ => eq_comm).trans (closed_iff _).symm
  -- the complement contains `t_∞`
  have h2 : inf ∈ (fin '' A)ᶜ := fun ⟨n, _, e⟩ => fin_ne_inf n e
  have h3 : {n | fin n ∉ (fin '' A)ᶜ} = A := by
    ext n
    simp only [mem_ofPred_eq, mem_compl_iff, not_not, Sizes.fin_injective.mem_set_image]
  rw [h1, ← isOpen_compl_iff, open_iff, h3]
  exact ⟨fun h => h h2, fun h _ => h⟩

/-! ### Step 3: part (c) -/

/-- The list of all `¬ε_n` with `n ∉ A`. -/
def excluded (A : Set ℕ+) : E.Theory := {ψ | ∃ n ∉ A, ψ = ∼(exactly (n : ℕ+))}

theorem mem_excluded (A : Set ℕ+) (t : Space E) :
    t ∈ models (excluded A) ↔ ∀ n ∉ A, t ≠ fin n := by
  have h : ∀ n, t ∈ basic (∼(exactly (n : ℕ+))) ↔ t ≠ fin n := fun n => by
    rw [basic_not, basic_exactly]
    rfl
  constructor
  · exact fun h1 n hn => (h n).1 (h1 ⟨n, hn, rfl⟩)
  · rintro h1 _ ⟨n, hn, rfl⟩
    exact (h n).2 (h1 n hn)

theorem part_c (A : Set ℕ+) :
    (∀ (M : Type w) [Nonempty M] [Finite M], M ⊨ excluded A ↔ SizeIn A M) ∧
      ∀ (M : Type w) [Infinite M], M ⊨ excluded A := by
  constructor
  · refine (finite_models_iff A _).2 fun n => ?_
    rw [mem_excluded]
    exact ⟨fun h => by_contra fun hn => h n hn rfl, fun h m hm e => hm (Sizes.fin_injective e ▸ h)⟩
  · intro M _
    rw [models_iff, point_infinite, mem_excluded]
    exact fun n _ => (fin_ne_inf n).symm

/-- If `A` is infinite, then the infinite sets are models of every list whose finite models are the sets
with `n ∈ A` elements, by (b). -/
theorem unavoidable {A : Set ℕ+} (hA : A.Infinite) {T : E.Theory}
    (hT : ∀ (M : Type w) [Nonempty M] [Finite M], M ⊨ T ↔ SizeIn A M) (M : Type w) [Infinite M] :
    M ⊨ T := by
  by_contra hM
  rw [models_iff, point_infinite] at hM
  refine hA ((part_b.{w} A).1 ⟨T, (all_models_iff A T).2 ?_⟩)
  have h1 := (finite_models_iff A T).1 hT
  ext t
  rcases point_cases t with ⟨n, rfl⟩ | rfl
  · rw [h1, Sizes.fin_injective.mem_set_image]
  · exact iff_of_false hM fun ⟨n, _, e⟩ => fin_ne_inf n e

/-- Certifies `x.logic.compact.which-sizes.solution`. For a set `A` of numbers `n ≥ 1`, and nonempty
sets of any universe:
* (a) there is a sentence whose finite models are exactly the sets with `n ∈ A` elements, exactly if `A`
  or its complement is finite;
* (b) there is a list of sentences whose models are exactly the sets with `n ∈ A` elements, exactly if
  `A` is finite;
* (c) there is always a list whose finite models are exactly these sets, namely the list of all `¬ε_n`
  with `n ∉ A`; the infinite sets are models of it too, and if `A` is infinite, then they are models of
  every such list. -/
theorem which_sizes (A : Set ℕ+) :
    ((∃ φ : E.Sentence, ∀ (M : Type w) [Nonempty M] [Finite M], M ⊨ φ ↔ ∃ n ∈ A, Nat.card M = n) ↔
      A.Finite ∨ Aᶜ.Finite) ∧
    ((∃ T : E.Theory, ∀ (M : Type w) [Nonempty M], M ⊨ T ↔ ∃ n ∈ A, Nat.card M = n) ↔ A.Finite) ∧
    ((∀ (M : Type w) [Nonempty M] [Finite M],
        M ⊨ {ψ | ∃ n ∉ A, ψ = ∼(exactly (n : ℕ+))} ↔ ∃ n ∈ A, Nat.card M = n) ∧
      (∀ (M : Type w) [Infinite M], M ⊨ {ψ | ∃ n ∉ A, ψ = ∼(exactly (n : ℕ+))}) ∧
      (A.Infinite → ∀ T : E.Theory,
        (∀ (M : Type w) [Nonempty M] [Finite M], M ⊨ T ↔ ∃ n ∈ A, Nat.card M = n) →
          ∀ (M : Type w) [Infinite M], M ⊨ T)) :=
  ⟨part_a A, part_b A, (part_c A).1, (part_c A).2, fun hA _ hT M _ => unavoidable hA hT M⟩

end Arche.Lessons.Next.N8Compact.WhichSizes
