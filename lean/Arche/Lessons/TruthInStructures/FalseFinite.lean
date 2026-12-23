import Mathlib

namespace Arche.Lessons.TruthInStructures.FalseFinite

open FirstOrder FirstOrder.Language FirstOrder.Language.Theory

private theorem extendTheory {L : FirstOrder.Language.{0,0}} (T : L.Theory)
    (p : ℕ → L.Sentence)
    (h : ∀ n : ℕ, ∃ M : ModelType.{0,0,0} T, ∀ i ≤ n, M ⊨ p i) :
    (T ∪ Set.range p : L.Theory).IsSatisfiable := by
  apply isSatisfiable_iff_isFinitelySatisfiable.mpr
  intro s hs
  have bound : ∃ n : ℕ, ∀ φ ∈ s, φ ∈ T ∨ ∃ i ≤ n, p i = φ := by
    classical
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert a s _ ih =>
      obtain ⟨n, hn⟩ := ih (fun _ hx => hs (Finset.mem_insert_of_mem hx))
      have ha : a ∈ T ∨ ∃ i, p i = a := hs (Finset.mem_insert_self _ _)
      obtain ⟨m, hm⟩ : ∃ m : ℕ, a ∈ T ∨ ∃ i ≤ m, p i = a := by
        rcases ha with ha | ⟨i,rfl⟩
        · exact ⟨0,.inl ha⟩
        · exact ⟨i,.inr ⟨i,le_rfl,rfl⟩⟩
      refine ⟨max m n, fun φ hφ => ?_⟩
      rcases Finset.mem_insert.mp hφ with rfl | hx
      · exact hm.imp_right fun ⟨i,hi,e⟩ => ⟨i,le_max_of_le_left hi,e⟩
      · exact (hn φ hx).imp_right fun ⟨i,hi,e⟩ => ⟨i,le_max_of_le_right hi,e⟩
  obtain ⟨n, hn⟩ := bound
  obtain ⟨M, hM⟩ := h n
  have inst : M ⊨ (s : L.Theory) := by
    constructor
    intro φ hφ
    rcases hn φ hφ with ht | ⟨i,hi,rfl⟩
    · exact realize_sentence_of_mem T ht
    · exact hM i hi
  exact ⟨ModelType.of _ M⟩

open Cardinal

inductive Op : ℕ → Type
  | one : Op 0
  | inv : Op 1
  | mul : Op 2

def groups : FirstOrder.Language := ⟨Op, fun _ => Empty⟩

instance groupModel (G : Type) [Group G] : groups.Structure G where
  funMap f x := match f with
    | Op.one => 1
    | Op.inv => (x 0)⁻¹
    | Op.mul => x 0 * x 1
  RelMap r _ := nomatch r

/-- logic.models.false-finite.witness. Even containing all finite groups forces
an infinite model in the language of groups. -/
theorem obstruction (T : groups.Theory)
    (h : ∀ G : Type, [Group G] → [Finite G] → G ⊨ T) :
    ∃ M : ModelType.{0,0,0} T, Infinite M := by
  have sat := extendTheory T (Sentence.cardGe groups) (by
    intro n
    let G := Multiplicative (ZMod (n+1))
    have inst : G ⊨ T := h G
    refine ⟨ModelType.of T G, fun i hi => ?_⟩
    change G ⊨ Sentence.cardGe groups i
    rw [Sentence.realize_cardGe, mk_fintype]
    rw [Fintype.card_congr (Multiplicative.toAdd : G ≃ ZMod (n+1)), ZMod.card]
    exact Nat.cast_le.mpr (by omega))
  let M := sat.some
  have ht : M ⊨ T := Model.mono M.is_model Set.subset_union_left
  have hi : M ⊨ groups.infiniteTheory := Model.mono M.is_model Set.subset_union_right
  exact ⟨ModelType.of T M, (model_infiniteTheory_iff groups).mp hi⟩

/-- logic.models.false-finite.witness, the exact finite cardinalities. -/
theorem exactSize (L : FirstOrder.Language.{0,0}) (n : ℕ) :
    ∃ φ : L.Sentence, ∀ (M : Type) [L.Structure M], M ⊨ φ ↔ #M = n := by
  refine ⟨Sentence.cardGe L n ⊓ (Sentence.cardGe L (n+1)).not, ?_⟩
  intro M _
  rw [Sentence.realize_inf,Sentence.realize_not,Sentence.realize_cardGe,
    Sentence.realize_cardGe,Nat.cast_succ,not_le,Cardinal.lt_natCast_add_one_iff]
  exact ⟨fun h => le_antisymm h.2 h.1,fun e => ⟨e.ge,e.le⟩⟩

/-- logic.models.false-finite.witness, adjoining the size sentences to any
group axioms selects their infinite models. -/
theorem infiniteModels (T : groups.Theory) (M : Type) [groups.Structure M] :
    M ⊨ (T ∪ groups.infiniteTheory) ↔ M ⊨ T ∧ Infinite M := by
  rw [model_union_iff,model_infiniteTheory_iff]

end Arche.Lessons.TruthInStructures.FalseFinite
