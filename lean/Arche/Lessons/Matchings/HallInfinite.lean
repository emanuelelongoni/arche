import Mathlib

namespace Arche.Lessons.Matchings.HallInfinite
open Finset
open scoped Classical

def family (i : ℕ) : Set ℕ := if i = 0 then {j | 0 < j} else {i}

/-- comb.order.false-infinite-hall.witness -/
theorem witness :
    (∀ S : Set ℕ, Nonempty (S ↪ ↥(⋃ i ∈ S, family i))) ∧
    ¬ ∃ f : ℕ → ℕ, Function.Injective f ∧ ∀ i, f i ∈ family i := by
  constructor
  · intro S
    by_cases zero : 0 ∈ S
    · have all : (⋃ i ∈ S, family i) = {j | 0 < j} := by
        ext j
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨i, _, hi⟩
          by_cases h : i = 0
          · simpa [family, h] using hi
          have : j = i := by simpa [family, h] using hi
          exact this.symm ▸ Nat.pos_of_ne_zero h
        exact fun hj => ⟨0, zero, by simpa [family] using hj⟩
      rw [all]
      exact ⟨⟨fun i => ⟨i.val + 1, Nat.succ_pos _⟩, fun _ _ e =>
        Subtype.ext (Nat.succ.inj (congrArg Subtype.val e))⟩⟩
    have same : (⋃ i ∈ S, family i) = S := by
      ext j
      simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨i, hi, ji⟩
        have ne : i ≠ 0 := fun e => zero (e ▸ hi)
        have eq : j = i := by simpa [family, ne] using ji
        exact eq.symm ▸ hi
      exact fun hj => ⟨j, hj, by simp [family, show j ≠ 0 from fun e => zero (e ▸ hj)]⟩
    rw [same]
    exact ⟨Function.Embedding.refl _⟩
  rintro ⟨f, inj, mem⟩
  have pos : 0 < f 0 := by simpa [family] using mem 0
  have fixed : f (f 0) = f 0 := by simpa [family, pos.ne'] using mem (f 0)
  exact pos.ne' (inj fixed)

variable {A B : Type*} [DecidableEq B] (N : A → Finset B)

lemma finitePart (h : ∀ s : Finset A, s.card ≤ (s.biUnion N).card) (s : Finset A) :
    ∃ f : (a : A) → ↥(N a), Set.InjOn (fun a => (f a).val) ↑s := by
  have localHall : ∀ t : Finset s, t.card ≤ (t.biUnion fun i => N i.val).card := by
    intro t
    have bound := h (t.image Subtype.val)
    rw [card_image_of_injective _ Subtype.val_injective, image_biUnion] at bound
    exact bound
  obtain ⟨g, gi, gm⟩ :=
    (all_card_le_biUnion_card_iff_existsInjective' _).mp localHall
  have ne (a : A) : (N a).Nonempty := by
    simpa [card_pos, Nat.succ_le_iff] using h {a}
  choose d hd using ne
  refine ⟨fun a => if ha : a ∈ s then ⟨g ⟨a, ha⟩, gm _⟩ else ⟨d a, hd a⟩, ?_⟩
  intro i hi j hj e
  simp only [mem_coe] at hi hj
  simp only [dite_eq_left hi, dite_eq_left hj] at e
  exact congrArg Subtype.val (gi e)

/-- comb.order.hall-infinite.proof -/
theorem compactMatching (h : ∀ s : Finset A, s.card ≤ (s.biUnion N).card) :
    ∃ f : A → B, Function.Injective f ∧ ∀ a, f a ∈ N a := by
  let _ : TopologicalSpace B := ⊥
  have : DiscreteTopology B := ⟨rfl⟩
  let X := (a : A) → ↥(N a)
  have : CompactSpace X := by unfold X; infer_instance
  let I := {p : A × A // p.1 ≠ p.2}
  let D := fun p : I => {f : X | (f p.val.1).val ≠ (f p.val.2).val}
  have closed (p : I) : IsClosed (D p) := by
    have eq : (D p)ᶜ = ⋃ b : B, {f : X | (f p.val.1).val = b} ∩
        {f : X | (f p.val.2).val = b} := by
      ext f
      simp [D, eq_comm]
    rw [← isOpen_compl_iff, eq]
    have cylinder (i : A) (b : B) : IsOpen {f : X | (f i).val = b} :=
      (isOpen_discrete ({b} : Set B)).preimage
        (continuous_subtypeVal.comp (continuous_apply i))
    exact isOpen_iUnion fun b => (cylinder _ b).inter (cylinder _ b)
  have finiteMeet (t : Finset I) : (⋂ p ∈ t, D p).Nonempty := by
    let s := t.image (fun p => p.val.1) ∪ t.image (fun p => p.val.2)
    obtain ⟨f, hf⟩ := finitePart N h s
    refine ⟨f, Set.mem_iInter₂.mpr fun p hp e => p.property (hf ?_ ?_ e)⟩
    · exact mem_union_left _ (mem_image_of_mem _ hp)
    · exact mem_union_right _ (mem_image_of_mem _ hp)
  obtain ⟨f, hf⟩ := CompactSpace.iInter_nonempty closed finiteMeet
  exact ⟨fun a => (f a).val, fun i j e => by
    by_contra ne
    exact Set.mem_iInter.mp hf ⟨(i,j), ne⟩ e, fun a => (f a).property⟩
end Arche.Lessons.Matchings.HallInfinite
