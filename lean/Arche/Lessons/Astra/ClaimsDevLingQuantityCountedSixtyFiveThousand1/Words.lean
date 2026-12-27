import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLingQuantityCountedSixtyFiveThousand1.Words

universe u

def Conservative {E : Type u} (Q : Set E → Set E → Prop) : Prop :=
  ∀ A B, Q A B ↔ Q A (A ∩ B)

/-- For the second example, use disjoint singletons even when the world is infinite. -/
theorem m4 (E : Type u) :
    (Nonempty E → ¬ Conservative (fun A B : Set E => Aᶜ ⊆ B)) ∧
    (Nontrivial E → ¬ Conservative (fun A B : Set E => Nonempty (A ≃ B))) := by
  constructor
  · rintro ⟨x⟩ h
    have hh := (h ∅ Set.univ).mp (Set.subset_univ _)
    exact (hh (show x ∈ (∅ : Set E)ᶜ by simp)).1
  · intro ht h
    obtain ⟨x, y, hxy⟩ := ht.exists_pair_ne
    let e : ({x} : Set E) ≃ ({y} : Set E) :=
      { toFun := fun _ => ⟨y, rfl⟩
        invFun := fun _ => ⟨x, rfl⟩
        left_inv := fun z => Subtype.ext (Set.mem_singleton_iff.mp z.property).symm
        right_inv := fun z => Subtype.ext (Set.mem_singleton_iff.mp z.property).symm }
    obtain ⟨g⟩ := (h {x} {y}).mp ⟨e⟩
    have hg := (g ⟨x, rfl⟩).property
    exact hxy ((Set.mem_singleton_iff.mp hg.1).symm.trans (Set.mem_singleton_iff.mp hg.2))

/-- Build relations by combining verdicts, allowing a separate adjective at every leaf. -/
inductive Built {E : Type u} : (Set E → Set E → Prop) → Prop
  | only (C : Set E) : Built (fun A B => B ⊆ A ∩ C)
  | some (C : Set E) : Built (fun A B => ((A ∩ C) ∩ B).Nonempty)
  | and {P Q} : Built P → Built Q → Built (fun A B => P A B ∧ Q A B)
  | or {P Q} : Built P → Built Q → Built (fun A B => P A B ∨ Q A B)
  | neg {P} : Built P → Built (fun A B => ¬ P A B)

theorem m5 {E : Type u} {Q : Set E → Set E → Prop} (h : Built Q) (A B : Set E) :
    Q A B ↔ Q (A ∩ B) B := by
  induction h with
  | only C =>
    exact ⟨fun h x hx => ⟨⟨(h hx).1, hx⟩, (h hx).2⟩,
      fun h x hx => ⟨(h hx).1.1, (h hx).2⟩⟩
  | some C =>
    exact ⟨fun ⟨x, ⟨ha, hc⟩, hb⟩ => ⟨x, ⟨⟨ha, hb⟩, hc⟩, hb⟩,
      fun ⟨x, ⟨⟨ha, _⟩, hc⟩, hb⟩ => ⟨x, ⟨ha, hc⟩, hb⟩⟩
  | and _ _ hp hq => exact and_congr hp hq
  | or _ _ hp hq => exact or_congr hp hq
  | neg _ hp => exact not_congr hp

end Arche.Lessons.Astra.ClaimsDevLingQuantityCountedSixtyFiveThousand1.Words
