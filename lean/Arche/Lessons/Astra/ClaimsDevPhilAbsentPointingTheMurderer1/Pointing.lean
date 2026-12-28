import Arche.Lessons.Descriptions

namespace Arche.Lessons.Astra.ClaimsDevPhilAbsentPointingTheMurderer1.Pointing
open Arche.Lessons.Descriptions

variable {M : Type*}

private lemma absent {F : M → Prop} (h : ¬ ExactlyOne F) (G : M → Prop) : ¬ The F G :=
  fun ⟨x,hx,u,_⟩ => h ⟨x,hx,u⟩

theorem contrasts (F : M → Prop) (a : M) :
    (∀ b, a ≠ b → F b → (∀ y, F y → y = b) → ∀ G : M → Prop,
      (G a → ¬ G b → ¬ The F G ∧ G a) ∧ (G b → ¬ G a → The F G ∧ ¬ G a)) ∧
    ((∀ x, ¬ F x) → (∀ G, ¬ The F G) ∧ ∃ G : M → Prop, ¬ The F G ∧ G a) := by
  constructor
  · intro b _ hb u G
    have e := the_iff_of_only hb u G
    exact ⟨fun ha h => ⟨mt e.mp h,ha⟩,fun h ha => ⟨e.mpr h,ha⟩⟩
  · intro none
    have no := absent (F := F) (fun ⟨x,hx,_⟩ => none x hx)
    exact ⟨no,fun x => x = a,no _,rfl⟩

theorem combinations (F : M → Prop) (a : M) :
    (((∀ x, ¬ F x) ∨ ∃ x y, F x ∧ F y ∧ x ≠ y) →
      (∀ G, ¬ The F G) ∧ (∃ G : M → Prop, ¬ The F G ∧ G a) ∧
        ∃ G : M → Prop, ¬ The F G ∧ ¬ G a) ∧
    ((F a ∧ ∀ x, F x → x = a) →
      (∀ G, The F G ↔ G a) ∧ (∃ G : M → Prop, The F G ∧ G a) ∧
        ∃ G : M → Prop, ¬ The F G ∧ ¬ G a) ∧
    ((∃ G : M → Prop, The F G ∧ ¬ G a) ↔ ExactlyOne F ∧ ¬ F a) := by
  refine ⟨?_,?_,?_⟩
  · intro h
    have no : ¬ ExactlyOne F := by
      rintro ⟨b,hb,u⟩
      rcases h with none | ⟨x,y,hx,hy,ne⟩
      · exact none b hb
      · exact ne ((u x hx).trans (u y hy).symm)
    exact ⟨absent no,⟨fun x => x = a,absent no _,rfl⟩,fun _ => False,absent no _,id⟩
  · rintro ⟨ha,u⟩
    exact ⟨the_iff_of_only ha u,⟨fun x => x = a,⟨a,ha,u,rfl⟩,rfl⟩,
      fun _ => False,fun ⟨_,_,_,hf⟩ => hf,id⟩
  · constructor
    · rintro ⟨G,⟨b,hb,u,hg⟩,ha⟩
      exact ⟨⟨b,hb,u⟩,fun fa => ha ((u a fa).symm ▸ hg)⟩
    · rintro ⟨⟨b,hb,u⟩,ha⟩
      exact ⟨F,⟨b,hb,u,hb⟩,ha⟩

end Arche.Lessons.Astra.ClaimsDevPhilAbsentPointingTheMurderer1.Pointing
