import Mathlib.SetTheory.Cardinal.Finite
import Arche.Lessons.GroupProofs.FreePresentations1.Shared

namespace Arche.Lessons.Astra.FreeWordsAndRelations1.Words

open GroupProofs.FreePresentations1.Shared GroupProofs.FreePresentations2.Shared
open Subgroup

universe u v w

variable {X : Type u} {E : Set (Word X × Word X)} {W : Set (Word X)}
  {G : Type v} [Group G] {φ : X → G}

/-- A replacement in either direction preserves the value, hence so does any chain. -/
theorem invariant (holds : ∀ e ∈ E, val φ e.1 = val φ e.2)
    {a b : Word X} (steps : Derived E a b) : val φ a = val φ b := by
  have move {s t : Word X} (m : Repl E s t) : val φ s = val φ t := by
    cases m with
    | pair p q y =>
      have h : val φ [y, (y.1, !y.2)] = 1 := by
        rcases y with ⟨x, b⟩
        cases b <;> simp [val]
      rw [val_append, val_append, val_append, h, mul_one]
    | rel p q a b h =>
      have eq : val φ a = val φ b := holds _ h
      simp only [val_append, eq]
  induction steps with
  | refl => rfl
  | tail _ step ih => exact ih.trans (step.elim move fun m => (move m).symm)

/-- Rewrite each word representing a group element to one of the proposed forms. -/
theorem upper (nf : NormalForms E W) (gen : closure (Set.range φ) = ⊤)
    (holds : ∀ e ∈ E, val φ e.1 = val φ e.2) :
    (∀ g : G, ∃ a ∈ W, val φ a = g) ∧
    (W.Finite → Finite G ∧ Nat.card G ≤ Nat.card W) := by
  have onto : Function.Surjective (fun a : W => val φ a.val) := by
    intro g
    obtain ⟨a, rfl⟩ := surjective_val gen g
    obtain ⟨b, hb, steps⟩ := nf a
    exact ⟨⟨b, hb⟩, (invariant holds steps).symm⟩
  refine ⟨fun g => ?_, fun hW => ?_⟩
  · obtain ⟨a, ha⟩ := onto g
    exact ⟨a.val, a.property, ha⟩
  · have := hW.to_subtype
    exact ⟨Finite.of_surjective _ onto, Nat.card_le_card_of_surjective _ onto⟩

/-- A group fitting the relations and the prescribed order, with these generators. -/
def Fits (E : Set (Word X × Word X)) (N : ℕ) {H : Type*} [Group H] (ψ : X → H) : Prop :=
  closure (Set.range ψ) = ⊤ ∧ (∀ e ∈ E, val ψ e.1 = val ψ e.2) ∧ Nat.card H = N

/-- Distinct values identify the model with the forms. Evaluating its unique form in
another group defines the unique homomorphism, and the size condition makes it an isomorphism. -/
theorem lower (nf : NormalForms E W) (gen : closure (Set.range φ) = ⊤)
    (holds : ∀ e ∈ E, val φ e.1 = val φ e.2) (dist : Set.InjOn (val φ) W) :
    ((∀ g : G, ∃! a, a ∈ W ∧ val φ a = g) ∧ Nonempty (W ≃ G) ∧ Nat.card G = Nat.card W) ∧
    (∀ (H : Type w) [Group H] (ψ : X → H), (∀ e ∈ E, val ψ e.1 = val ψ e.2) →
      ∃ f : G →* H, (∀ x, f (φ x) = ψ x) ∧ f.range = closure (Set.range ψ) ∧
        ∀ f' : G →* H, (∀ x, f' (φ x) = ψ x) → f' = f) ∧
    (Finite X → E.Finite → W.Finite →
      1 ≤ Nat.card W ∧ Fits E (Nat.card W) φ ∧
      ∀ (H : Type w) [Group H] (ψ : X → H), Fits E (Nat.card W) ψ →
        ∃ e : G ≃* H, ∀ x, e (φ x) = ψ x) := by
  have onto := (upper nf gen holds).1
  let e : W ≃ G := Equiv.ofBijective (fun a : W => val φ a.val)
    ⟨fun a b h => Subtype.ext (dist a.property b.property h), fun g => by
      obtain ⟨a, ha, he⟩ := onto g
      exact ⟨⟨a, ha⟩, he⟩⟩
  have card := Nat.card_congr e.symm
  have morph (H : Type w) [Group H] (ψ : X → H) (hψ : ∀ r ∈ E, val ψ r.1 = val ψ r.2) :
      ∃ f : G →* H, (∀ x, f (φ x) = ψ x) ∧ f.range = closure (Set.range ψ) ∧
        ∀ f' : G →* H, (∀ x, f' (φ x) = ψ x) → f' = f := by
    let F (g : G) := val ψ (e.symm g).val
    have eval (a : Word X) : F (val φ a) = val ψ a := by
      obtain ⟨b, hb, steps⟩ := nf a
      have eq : val φ a = e ⟨b, hb⟩ := invariant holds steps
      unfold F
      rw [eq, e.symm_apply_apply]
      exact (invariant hψ steps).symm
    let f : G →* H :=
      { toFun := F
        map_one' := eval []
        map_mul' := by
          intro g h
          obtain ⟨a, rfl⟩ := surjective_val gen g
          obtain ⟨b, rfl⟩ := surjective_val gen h
          rw [← val_append, eval, val_append, eval, eval] }
    have hf (x : X) : f (φ x) = ψ x := by
      change F (φ x) = ψ x
      simpa [val] using eval [(x, true)]
    refine ⟨f, hf, ?_, ?_⟩
    · have eq : ψ = f ∘ φ := funext fun x => (hf x).symm
      rw [eq, Set.range_comp, ← MonoidHom.map_closure, gen, MonoidHom.range_eq_map]
    · intro f' hf'
      apply MonoidHom.ext
      intro g
      obtain ⟨a, rfl⟩ := surjective_val gen g
      simp only [map_val, hf', hf]
  refine ⟨⟨fun g => ?_, ⟨e⟩, card⟩, morph, ?_⟩
  · obtain ⟨a, ha, rfl⟩ := onto g
    exact ⟨a, ⟨ha, rfl⟩, fun b hb => dist hb.1 ha hb.2⟩
  intro _ _ fin
  have : Finite G := (upper nf gen holds).2 fin |>.1
  refine ⟨by rw [← card]; exact Nat.card_pos, ⟨gen, holds, card⟩, ?_⟩
  rintro H _ ψ ⟨hgen, hψ, hcard⟩
  obtain ⟨f, hf, hr, _⟩ := morph H ψ hψ
  have surj := MonoidHom.range_eq_top.mp (hr.trans hgen)
  exact ⟨MulEquiv.ofBijective f ((Nat.bijective_iff_surjective_and_card f).mpr
    ⟨surj, card.trans hcard.symm⟩), hf⟩

end Arche.Lessons.Astra.FreeWordsAndRelations1.Words
