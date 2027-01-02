import Arche.Lessons.Astra.FreeVonDyck1.Shared
namespace Arche.Lessons.Astra.FreeVonDyck1.Recognition
open Arche.Lessons.GroupProofs FreePresentations2.Shared FreePresentations1.Shared
variable {X H : Type*} [Group H]

/-- Every word can be changed to one of the proposed representatives. -/
def Forms (R W : Set (Word X)) := ∀ w, ∃ v ∈ W, Moves R w v

theorem certificate (R : Set (Word X)) (φ : X → H) (h : ∀ r ∈ R, val φ r = 1)
    (generate : Subgroup.closure (Set.range φ) = ⊤) :
    let f := dyck φ h
    (∀ x, f (gen R x) = φ x) ∧ Function.Surjective f ∧
    (Finite H → Finite (Pres R) → Nat.card (Pres R) ≤ Nat.card H → Function.Bijective f) ∧
    (∀ W : Set (Word X), Forms R W → Finite H → W.Finite →
      Nat.card W ≤ Nat.card H → Function.Bijective f) ∧
    (∀ W : Set (Word X), Forms R W → Set.InjOn (val φ) W →
      Function.Bijective f ∧ ∀ g, ∃! w, w ∈ W ∧ bar R w = g) := by
  let f := dyck φ h
  have onto : Function.Surjective f := by
    intro x
    obtain ⟨w,rfl⟩ := surjective_val generate x
    exact ⟨bar R w,dyck_bar φ h w⟩
  have reps (W : Set (Word X)) (hw : Forms R W) (g : Pres R) : ∃ w ∈ W, bar R w = g := by
    obtain ⟨w,rfl⟩ := bar_surjective R g
    obtain ⟨v,hv,m⟩ := hw w
    exact ⟨v,hv,m.bar_eq.symm⟩
  refine ⟨dyck_gen φ h, onto, fun _ _ le => onto.bijective_of_nat_card_le le,?_,?_⟩
  · intro W hw _ fin le
    let _ : Finite W := fin
    let name (w : W) := bar R w.val
    have sur : Function.Surjective name := by
      intro g
      obtain ⟨w,mem,e⟩ := reps W hw g
      exact ⟨⟨w,mem⟩,e⟩
    let _ := Finite.of_surjective name sur
    exact onto.bijective_of_nat_card_le ((Nat.card_le_card_of_surjective name sur).trans le)
  · intro W hw diff
    have same {u v : Word X} (hu : u ∈ W) (hv : v ∈ W)
        (eq : f (bar R u) = f (bar R v)) : u = v :=
      diff hu hv (by simpa only [f,dyck_bar] using eq)
    refine ⟨⟨?_,onto⟩,?_⟩
    · intro g k eq
      obtain ⟨u,hu,rfl⟩ := reps W hw g
      obtain ⟨v,hv,rfl⟩ := reps W hw k
      exact congrArg (bar R) (same hu hv eq)
    · intro g
      obtain ⟨u,hu,rfl⟩ := reps W hw g
      exact ⟨u,⟨hu,rfl⟩,fun v hv => same hv.1 hu (congrArg f hv.2)⟩

end Arche.Lessons.Astra.FreeVonDyck1.Recognition
