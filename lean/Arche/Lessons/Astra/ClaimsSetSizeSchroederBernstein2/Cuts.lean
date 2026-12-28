import Mathlib
namespace Arche.Lessons.Astra.ClaimsSetSizeSchroederBernstein2.Cuts
open Set
noncomputable section
variable {X Y : Type*} (f : X → Y) (g : Y → X)

def step : Set X →o Set X where
  toFun A := (g '' (f '' A)ᶜ)ᶜ
  monotone' _ _ h := compl_subset_compl.mpr
    (image_mono (compl_subset_compl.mpr (image_mono h)))

theorem fixed :
    (∃ A : Set X, Aᶜ = g '' (f '' A)ᶜ) ∧
    (Function.Injective f → Function.Injective g →
      ∀ A : Set X, Aᶜ = g '' (f '' A)ᶜ →
      ∃ h : X → Y, Function.Bijective h ∧ (∀ x ∈ A, h x = f x) ∧
        ∀ x ∉ A, g (h x) = x) := by
  classical
  constructor
  · refine ⟨(step f g).gfp, ?_⟩
    have e := congrArg (fun A : Set X => Aᶜ) (step f g).map_gfp
    change (g '' (f '' (step f g).gfp)ᶜ)ᶜᶜ = _ at e
    exact e.symm.trans (compl_compl _)
  intro hf hg A e
  have back (x : X) (hx : x ∉ A) : ∃ y ∈ (f '' A)ᶜ, g y = x := by
    change x ∈ g '' (f '' A)ᶜ
    rwa [← e]
  let h (x : X) := if hx : x ∈ A then f x else (back x hx).choose
  have inside (x) (hx : x ∈ A) : h x = f x := dite_eq_left hx
  have outside (x) (hx : x ∉ A) : h x ∉ f '' A ∧ g (h x) = x := by
    unfold h
    rw [dite_eq_right hx]
    exact (back x hx).choose_spec
  refine ⟨h, ⟨?_, ?_⟩, inside, fun x hx => (outside x hx).2⟩
  · intro x z he
    by_cases hx : x ∈ A <;> by_cases hz : z ∈ A
    · exact hf (by rwa [inside x hx, inside z hz] at he)
    · exact False.elim ((outside z hz).1 ⟨x,hx,(inside x hx).symm.trans he⟩)
    · exact False.elim ((outside x hx).1 ⟨z,hz,(inside z hz).symm.trans he.symm⟩)
    · rw [← (outside x hx).2, ← (outside z hz).2, he]
  · intro y
    by_cases hy : y ∈ f '' A
    · obtain ⟨x,hx,rfl⟩ := hy
      exact ⟨x,inside x hx⟩
    · have hx : g y ∈ Aᶜ := by rw [e]; exact ⟨y,hy,rfl⟩
      exact ⟨g y,hg (outside _ hx).2⟩

def fromX (x : X) := ∃ n : ℕ, ∃ u : X, u ∉ range g ∧ (g ∘ f)^[n] u = x
def endless (x : X) := ∀ n : ℕ, ∃ u : X, (g ∘ f)^[n] u = x

theorem largest (hf : Function.Injective f) (hg : Function.Injective g) :
    IsGreatest {A : Set X | A = (g '' (f '' A)ᶜ)ᶜ}
      {x | fromX f g x ∨ endless f g x} := by
  let A := {x | fromX f g x ∨ endless f g x}
  let d := g ∘ f
  have up (u : X) (hu : fromX f g u) : fromX f g (d u) := by
    obtain ⟨n,v,hv,rfl⟩ := hu
    exact ⟨n+1,v,hv,Function.iterate_succ_apply' _ _ _⟩
  have forward (u : X) (hu : u ∈ A) : d u ∈ A := by
    rcases hu with h|h
    · exact Or.inl (up u h)
    right
    rintro (_|n)
    · exact ⟨d u,rfl⟩
    obtain ⟨v,hv⟩ := h n
    exact ⟨v,by rw [Function.iterate_succ_apply', hv]⟩
  have back (y : Y) (hy : g y ∈ A) : y ∈ f '' A := by
    rcases hy with ⟨_|n,u,hu,e⟩|h
    · exact False.elim (hu ⟨y,e.symm⟩)
    · rw [Function.iterate_succ_apply'] at e
      exact ⟨_,Or.inl ⟨n,u,hu,rfl⟩,hg e⟩
    obtain ⟨u,eu⟩ := h 1
    refine ⟨u,Or.inr ?_,hg eu⟩
    intro n
    obtain ⟨v,ev⟩ := h (n+1)
    rw [Function.iterate_succ_apply'] at ev
    exact ⟨v,hf (hg (ev.trans eu.symm))⟩
  constructor
  · change A = (g '' (f '' A)ᶜ)ᶜ
    ext x
    constructor
    · rintro hx ⟨y,hy,rfl⟩
      exact hy (back y hx)
    · intro hx
      by_cases h : x ∈ range g
      · obtain ⟨y,rfl⟩ := h
        have hy : y ∈ f '' A := by by_contra hn; exact hx ⟨y,hn,rfl⟩
        obtain ⟨u,hu,rfl⟩ := hy
        exact forward u hu
      exact Or.inl ⟨0,x,h,rfl⟩
  · intro B hb x hx
    change B = (g '' (f '' B)ᶜ)ᶜ at hb
    by_cases h : fromX f g x
    · exact Or.inl h
    right
    intro n
    induction n generalizing x with
    | zero => exact ⟨x,rfl⟩
    | succ n ih =>
      have hr : x ∈ range g := by by_contra hn; exact h ⟨0,x,hn,rfl⟩
      obtain ⟨y,rfl⟩ := hr
      rw [hb] at hx
      have hy : y ∈ f '' B := by by_contra hn; exact hx ⟨y,hn,rfl⟩
      obtain ⟨u,hu,rfl⟩ := hy
      obtain ⟨v,hv⟩ := ih hu (fun e => h (up u e))
      exact ⟨v,by rw [Function.iterate_succ_apply', hv]; rfl⟩

theorem bench :
    (Nonempty (Fin 2 → Fin 1) ∧ (∃ g : Fin 1 → Fin 2, Function.Injective g) ∧
      IsEmpty (Fin 2 ≃ Fin 1)) ∧
    ((∃ f : Fin 1 → Fin 2, Function.Injective f) ∧
      (∃ g : Fin 2 → Fin 1, Function.Surjective g) ∧ IsEmpty (Fin 1 ≃ Fin 2)) := by
  have i := Fin.castSucc_injective 1
  exact ⟨⟨⟨fun _ => 0⟩,⟨_,i⟩,⟨fun e => by simpa using Fintype.card_congr e⟩⟩,
    ⟨_,i⟩,⟨fun _ => 0,fun y => ⟨0,Subsingleton.elim _ _⟩⟩,
    ⟨fun e => by simpa using Fintype.card_congr e⟩⟩
end
end Arche.Lessons.Astra.ClaimsSetSizeSchroederBernstein2.Cuts
