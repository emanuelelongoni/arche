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
    have e := congrArg HasCompl.compl (step f g).map_gfp
    simpa [step] using e.symm
  intro hf hg A e
  have back (x : X) (hx : x ∉ A) : ∃ y ∈ (f '' A)ᶜ, g y = x := by
    change x ∈ g '' (f '' A)ᶜ
    rwa [← e]
  let h (x : X) := if hx : x ∈ A then f x else (back x hx).choose
  have inside (x) (hx : x ∈ A) : h x = f x := dif_pos hx
  have outside (x) (hx : x ∉ A) : h x ∉ f '' A ∧ g (h x) = x := by
    unfold h
    rw [dif_neg hx]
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

end
end Arche.Lessons.Astra.ClaimsSetSizeSchroederBernstein2.Cuts
