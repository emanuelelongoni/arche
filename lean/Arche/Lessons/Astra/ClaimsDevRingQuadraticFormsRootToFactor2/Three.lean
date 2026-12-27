import Arche.Lessons.Next.N1Gaussian.FiveForms

namespace Arche.Lessons.Astra.ClaimsDevRingQuadraticFormsRootToFactor2.Three
open Arche.Lessons.Next.N1Gaussian.FiveForms

def form (x y : ℤ) := x^2 + x*y + y^2
def represented (p : ℕ) : Prop := ∃ x y : ℤ, form x y = p

private lemma criterion (p : ℕ) (hp : p.Prime) (h : p ≠ 2) :
    represented p ↔ IsSquare (-3 : ZMod p) := by
  simpa [represented, form] using (five_forms.1 p hp).2.2.1.2 h

private lemma parity (x y : ℤ) :
    Odd (form x y) ∨ (Even x ∧ Even y ∧ 4 ∣ form x y) := by
  rcases Int.even_or_odd x with ⟨a,rfl⟩|⟨a,rfl⟩ <;>
    rcases Int.even_or_odd y with ⟨b,rfl⟩|⟨b,rfl⟩
  · right
    exact ⟨⟨a,rfl⟩,⟨b,rfl⟩,⟨form a b,by unfold form; ring⟩⟩
  · left
    exact ⟨2*form a b+a+2*b,by unfold form; ring⟩
  · left
    exact ⟨2*form a b+2*a+b,by unfold form; ring⟩
  · left
    exact ⟨2*form a b+3*a+3*b+1,by unfold form; ring⟩

theorem three_squares_form :
    ¬ represented 2 ∧ represented 3 ∧ represented 7 ∧ ¬ represented 11 ∧
    represented 13 ∧ represented 19 ∧
    form 1 1 = 3 ∧ form 1 2 = 7 ∧ form 1 3 = 13 ∧ form 2 3 = 19 ∧
    (∀ p : ℕ, p.Prime → p ≠ 2 → (represented p ↔ IsSquare (-3 : ZMod p))) ∧
    (Finset.univ.image (fun a : ZMod 11 => a^2) = {0,1,3,4,5,9}) ∧
    (-3 : ZMod 11) = 8 ∧ ¬ IsSquare (-3 : ZMod 11) ∧
    (∀ x y : ℤ, Odd (form x y) ∨ (Even x ∧ Even y ∧ 4 ∣ form x y)) := by
  have squares : Finset.univ.image (fun a : ZMod 11 => a^2) = {0,1,3,4,5,9} := by decide
  have no : ¬ IsSquare (-3 : ZMod 11) := by
    rintro ⟨a,ha⟩
    have h : (-3 : ZMod 11) ∈ Finset.univ.image (fun a : ZMod 11 => a^2) :=
      Finset.mem_image.mpr ⟨a,Finset.mem_univ _,by rw [sq]; exact ha.symm⟩
    rw [squares] at h
    exact (by decide : (-3 : ZMod 11) ∉ ({0,1,3,4,5,9} : Finset _)) h
  refine ⟨?_,⟨1,1,by decide⟩,⟨1,2,by decide⟩,
    mt (criterion 11 (by decide) (by decide)).mp no,
    ⟨1,3,by decide⟩,⟨2,3,by decide⟩,by decide,by decide,by decide,by decide,
    criterion,squares,by decide,no,parity⟩
  rintro ⟨x,y,e⟩
  have h := parity x y
  rw [e] at h
  rcases h with ⟨k,h⟩|⟨_,_,h⟩ <;> omega

end Arche.Lessons.Astra.ClaimsDevRingQuadraticFormsRootToFactor2.Three
