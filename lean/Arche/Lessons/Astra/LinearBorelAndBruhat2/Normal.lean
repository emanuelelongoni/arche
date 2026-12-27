import Arche.Lessons.Astra.LinearBorelAndBruhat1.Cells
namespace Arche.Lessons.Astra.LinearBorelAndBruhat2.Normal
open Arche.Lessons.Catalogue.Sylow.SharedS08Flags
open Arche.Lessons.Cosets.DoubleCosetFibres
open Arche.Lessons.CertFour.PermSign.Shared
open Arche.Lessons.Astra.LinearBorelAndBruhat1
open Matrix Equiv Bruhat
noncomputable section
variable {F : Type*} [Field F] {n : ℕ}

def lower (F : Type*) [Field F] (n : ℕ) :=
  (U F n).comap ((MulAut.conj (P F (Fin.revPerm (n := n)))).symm.toMonoidHom)

def allowed (F : Type*) [Field F] (w : Perm (Fin n)) :=
  overlap (U F n) (lower F n) (P F w)

lemma entry (w : Perm (Fin n)) (g : GL (Fin n) F) (i j : Fin n) :
    ((P F w)⁻¹ * g * P F w).val (w⁻¹ i) (w⁻¹ j) = g.val i j := by
  have h := Shared.entry w⁻¹ g.val i j
  rw [inv_inv] at h
  exact h

lemma low (g : GL (Fin n) F) : g ∈ lower F n ↔
    (∀ i j, i < j → g.val i j = 0) ∧ ∀ i, g.val i i = 1 := by
  let r : Perm (Fin n) := Fin.revPerm
  change (P F r)⁻¹ * g * P F r ∈ U F n ↔ _
  have rev (i j : Fin n) : r⁻¹ j < r⁻¹ i ↔ i < j := Fin.rev_lt_rev
  constructor
  · intro h
    exact ⟨fun i j e => (entry r g i j).symm.trans (h.1 _ _ ((rev i j).mpr e)),
      fun i => (entry r g i i).symm.trans (h.2 _)⟩
  · rintro ⟨h,d⟩
    constructor
    · intro i j
      obtain ⟨i,rfl⟩ := (r⁻¹).surjective i
      obtain ⟨j,rfl⟩ := (r⁻¹).surjective j
      rw [entry, rev]
      exact h i j
    · intro i
      obtain ⟨i,rfl⟩ := (r⁻¹).surjective i
      rw [entry, d]

lemma criterion (w : Perm (Fin n)) (g : GL (Fin n) F) :
    g ∈ allowed F w ↔ g ∈ U F n ∧ ∀ i j, w⁻¹ i < w⁻¹ j → g.val i j = 0 := by
  change g ∈ U F n ∧ (P F w)⁻¹ * g * P F w ∈ lower F n ↔ _
  rw [low]
  constructor
  · exact fun h => ⟨h.1,fun i j e => (entry w g i j).symm.trans (h.2.1 _ _ e)⟩
  · rintro ⟨hu,h⟩
    refine ⟨hu, ?_, ?_⟩
    · intro i j
      obtain ⟨i,rfl⟩ := (w⁻¹).surjective i
      obtain ⟨j,rfl⟩ := (w⁻¹).surjective j
      rw [entry]
      exact h i j
    · intro i
      obtain ⟨i,rfl⟩ := (w⁻¹).surjective i
      rw [entry, hu.2]
end Arche.Lessons.Astra.LinearBorelAndBruhat2.Normal
