import Arche.Lessons.Next.N11Rows.Coefficient
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
Complete lists of irreducible representations from matrices with entries in `ℤ[i]`: the test with the inner
product, different characters, and the sum of the squares of the degrees. All three are finite computations.
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N11Rows.Tables
open Module Representation Finset
open Arche.Lessons.GroupProofs.ExtensionsCharacters1
open Coefficient

variable {G : Type*} [Group G] [Fintype G]

/-- The complex representation given by matrices over `ℤ[i]`. -/
def lin {d : ℕ} (M : G →* Matrix (Fin d) (Fin d) GaussianInt) : Representation ℂ G (Fin d → ℂ) :=
  (Matrix.toLinAlgEquiv' : Matrix (Fin d) (Fin d) ℂ ≃ₐ[ℂ] _).toMonoidHom.comp
    ((GaussianInt.toComplex.mapMatrix : _ →+* Matrix (Fin d) (Fin d) ℂ).toMonoidHom.comp M)

omit [Fintype G] in
lemma character_lin {d : ℕ} (M : G →* Matrix (Fin d) (Fin d) GaussianInt) (g : G) :
    (lin M).character g = GaussianInt.toComplex (M g).trace := by
  change LinearMap.trace ℂ _ (Matrix.toLin' ((M g).map GaussianInt.toComplex)) = _
  exact (Matrix.trace_mulVecLin_eq _).trans (map_sum GaussianInt.toComplex _ _).symm

/-- The test for irreducibility. -/
lemma irreducible {d : ℕ} (M : G →* Matrix (Fin d) (Fin d) GaussianInt)
    (h : ∑ g, (M g).trace * star (M g).trace = (Fintype.card G : GaussianInt)) :
    IsIrreducible (lin M) := by
  rw [CharacterDetermines.test, Shared.ip, inv_mul_eq_one₀ (Shared.card_ne G)]
  have := congrArg GaussianInt.toComplex h
  rw [map_natCast, map_sum] at this
  rw [← this]
  refine sum_congr rfl fun g _ => ?_
  rw [character_lin, map_mul, GaussianInt.toComplex_star]

/-- Irreducible representations with different characters are all, if the squares of the degrees have the
sum `|G|`. -/
theorem complete {r : ℕ} {d : Fin r → ℕ} (M : ∀ j, G →* Matrix (Fin (d j)) (Fin (d j)) GaussianInt)
    (irr : ∀ j, ∑ g, (M j g).trace * star (M j g).trace = (Fintype.card G : GaussianInt))
    (sep : ∀ i j, (∀ g, (M i g).trace = (M j g).trace) → i = j)
    (size : ∑ j, d j ^ 2 = Fintype.card G) : Complete fun j => lin (M j) := by
  have sep' (i j) (h : Nonempty ((lin (M i)).Equiv (lin (M j)))) : i = j := by
    refine sep i j fun g => GaussianInt.toComplex_injective ?_
    rw [← character_lin, ← character_lin, char_iso h.some]
  refine ⟨fun j => irreducible _ (irr j), sep', fun n σ hσ => ?_⟩
  obtain ⟨k, e, ρ, H⟩ := exists_complete (G := G)
  choose f hf using fun j => H.all _ (lin (M j)) (irreducible _ (irr j))
  have inj : Function.Injective f := fun i j h => sep' i j ⟨(hf i).some.trans (h ▸ (hf j).some.symm)⟩
  have dim (j) : e (f j) = d j := by
    simpa using (hf j).some.toLinearEquiv.finrank_eq.symm
  have total : ∑ j, e j ^ 2 = Fintype.card G := by
    simpa [Nat.card_eq_fintype_card] using squares H
  have surj (l : Fin k) : ∃ j, f j = l := by
    by_contra! no
    have le : ∑ j, e (f j) ^ 2 + e l ^ 2 ≤ ∑ j, e j ^ 2 := by
      rw [← sum_image (f := fun j => e j ^ 2) (fun i _ j _ h => inj h), add_comm,
        ← sum_insert (f := fun j => e j ^ 2) (by simpa using no)]
      exact sum_le_sum_of_subset (subset_univ _)
    simp_rw [dim, size, total] at le
    have := degree_ne H l
    rw [char_one, finrank_fin_fun] at this
    have : e l ≠ 0 := by exact_mod_cast this
    have := Nat.pos_of_ne_zero (pow_ne_zero 2 this)
    omega
  obtain ⟨l, ⟨φ⟩⟩ := H.all n σ hσ
  obtain ⟨j, rfl⟩ := surj l
  exact ⟨j, ⟨φ.trans (hf j).some.symm⟩⟩

end Arche.Lessons.Next.N11Rows.Tables
