import Arche.Lessons.Astra.LinearBorelAndBruhat1.Flags

namespace Arche.Lessons.Astra.SeriesCompositionFactorsInPractice1.Flags

open Arche.Lessons.Catalogue.Sylow.SharedS08Flags
open Matrix MulAction

/-- The ascending complete flags form one orbit. The adapted columns are
chosen successively by 'exists_smul_std' in each space outside its predecessor.
Testing the images of the coordinate vectors in 'smul_std_iff' gives precisely
the upper triangular stabilizer. -/
lemma orbit_index (F : Type*) [Field F] (n : ℕ) :
    Nat.card (CompleteFlag F (Fin n → F) n) = (B F n).index := by
  have full : orbit (GL (Fin n) F) (std F n) = Set.univ :=
    Set.eq_univ_of_forall fun W => exists_smul_std W
  have upper : stabilizer (GL (Fin n) F) (std F n) = B F n :=
    Subgroup.ext fun _ => smul_std_iff
  have h := Nat.card_congr (orbitEquivQuotientStabilizer (GL (Fin n) F) (std F n))
  rw [full,upper, Nat.card_univ] at h
  exact h.trans (B F n).index_eq_card.symm

/-- The index calculation uses the order of GL by ordered bases and the
triangular order (p-1)^n p^(n(n-1)/2), then cancels the common factors.
The empty flag is included. -/
theorem count (p n : ℕ) [Fact p.Prime] :
    Nat.card (CompleteFlag (ZMod p) (Fin n → ZMod p) n) =
      ∏ i ∈ Finset.range n, (p^(i+1)-1)/(p-1) := by
  rw [orbit_index, Arche.Lessons.Astra.LinearBorelAndBruhat1.Flags.index_quot, Nat.card_zmod]

end Arche.Lessons.Astra.SeriesCompositionFactorsInPractice1.Flags
