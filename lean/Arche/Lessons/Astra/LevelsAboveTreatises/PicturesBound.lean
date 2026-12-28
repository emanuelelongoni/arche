import Arche.Lessons.Quivers.TitsForm

namespace Arche.Lessons.Astra.LevelsAboveTreatises.PicturesBound
open Arche.Lessons.Quivers Arche.Lessons.Quivers.Orbits Arche.Lessons.Quivers.TitsForm
open MulAction

variable (K : Type*) [Field K] [Finite K] {I A : Type} [Fintype I] [Fintype A]
  (Q : Quiv I A) (d : I → ℕ)

omit [Fintype A] in
/-- The same nonzero scalar at every vertex preserves every arrow. -/
theorem scalars (hd : ∃ i, 0 < d i) (M : Mats K Q d) :
    Nat.card K - 1 ≤ Nat.card (stabilizer (Gd K d) M) := by
  let scale (u : Kˣ) : Gd K d := fun _ => LinearEquiv.smulOfNeZero K _ (u : K) u.ne_zero
  have fixed (u : Kˣ) : scale u ∈ stabilizer (Gd K d) M := by
    rw [mem_stabilizer_iff, smul_eq_iff]
    intro a x
    change M a ((u : K) • x) = (u : K) • M a x
    rw [map_smul]
  rw [← Nat.card_units]
  refine Nat.card_le_card_of_injective (fun u => (⟨scale u, fixed u⟩ : stabilizer (Gd K d) M)) ?_
  intro u v huv
  obtain ⟨i, hi⟩ := hd
  have he := congrFun (congrArg Subtype.val huv) i
  have hx := congrArg (fun e : (Fin (d i) → K) ≃ₗ[K] (Fin (d i) → K) => e (fun _ => 1) ⟨0, hi⟩) he
  change (u : K) * 1 = (v : K) * 1 at hx
  exact Units.ext (by simpa using hx)

/-- The lower bound (s−1)s^(−Q(d)), with denominators cleared. -/
theorem lowerBound (hd : ∃ i, 0 < d i) :
    Nat.card K ^ (∑ a, d (Q.src a) * d (Q.tgt a)) * (Nat.card K - 1) ≤
    Nat.card (orbitRel.Quotient (Gd K d) (Mats K Q d)) * Nat.card K ^ (∑ i, d i ^ 2) := by
  rw [← card_mats (Q := Q) (d := d)]
  exact (card_mats_le (scalars K Q d hd)).trans (Nat.mul_le_mul_left _ card_Gd_le)

end Arche.Lessons.Astra.LevelsAboveTreatises.PicturesBound
