import Arche.Lessons.Astra.ClaimsDevGeoPackingTouchingAThirteenthBall1.Counts

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsDevGeoPackingTouchingAThirteenthBall2.Kinds
noncomputable section

open Arche.Lessons.Packing.Delsarte Arche.Lessons.Packing.Roots Finset
open Arche.Lessons.Astra.ClaimsDevGeoPackingTouchingAThirteenthBall1.Counts

abbrev Half := ↥((univ : Finset (Finset (Fin 8))).filter fun s => s.card % 2 = 0)

def first := (univ.filter fun p : Signed => v ⬝ᵥ root (.inl p) = 1).card
def second := (univ.filter fun p : Half => v ⬝ᵥ root (.inr p) = 1).card

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem certificate :
    Fintype.card Signed = 112 ∧ Fintype.card Half = 128 ∧ Function.Injective root ∧
    (∀ p : Root, root p ⬝ᵥ root p = 2) ∧ (∃ p, root p = v) ∧
    first = 24 ∧ second = 32 ∧ frequency 1 = 56 := by
  have ha : Fintype.card Half = 128 := by
    rw [Fintype.card_coe]
    have h := halfCount
    rw [powerset_univ] at h
    exact h
  have hs (p : Root) : v ⬝ᵥ root p = 1 ↔ score p = 1 := by
    rw [dot, ← Int.cast_one (R := ℝ), Int.cast_inj]
  refine ⟨integerCount, ha, root_injective, fun p => (root_mem p).2, inRoots, ?_, ?_,
    Arche.Lessons.Astra.ClaimsDevGeoPackingTouchingAThirteenthBall1.Counts.certificate.2.2.2.2.2.1⟩
  · unfold first
    simp_rw [hs]
    decide +kernel
  · unfold second
    simp_rw [hs]
    decide +kernel

end
end Arche.Lessons.Astra.ClaimsDevGeoPackingTouchingAThirteenthBall2.Kinds
