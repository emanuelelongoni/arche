import Arche.Lessons.Next.N1Shape.Fibre
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevRingSpecMapMakeTwelveZero1.Fibres
open Arche.Lessons.Next.N1Gaussian Arche.Lessons.Next.N1Shape

theorem certificate :
    Nat.card (PrimeSpectrum (Worlds.R 2)) = 1 ∧
    (∀ Q : PrimeSpectrum (Worlds.R 2), (Q.asIdeal : Set (Worlds.R 2)) = {0,1 + Worlds.I}) ∧
    Nat.card (PrimeSpectrum (Worlds.R 3)) = 1 ∧
    Nat.card (PrimeSpectrum (Worlds.R 5)) = 2 ∧
    (∀ J : Ideal GaussianInt, J.IsPrime ∧ J.comap Fibre.incl = ⊥ ↔ J = ⊥) := by
  refine ⟨Fibre.card_two, Fibre.primes_two, Fibre.card_three, Fibre.card_five, ?_⟩
  intro J
  constructor
  · rintro ⟨_,h⟩
    rw [eq_bot_iff]
    intro z hz
    have e : z.norm ∈ J.comap Fibre.incl := by
      change (z.norm : GaussianInt) ∈ J
      rw [Zsqrtd.norm_eq_mul_conj]
      exact J.mul_mem_right _ hz
    rw [h, Ideal.mem_bot] at e
    exact (Zsqrtd.norm_eq_zero_iff (by decide : (-1 : ℤ) < 0) z).mp e
  · rintro rfl
    refine ⟨inferInstance, ?_⟩
    ext n
    simp [Fibre.incl]
end Arche.Lessons.Astra.ClaimsDevRingSpecMapMakeTwelveZero1.Fibres
