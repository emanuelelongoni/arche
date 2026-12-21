import Mathlib.GroupTheory.PGroup
import Mathlib.Data.ZMod.Basic

namespace Arche.Developments.ActionsFixedPointCongruenceModuloP.Check03
open MulAction

open scoped Classical

variable (P X : Type*) [Group P] [MulAction P X]
local notation "Ω" => orbitRel.Quotient P X

-- Adapted from Arche.FixedPoints.removeOnce, without finiteness of P.
theorem removeOnce [Fintype X] : Nat.card X = Nat.card (fixedPoints P X) +
    ∑ w : Ω with Nat.card w.orbit ≠ 1, Nat.card w.orbit := by
  have one (x : X) : Nat.card (orbit P x) = 1 ↔ x ∈ fixedPoints P X := by
    rw [Nat.card_eq_fintype_card, mem_fixedPoints_iff_card_orbit_eq_one]
  have singles : (∑ w : Ω with Nat.card w.orbit = 1, Nat.card w.orbit) =
      Nat.card (fixedPoints P X) := by
    rw [Nat.card_eq_fintype_card (α := ↥(fixedPoints P X)), ← Finset.card_univ, Finset.card_eq_sum_ones]
    symm
    refine Finset.sum_bij (fun x _ => ⟦x.val⟧) ?_ ?_ ?_ ?_
    · intro x _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (one x.val).mpr x.property⟩
    · intro x _ y _ same
      exact Subtype.ext (mem_fixedPoints'.mp y.property x.val (Quotient.exact same))
    · intro w hw
      obtain ⟨x, rfl⟩ := Quotient.exists_rep w
      exact ⟨⟨x, (one x).mp (Finset.mem_filter.mp hw).2⟩, Finset.mem_univ _, rfl⟩
    · intro x _
      exact ((one x.val).mpr x.property).symm
  have partition := (Nat.card_congr (selfEquivSigmaOrbits' P X)).trans Nat.card_sigma
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun w : Ω => Nat.card w.orbit = 1),
    singles] at partition
  exact partition

theorem certificate [Finite P] (m : ℕ) (hm : Nat.card P = m) :
    (∀ x : X, Finite (orbit P x) ∧ Nat.card (orbit P x) =
      m / Nat.card (stabilizer P x)) ∧
    (∀ p n d : ℕ, p.Prime → d ∣ p^n → ∃ t ≤ n, d = p^t) ∧
    (2 ∣ (4:ℕ)^1 ∧ ¬ 4 ∣ (2:ℕ) ∧ ∀ t : ℕ, 2 ≠ 4^t) ∧
    (∀ [Fintype X], Nat.card X = Nat.card (fixedPoints P X) +
      ∑ w : Ω with Nat.card w.orbit ≠ 1, Nat.card w.orbit) := by
  refine ⟨fun x => ⟨Finite.of_equiv _ (orbitEquivQuotientStabilizer P x).symm, ?_⟩, fun _ _ _ hp hd => (Nat.dvd_prime_pow hp).mp hd,
    ⟨by decide, by decide, ?_⟩, fun [_] => removeOnce P X⟩
  · rw [← hm, ← (stabilizer P x).index_mul_card, Nat.mul_div_cancel _ Nat.card_pos]
    exact Nat.card_congr (orbitEquivQuotientStabilizer P x)
  · rintro (_|t)
    · decide
    · intro h
      exact (by decide : ¬ 4 ∣ (2:ℕ)) (by rw [h, pow_succ]; exact dvd_mul_left _ _)

#print axioms certificate
end Arche.Developments.ActionsFixedPointCongruenceModuloP.Check03
