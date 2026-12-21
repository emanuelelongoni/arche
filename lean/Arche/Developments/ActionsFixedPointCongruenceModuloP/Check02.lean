import Mathlib.GroupTheory.PGroup
import Mathlib.Data.ZMod.Basic

namespace Arche.Developments.ActionsFixedPointCongruenceModuloP.Check02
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

section Example


-- Zero-based labels. Index the permutation powers by the additive group Fin 4.
def act (k : Fin 4) (x : Fin 7) : Fin 7 :=
  if x.val < 4 then ⟨(x.val + k.val) % 4, by omega⟩
  else if x.val < 6 then ⟨4 + (x.val + k.val) % 2, by omega⟩ else x

def size (x : Fin 7) := (Finset.univ.image fun k => act k x).card
def common := (Finset.univ.filter fun x => ∀ k, act k x = x).card


def orbits := Finset.univ.image fun x : Fin 7 => Finset.univ.image fun k => act k x

def errors : Prop :=
  (∀ x, act 0 x = x) ∧ (∀ i j x, act (i+j) x = act i (act j x)) ∧
  Fintype.card (Fin 4) = 2^2 ∧
  size 0 ≠ (Finset.univ.filter fun k => act k 0 = 0).card ∧
  size 4 ≠ Fintype.card (Fin 4) ∧
  (4 ∣ (2:ℕ)^2 ∧ 1 < (4:ℕ) ∧ 4 ≠ (2:ℕ)) ∧
  (2 ∣ (2:ℕ)^2 ∧ 1 < (2:ℕ) ∧ 2 ≠ (2:ℕ)^2) ∧
  7 - common ≠ (∑ o ∈ orbits, o.card) ∧
  7 - common ≠ (∑ o ∈ orbits with o.card = 1, o.card)

theorem counterexamples : errors := by
  unfold errors
  decide +kernel
end Example

theorem certificate [Fintype X] {p n : ℕ} (hp : p.Prime) (hg : Nat.card P = p^n) :
    (∀ x : X, Nat.card (orbit P x) = (stabilizer P x).index ∧
      Nat.card (orbit P x) ∣ p^n) ∧
    (∀ d : ℕ, d ∣ p^n → 1 < d → p ∣ d) ∧
    (Nat.card X - Nat.card (fixedPoints P X) =
      ∑ w : Ω with Nat.card w.orbit ≠ 1, Nat.card w.orbit) ∧
    p ∣ Nat.card X - Nat.card (fixedPoints P X) ∧ errors := by
  have div (x : X) : Nat.card (orbit P x) = (stabilizer P x).index :=
    Nat.card_congr (orbitEquivQuotientStabilizer P x)
  have step (d : ℕ) (hd : d ∣ p^n) (hlt : 1 < d) : p ∣ d := by
    obtain ⟨t, -, rfl⟩ := (Nat.dvd_prime_pow hp).mp hd
    exact dvd_pow_self p (by intro h; simp [h] at hlt)
  refine ⟨fun x => ⟨div x, by rw [div, ← hg]; exact (stabilizer P x).index_dvd_card⟩,
    step, by rw [removeOnce P X, Nat.add_sub_cancel_left], ?_, counterexamples⟩
  rw [removeOnce P X, Nat.add_sub_cancel_left]
  refine Finset.dvd_sum fun w hw => ?_
  have h := (Finset.mem_filter.mp hw).2
  obtain ⟨x, rfl⟩ := Quotient.exists_rep w
  have : Nonempty (orbit P x) := ⟨⟨x, mem_orbit_self _⟩⟩
  exact step (Nat.card (orbit P x)) (by rw [div, ← hg]; exact (stabilizer P x).index_dvd_card)
    (lt_of_le_of_ne Nat.card_pos (Ne.symm h))

#print axioms certificate
end Arche.Developments.ActionsFixedPointCongruenceModuloP.Check02
