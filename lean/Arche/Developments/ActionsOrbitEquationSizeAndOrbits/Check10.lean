import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.IntervalCases

namespace Arche.Developments.ActionsOrbitEquationSizeAndOrbits.Check10
open MulAction
open scoped Classical

abbrev P := Equiv.Perm (Fin 7)
def g : P := Equiv.swap 0 1 * Equiv.swap 2 3 * Equiv.swap 3 4

theorem period : orderOf g = 6 := by
  rw [orderOf_eq_iff (by decide : 0 < 6)]
  exact ⟨by decide, by decide⟩

def powers : Finset P := (Finset.range 6).image (g ^ ·)
def row (x : Fin 7) := ((powers.image (· x)).card, (powers.filter fun h => h x = x).card)

theorem allPowers : ∀ h : P, h ∈ powers ↔ h ∈ Subgroup.zpowers g := by
  intro h
  rw [powers, Finset.mem_image, Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨n, _, rfl⟩
    exact ⟨n, zpow_natCast _ _⟩
  rintro ⟨n, rfl⟩
  have e := zpow_mod_orderOf g n
  rw [period] at e
  refine ⟨(n % 6).toNat, Finset.mem_range.mpr (by omega), ?_⟩
  rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
  exact e

def blocks := Finset.univ.image (fun x : Fin 7 => powers.image (· x))
def count (p : ℕ) := (blocks.filter fun s => ¬ p ∣ s.card).card
def least (p a : ℕ) : Prop :=
  (∃ x : Fin 7, ¬ p ∣ (row x).1 ∧ (row x).2 = a) ∧
  ∀ x : Fin 7, ¬ p ∣ (row x).1 → a ≤ (row x).2

theorem certificate :
    (∀ h : P, h ∈ powers ↔ h ∈ Subgroup.zpowers g) ∧
    blocks = {{0,1},{2,3,4},{5},{6}} ∧
    count 2 = 3 ∧ least 2 2 ∧ count 3 = 3 ∧ least 3 3 := by
  refine ⟨allPowers, ?_⟩
  unfold least
  decide

#print axioms certificate
end Arche.Developments.ActionsOrbitEquationSizeAndOrbits.Check10
