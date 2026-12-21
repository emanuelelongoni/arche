import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.GroupTheory.SpecificGroups.Quaternion

namespace Arche.Developments.ProductsComplementsNoCopyInside.Check08

set_option maxHeartbeats 4000000

open Multiplicative QuaternionGroup DihedralGroup
variable {G : Type} [Group G]

-- Cyclicity in representatives: every coset is a power of one coset.
def generated (N : G → Prop) :=
  ∃ g : G, ∀ x : G, ∃ k : ℕ, N ((g^k)⁻¹ * x)

def central (N : G → Prop) := ∀ x, N x ↔ ∀ y, x*y = y*x
def abelian (G : Type) [Group G] := ∀ x y : G, x*y = y*x

-- For these finite quotients every square lies in N. Check the two
-- possible powers directly, then reduce arbitrary powers by two.
lemma cyclicTest (N : G → Prop)
    (period : ∀ g x : G, N ((g*g)⁻¹ * x) ↔ N x) :
    generated N ↔ ∃ g : G, ∀ x : G, N x ∨ N (g⁻¹ * x) := by
  constructor
  · rintro ⟨g,h⟩
    refine ⟨g, fun x => ?_⟩
    obtain ⟨k,hk⟩ := h x
    induction k using Nat.twoStepInduction with
    | zero => exact Or.inl (by simpa using hk)
    | one => exact Or.inr (by simpa using hk)
    | more k ih _ =>
      apply ih
      rw [pow_add, pow_two, mul_inv_rev, mul_assoc] at hk
      exact (period g _).mp hk
  · rintro ⟨g,h⟩
    refine ⟨g, fun x => ?_⟩
    rcases h x with hx|hx
    · exact ⟨0, by simpa⟩
    · exact ⟨1, by simpa⟩

abbrev C := Multiplicative (ZMod 4)
abbrev Q := QuaternionGroup 2
abbrev D := DihedralGroup 4
abbrev Z := Multiplicative ℤ
def even4 (x : C) := x = 1 ∨ x = ofAdd 2
def signs (x : Q) := x = 1 ∨ x = a 2
def axis (x : Q) := x = 1 ∨ x = a 1 ∨ x = a 2 ∨ x = a 3
def half (x : D) := x = 1 ∨ x = r 2
def evenZ (x : Z) := 2 ∣ x.toAdd

theorem certificate :
    (generated even4 ∧ ¬ central even4 ∧ abelian C) ∧
    (¬ generated signs ∧ central signs ∧ ¬ abelian Q) ∧
    (generated evenZ ∧ ¬ central evenZ ∧ abelian Z) ∧
    (generated axis ∧ ¬ central axis ∧ ¬ abelian Q) ∧
    (¬ generated half ∧ central half ∧ ¬ abelian D) := by
  refine ⟨?_, ?_, ⟨?_, ?_, mul_comm⟩, ?_, ?_⟩
  · rw [cyclicTest even4 (by unfold even4; decide)]
    unfold central abelian even4
    decide +kernel
  · rw [cyclicTest signs (by unfold signs; decide)]
    unfold central abelian signs
    decide +kernel
  · refine ⟨ofAdd 1, fun x => ?_⟩
    by_cases h : 2 ∣ x.toAdd
    · exact ⟨0, by simpa [evenZ]⟩
    · refine ⟨1, ?_⟩
      change 2 ∣ (((ofAdd (1 : ℤ)) ^ (1 : ℕ))⁻¹ * x).toAdd
      simp only [pow_one, toAdd_mul, toAdd_inv, toAdd_ofAdd]
      omega
  · intro h
    exact (by decide : ¬ (2 : ℤ) ∣ 1) ((h (ofAdd 1)).mpr (mul_comm _))
  · rw [cyclicTest axis (by unfold axis; decide)]
    unfold central abelian axis
    decide +kernel
  · rw [cyclicTest half (by unfold half; decide)]
    unfold central abelian half
    decide +kernel

#print axioms certificate
end Arche.Developments.ProductsComplementsNoCopyInside.Check08
