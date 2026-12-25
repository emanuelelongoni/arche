import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.WallOfLamps.Claim2

/-!
Certificate for the claim `m2` of `dev.grp.order.complete-lattice.wall-of-lamps`, stated in the
sections "One side is enough" ("Now for the lamps") and "What happens without lamp zero?".
-/

/-- The integers that one can reach from `S` by adding and subtracting. -/
def reached (S : Set ℕ) : AddSubgroup ℤ := AddSubgroup.closure ((↑) '' S)

/-- They are the multiples of one natural number `d`. -/
theorem exists_generator (S : Set ℕ) : ∃ d : ℕ, reached S = AddSubgroup.zmultiples (d : ℤ) := by
  obtain ⟨a, ha⟩ := (reached S).isAddCyclic_iff_exists_zmultiples_eq.1
    (AddSubgroup.isAddCyclic (reached S))
  refine ⟨a.natAbs, ?_⟩
  rw [← ha, Int.zmultiples_natAbs]

/-- A number divides everything in `S` exactly when it divides everything that can be reached. -/
theorem dvd_reached (S : Set ℕ) (c : ℕ) :
    (∀ s ∈ S, c ∣ s) ↔ ∀ z ∈ reached S, (c : ℤ) ∣ z := by
  constructor
  · intro h z hz
    have hle : reached S ≤ AddSubgroup.zmultiples (c : ℤ) := by
      refine (AddSubgroup.closure_le _).2 ?_
      rintro _ ⟨s, hs, rfl⟩
      exact Int.mem_zmultiples_iff.2 (Int.natCast_dvd_natCast.2 (h s hs))
    exact Int.mem_zmultiples_iff.1 (hle hz)
  · intro h s hs
    exact Int.natCast_dvd_natCast.1 (h s (AddSubgroup.subset_closure ⟨s, hs, rfl⟩))

/-- If the multiples of `d` are what can be reached from `S`, then `d` is the infimum of `S`. -/
theorem generator_is_inf {S : Set ℕ} {d : ℕ} (hd : reached S = AddSubgroup.zmultiples (d : ℤ))
    (c : ℕ) : (∀ s ∈ S, c ∣ s) ↔ c ∣ d := by
  rw [dvd_reached, hd]
  constructor
  · exact fun h => Int.natCast_dvd_natCast.1 (h d (AddSubgroup.mem_zmultiples _))
  · exact fun h z hz => (Int.natCast_dvd_natCast.2 h).trans (Int.mem_zmultiples_iff.1 hz)

/-- The claim `m2`. -/
theorem certificate :
    -- the argument of the page: what can be reached from `S` by adding and subtracting are the
    -- multiples of one number `d`, and `c` divides everything in `S` exactly when it divides
    -- everything that can be reached, and so exactly when it divides `d`
    (∀ S : Set ℕ, ∃ d : ℕ, reached S = AddSubgroup.zmultiples (d : ℤ) ∧
      ∀ c : ℕ, ((∀ s ∈ S, c ∣ s) ↔ ∀ z ∈ reached S, (c : ℤ) ∣ z) ∧
        ((∀ s ∈ S, c ∣ s) ↔ c ∣ d)) ∧
    -- every set `S` of natural numbers has a greatest lower bound for divisibility
    (∀ S : Set ℕ, ∃ d : ℕ, ∀ c : ℕ, (∀ s ∈ S, c ∣ s) ↔ c ∣ d) ∧
    -- among the positive integers every nonempty set has a greatest lower bound `d`: it divides every
    -- element of `S`, and every common divisor divides it
    (∀ S : Set ℕ, (∀ s ∈ S, 0 < s) → S.Nonempty →
      ∃ d : ℕ, 0 < d ∧ (∀ s ∈ S, d ∣ s) ∧ ∀ c : ℕ, 0 < c → (∀ s ∈ S, c ∣ s) → c ∣ d) ∧
    -- the empty set has none
    (¬ ∃ d : ℕ, 0 < d ∧ (∀ s ∈ (∅ : Set ℕ), d ∣ s) ∧
      ∀ c : ℕ, 0 < c → (∀ s ∈ (∅ : Set ℕ), c ∣ s) → c ∣ d) ∧
    -- the set of all positive squares has no upper bound among the positive integers
    ¬ ∃ u : ℕ, 0 < u ∧ ∀ s ∈ {s : ℕ | ∃ k, 0 < k ∧ s = k ^ 2}, s ∣ u := by
  have inf : ∀ S : Set ℕ, ∃ d : ℕ, ∀ c : ℕ, (∀ s ∈ S, c ∣ s) ↔ c ∣ d := fun S =>
    (exists_generator S).elim fun d hd => ⟨d, generator_is_inf hd⟩
  refine ⟨fun S => ?_, inf, ?_, ?_, ?_⟩
  · obtain ⟨d, hd⟩ := exists_generator S
    exact ⟨d, hd, fun c => ⟨dvd_reached S c, generator_is_inf hd c⟩⟩
  · rintro S hS ⟨s, hs⟩
    obtain ⟨d, hd⟩ := inf S
    have hl := (hd d).2 dvd_rfl
    exact ⟨d, Nat.pos_of_dvd_of_pos (hl s hs) (hS s hs), hl, fun c _ h => (hd c).1 h⟩
  · rintro ⟨d, hd, -, h⟩
    have := Nat.le_of_dvd hd (h (d + 1) (by omega) (by simp))
    omega
  · rintro ⟨u, hu, h⟩
    have := Nat.le_of_dvd hu (h ((u + 1) ^ 2) ⟨u + 1, by omega, rfl⟩)
    nlinarith

end Arche.Developments.WallOfLamps.Claim2
