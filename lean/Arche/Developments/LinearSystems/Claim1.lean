import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Arche.Developments.LinearSystems.Claim1

/-!
Certificate for the claim `m1` of `dev.lin.systems.how-many-solutions`, stated in the opening, in the
figure of the planes and in the section "How to show that there is no solution".

The planes `x + y + z = a`, `y - z = b`, `x + 2y = c` in the space `K³` over a field `K`. No hypothesis
on `K` is needed: the main theorem states the claim for every field, and `ℚ` and `ℝ` are the two cases
that the reading speaks of. A line with the direction `(-2, 1, 1)` is a set
`{p + t(-2, 1, 1)}` for a point `p`.
-/

variable {K : Type*} [Field K]

/-- The plane `x + y + z = a`. -/
def plane₁ (a : K) : Set (Fin 3 → K) := {v | v 0 + v 1 + v 2 = a}
/-- The plane `y - z = b`. -/
def plane₂ (b : K) : Set (Fin 3 → K) := {v | v 1 - v 2 = b}
/-- The plane `x + 2y = c`. -/
def plane₃ (c : K) : Set (Fin 3 → K) := {v | v 0 + 2 * v 1 = c}
/-- The line through `p` with the direction `(-2, 1, 1)`. -/
def line (p : Fin 3 → K) : Set (Fin 3 → K) := {v | ∃ t : K, v = p + t • ![-2, 1, 1]}

theorem mem_line (v : Fin 3 → K) (x y z : K) :
    v ∈ line ![x, y, z] ↔ ∃ t, v 0 = x - 2 * t ∧ v 1 = y + t ∧ v 2 = z + t := by
  refine exists_congr fun t => ?_
  simp [funext_iff, Fin.forall_fin_succ, sub_eq_add_neg, mul_comm]

theorem first_second (a b : K) : plane₁ a ∩ plane₂ b = line ![a - b, b, 0] := by
  ext v
  rw [mem_line]
  constructor
  · rintro ⟨h1, h2⟩
    have h1 : v 0 + v 1 + v 2 = a := h1
    have h2 : v 1 - v 2 = b := h2
    exact ⟨v 2, by linear_combination h1 - h2, by linear_combination h2, by ring⟩
  · rintro ⟨t, h0, h1, h2⟩
    exact ⟨show v 0 + v 1 + v 2 = a by rw [h0, h1, h2]; ring,
      show v 1 - v 2 = b by rw [h1, h2]; ring⟩

theorem first_third (a c : K) : plane₁ a ∩ plane₃ c = line ![c, 0, a - c] := by
  ext v
  rw [mem_line]
  constructor
  · rintro ⟨h1, h3⟩
    have h1 : v 0 + v 1 + v 2 = a := h1
    have h3 : v 0 + 2 * v 1 = c := h3
    exact ⟨v 1, by linear_combination h3, by ring, by linear_combination h1 - h3⟩
  · rintro ⟨t, h0, h1, h2⟩
    exact ⟨show v 0 + v 1 + v 2 = a by rw [h0, h1, h2]; ring,
      show v 0 + 2 * v 1 = c by rw [h0, h1]; ring⟩

theorem second_third (b c : K) : plane₂ b ∩ plane₃ c = line ![c, 0, -b] := by
  ext v
  rw [mem_line]
  constructor
  · rintro ⟨h2, h3⟩
    have h2 : v 1 - v 2 = b := h2
    have h3 : v 0 + 2 * v 1 = c := h3
    exact ⟨v 1, by linear_combination h3, by ring, by linear_combination -h2⟩
  · rintro ⟨t, h0, h1, h2⟩
    exact ⟨show v 1 - v 2 = b by rw [h1, h2]; ring,
      show v 0 + 2 * v 1 = c by rw [h0, h1]; ring⟩

/-- A point on all three planes forces `c = a + b`. -/
theorem compatible {a b c : K} {v : Fin 3 → K} (h1 : v ∈ plane₁ a) (h2 : v ∈ plane₂ b)
    (h3 : v ∈ plane₃ c) : c = a + b := by
  have h1 : v 0 + v 1 + v 2 = a := h1
  have h2 : v 1 - v 2 = b := h2
  have h3 : v 0 + 2 * v 1 = c := h3
  linear_combination h1 + h2 - h3

/-- The claim `m1`, over every field. -/
theorem certificate (K : Type*) [Field K] :
    -- the direction is not zero, so that `line p` is a line
    (![-2, 1, 1] : Fin 3 → K) ≠ 0 ∧
    (∀ a b c : K,
      -- any two of the planes meet in a line with this direction
      (∃ p : Fin 3 → K, {v : Fin 3 → K | v 0 + v 1 + v 2 = a ∧ v 1 - v 2 = b} =
        {v | ∃ t : K, v = p + t • ![-2, 1, 1]}) ∧
      (∃ p : Fin 3 → K, {v : Fin 3 → K | v 0 + v 1 + v 2 = a ∧ v 0 + 2 * v 1 = c} =
        {v | ∃ t : K, v = p + t • ![-2, 1, 1]}) ∧
      (∃ p : Fin 3 → K, {v : Fin 3 → K | v 1 - v 2 = b ∧ v 0 + 2 * v 1 = c} =
        {v | ∃ t : K, v = p + t • ![-2, 1, 1]}) ∧
      -- if `c = a + b`, one such line is the intersection of any two, and of all three
      (c = a + b → ∃ p : Fin 3 → K,
        {v : Fin 3 → K | v 0 + v 1 + v 2 = a ∧ v 1 - v 2 = b} =
          {v | ∃ t : K, v = p + t • ![-2, 1, 1]} ∧
        {v : Fin 3 → K | v 0 + v 1 + v 2 = a ∧ v 0 + 2 * v 1 = c} =
          {v | ∃ t : K, v = p + t • ![-2, 1, 1]} ∧
        {v : Fin 3 → K | v 1 - v 2 = b ∧ v 0 + 2 * v 1 = c} =
          {v | ∃ t : K, v = p + t • ![-2, 1, 1]} ∧
        {v : Fin 3 → K | v 0 + v 1 + v 2 = a ∧ v 1 - v 2 = b ∧ v 0 + 2 * v 1 = c} =
          {v | ∃ t : K, v = p + t • ![-2, 1, 1]}) ∧
      -- if `c ≠ a + b`, no point lies on all three
      (c ≠ a + b →
        ¬ ∃ v : Fin 3 → K, v 0 + v 1 + v 2 = a ∧ v 1 - v 2 = b ∧ v 0 + 2 * v 1 = c)) ∧
    -- the first equation plus the second minus the third, for `a = 3`, `b = 0`, `c = 4`
    (∀ x y z : K, (x + y + z) + (y - z) - (x + 2 * y) = 0) ∧
    (3 + 0 - 4 : K) = -1 := by
  refine ⟨fun e => one_ne_zero (congrFun e 1), fun a b c => ⟨⟨_, first_second a b⟩,
    ⟨_, first_third a c⟩, ⟨_, second_third b c⟩, ?_, ?_⟩, fun x y z => by ring, by ring⟩
  · rintro rfl
    -- all three intersections are the first one
    have third (v : Fin 3 → K) (h1 : v 0 + v 1 + v 2 = a) (h2 : v 1 - v 2 = b) :
        v 0 + 2 * v 1 = a + b := by linear_combination h1 + h2
    refine ⟨_, first_second a b, Eq.trans ?_ (first_second a b),
      Eq.trans ?_ (first_second a b), Eq.trans ?_ (first_second a b)⟩
    · ext v
      exact ⟨fun ⟨h1, h3⟩ => ⟨h1, show v 1 - v 2 = b by linear_combination h3 - h1⟩,
        fun ⟨h1, h2⟩ => ⟨h1, third v h1 h2⟩⟩
    · ext v
      exact ⟨fun ⟨h2, h3⟩ => ⟨show v 0 + v 1 + v 2 = a by linear_combination h3 - h2, h2⟩,
        fun ⟨h1, h2⟩ => ⟨h2, third v h1 h2⟩⟩
    · ext v
      exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, third v h1 h2⟩⟩
  · rintro ne ⟨v, h1, h2, h3⟩
    exact ne (compatible h1 h2 h3)

end Arche.Developments.LinearSystems.Claim1
