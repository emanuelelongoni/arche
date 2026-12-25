import Mathlib.Data.Rat.Lemmas
import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.WallOfLamps.Claim4

/-!
Certificate for the claim `m4` of `dev.grp.order.complete-lattice.wall-of-lamps`, stated in the
problem "A point that must stand still". In a complete lattice `sInf D` is the infimum of `D`.
-/

/-- The infimum `m` of all `x` with `f x ≤ x` is a fixed point, with the two steps of the page: first
`f m ≤ m`, then `f m` belongs to the set as well. -/
theorem fixed {P : Type*} [CompleteLattice P] {f : P → P} (hf : ∀ x y, x ≤ y → f x ≤ f y) {m : P}
    (hm : IsGLB {x | f x ≤ x} m) : f m = m := by
  have h1 : f m ≤ m := hm.2 fun x hx => (hf m x (hm.1 hx)).trans hx
  exact h1.antisymm (hm.1 (hf _ _ h1))

/-- The map of the third part. -/
def move (q : ℚ) : ℚ := (2 * q + 1) / (2 * q + 2)

/-- There is no rational number with the square `1/2`. -/
theorem sq_ne_half (q : ℚ) : q ^ 2 ≠ 1 / 2 := by
  intro h
  have h2 : IsSquare (2 : ℚ) := ⟨2 * q, by linarith [h, sq q]⟩
  rw [show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, Rat.isSquare_natCast_iff] at h2
  exact Nat.prime_two.prime.not_isSquare h2

theorem move_eq {q : ℚ} (h : q ≠ -1) : move q = 1 - 1 / (2 * q + 2) := by
  have : 2 * q + 2 ≠ 0 := fun h0 => h (by linarith)
  unfold move
  rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq this]
  ring

/-- The claim `m4`. -/
theorem certificate :
    -- in a complete lattice `P` let `f` be order-preserving; the infimum `m` of all `x` with
    -- `f x ≤ x` exists and satisfies `f m = m`
    (∀ (P : Type*) [CompleteLattice P] (f : P → P), (∀ x y, x ≤ y → f x ≤ f y) →
      ∃ m, IsGLB {x | f x ≤ x} m ∧ f m = m) ∧
    -- `f(q) = (2q+1)/(2q+2)` sends the rational numbers in `[0, 1]` into `[1/2, 3/4]`
    (∀ q : ℚ, 0 ≤ q → q ≤ 1 → 1 / 2 ≤ move q ∧ move q ≤ 3 / 4) ∧
    -- it is order-preserving there
    (∀ p q : ℚ, 0 ≤ p → p ≤ q → q ≤ 1 → move p ≤ move q) ∧
    -- it has no fixed point among the rational numbers (it is not defined at `-1`)
    (∀ q : ℚ, q ≠ -1 → move q ≠ q) ∧
    -- the reasons of the page
    (∀ q : ℚ, q ≠ -1 → move q = 1 - 1 / (2 * q + 2) ∧ (move q = q ↔ q ^ 2 = 1 / 2)) ∧
    ∀ q : ℚ, q ^ 2 ≠ 1 / 2 := by
  have fix : ∀ q : ℚ, q ≠ -1 → (move q = q ↔ q ^ 2 = 1 / 2) := by
    intro q h
    have h0 : 2 * q + 2 ≠ 0 := fun h0 => h (by linarith)
    rw [move, div_eq_iff h0]
    constructor <;> intro h <;> linarith [sq q]
  refine ⟨fun P _ f hf => ⟨_, isGLB_sInf _, fixed hf (isGLB_sInf _)⟩, fun q h0 h1 => ?_,
    fun p q h0 hpq _ => ?_, fun q h hq => sq_ne_half q ((fix q h).1 hq),
    fun q h => ⟨move_eq h, fix q h⟩, sq_ne_half⟩
  · have hp : 0 < 2 * q + 2 := by linarith
    unfold move
    rw [le_div_iff₀ hp, div_le_iff₀ hp]
    constructor <;> linarith
  · unfold move
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith

end Arche.Developments.WallOfLamps.Claim4
