import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic

/-!
# What a subgroup of index 2 must contain

Three proofs that a subgroup of index 2 contains every square, every element of odd order and every
product `a b a⁻¹ b⁻¹`.
-/

namespace Arche.Lessons.GroupProofs.Cosets.SquaresInIndexTwo

open Subgroup

variable {G : Type*} [Group G]

/-- The claim of the statement atom `grp.cosets.index-two-contains-squares` about `H`. -/
def ContainsSquares (H : Subgroup G) : Prop :=
  (∀ g : G, g ^ 2 ∈ H) ∧
  (∀ g : G, IsOfFinOrder g → Odd (orderOf g) → g ∈ H) ∧
  (∀ a b : G, a * b * a⁻¹ * b⁻¹ ∈ H) ∧
  (∀ g : G, g ∉ H → IsOfFinOrder g → Even (orderOf g)) ∧
  closure {x : G | ∃ g : G, x = g ^ 2} ≤ H

/-- Part 2 from part 1: an element of order `2m + 1` is the square of `g ^ (m + 1)`. The two
consequences follow. -/
private theorem finish {H : Subgroup G} (sq : ∀ g : G, g ^ 2 ∈ H)
    (comm : ∀ a b : G, a * b * a⁻¹ * b⁻¹ ∈ H) : ContainsSquares H := by
  have odd (g : G) (hg : Odd (orderOf g)) : g ∈ H := by
    obtain ⟨m, hm⟩ := hg
    have h1 : g ^ (2 * m + 1) = 1 := hm ▸ pow_orderOf_eq_one g
    have h2 : g = (g ^ (m + 1)) ^ 2 := by
      calc g = g * g ^ (2 * m + 1) := by rw [h1, mul_one]
        _ = g ^ (2 * m + 2) := (pow_succ' g _).symm
        _ = (g ^ (m + 1)) ^ 2 := by rw [← pow_mul]; congr 1; ring
    exact h2 ▸ sq _
  refine ⟨sq, fun g _ => odd g, comm,
    fun g hg _ => Nat.not_odd_iff_even.mp fun h => hg (odd g h), ?_⟩
  rw [closure_le]
  rintro _ ⟨g, rfl⟩
  exact sq g

open Classical in
/-- Part 3 of the parity rule: a product lies in `H` exactly when an even number of its factors lie
outside `H`. -/
private theorem parity {H : Subgroup G} (h2 : H.index = 2) (l : List G) :
    l.prod ∈ H ↔ Even (l.countP fun g => g ∉ H) := by
  induction l with
  | nil => simp [H.one_mem]
  | cons a l ih =>
    rw [List.prod_cons, mul_mem_iff_of_index_two h2, List.countP_cons, ih]
    by_cases ha : a ∈ H <;> simp [ha, Nat.even_add_one]

/-- Atom `grp.cosets.index-two-contains-squares.proof-parity-rule`. The two factors of `g g` lie on
the same side of `H`; an element of odd order is the square of a power of itself; and in
`a b a⁻¹ b⁻¹` the number of factors outside `H` is 0, 2 or 4. -/
theorem squares_by_parity (H : Subgroup G) (h2 : H.index = 2) : ContainsSquares H := by
  refine finish (fun g => ?_) (fun a b => ?_)
  · rw [pow_two, mul_mem_iff_of_index_two h2]
  · have e : a * b * a⁻¹ * b⁻¹ = [a, b, a⁻¹, b⁻¹].prod := by simp [mul_assoc]
    rw [e, parity h2]
    by_cases ha : a ∈ H <;> by_cases hb : b ∈ H <;> simp [ha, hb]; decide

/-- Atom `grp.cosets.index-two-contains-squares.proof-quotient-of-order-two`. `H` is normal and `G/H`
has two elements `1` and `C` with `C C = 1`, so every element squares to `1` and any two commute;
hence `x²` and `a b a⁻¹ b⁻¹` have trivial image. -/
theorem squares_by_quotient (H : Subgroup G) (h2 : H.index = 2) : ContainsSquares H := by
  have : H.Normal := normal_of_index_eq_two h2
  obtain ⟨C, hC, only⟩ := (Nat.card_eq_two_iff' (1 : G ⧸ H)).mp h2
  have two (q : G ⧸ H) : q = 1 ∨ q = C := or_iff_not_imp_left.mpr (only q)
  have CC : C * C = 1 := (two (C * C)).resolve_right fun h => hC (mul_eq_left.mp h)
  have sq (q : G ⧸ H) : q ^ 2 = 1 := by
    rcases two q with rfl | rfl
    · exact one_pow 2
    · rw [pow_two, CC]
  have comm (p q : G ⧸ H) : p * q = q * p := by
    rcases two p with rfl | rfl <;> rcases two q with rfl | rfl <;> simp
  refine finish (fun x => ?_) (fun a b => ?_)
  · rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, sq]
  · rw [← QuotientGroup.eq_one_iff]
    simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
    rw [comm (a : G ⧸ H) b, mul_inv_cancel_right, mul_inv_cancel]

/-- Atom `grp.cosets.index-two-contains-squares.proof-powers-land`. Some `g ^ k` with `1 ≤ k ≤ 2` lies
in `H`, so `g ^ 2` does; and `a b a⁻¹ b⁻¹ = a² (a⁻¹ b)² (b⁻¹)²` is a product of squares. -/
theorem squares_by_powers (H : Subgroup G) (h2 : H.index = 2) : ContainsSquares H := by
  have sq (g : G) : g ^ 2 ∈ H := by
    obtain ⟨k, hk0, hk2, hk⟩ := exists_pow_mem_of_index_ne_zero (H := H) (by omega) g
    rw [h2] at hk2
    obtain rfl | rfl : k = 1 ∨ k = 2 := by omega
    · rw [pow_one] at hk
      rw [pow_two]
      exact H.mul_mem hk hk
    · exact hk
  refine finish sq fun a b => ?_
  have e : a * b * a⁻¹ * b⁻¹ = a ^ 2 * (a⁻¹ * b) ^ 2 * (b⁻¹) ^ 2 := by
    simp only [pow_two]; group
  rw [e]
  exact H.mul_mem (H.mul_mem (sq a) (sq _)) (sq _)

end Arche.Lessons.GroupProofs.Cosets.SquaresInIndexTwo
