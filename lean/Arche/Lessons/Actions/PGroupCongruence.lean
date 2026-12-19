import Mathlib.GroupTheory.PGroup

/-! The fixed-point congruence for a `p`-group that may be infinite. -/

set_option autoImplicit false

namespace Arche.Lessons.Actions.PGroupCongruence

open MulAction

universe u v

variable {G : Type u} {X : Type v} [Group G] [MulAction G X]

/-- The kernel `K` of the action. -/
abbrev kernel (G : Type u) (X : Type v) [Group G] [MulAction G X] : Subgroup G :=
  (toPermHom G X).ker

/-- Step 1: `G/K` acts on `X` by `(gK) · x = g · x`. -/
@[instance_reducible]
def quotientAction (G : Type u) (X : Type v) [Group G] [MulAction G X] :
    MulAction (G ⧸ kernel G X) X :=
  MulAction.compHom X (QuotientGroup.kerLift (toPermHom G X))

theorem quotientAction_apply (g : G) (x : X) :
    (quotientAction G X).smul (g : G ⧸ kernel G X) x = g • x := rfl

/-- Step 1: `G/K` is finite, because it embeds in the permutations of the finite set `X`. -/
theorem quotient_finite [Finite X] : Finite (G ⧸ kernel G X) :=
  Finite.of_injective _ (QuotientGroup.kerLift_injective (toPermHom G X))

/-- grp.actions.p-group-fixed-point-congruence.proof-pass-to-the-quotient-by-the-kernel.
The hypothesis on `G` is the formulation by the orders of elements. -/
theorem card_fixedPoints_modEq {p : ℕ} (hp : p.Prime)
    (powers : ∀ g : G, ∃ k : ℕ, orderOf g = p ^ k) [Finite X] :
    Nat.card (fixedPoints G X) ≡ Nat.card X [MOD p] := by
  have : Fact p.Prime := ⟨hp⟩
  -- finite
  let _ := quotientAction G X
  have acts (g : G) (x : X) : (g : G ⧸ kernel G X) • x = g • x := rfl
  have finite : Finite (G ⧸ kernel G X) := quotient_finite
  -- order: the order of gK divides the order p^k of g, so G/K has order p^n.
  have order : ∃ n : ℕ, Nat.card (G ⧸ kernel G X) = p ^ n := by
    have elements (q : G ⧸ kernel G X) : ∃ j : ℕ, orderOf q = p ^ j := by
      induction q using QuotientGroup.induction_on with
      | H g =>
        obtain ⟨k, hk⟩ := powers g
        have power : (g : G ⧸ kernel G X) ^ p ^ k = 1 := by
          rw [← QuotientGroup.mk_pow, ← hk, pow_orderOf_eq_one, QuotientGroup.mk_one]
        obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one power)
        exact ⟨j, hj⟩
    exact IsPGroup.iff_card.mp (IsPGroup.iff_orderOf.mpr elements)
  -- same: the two groups fix the same points.
  have same : fixedPoints (G ⧸ kernel G X) X = fixedPoints G X := by
    ext x
    constructor
    · intro h g
      rw [← acts]
      exact h g
    · intro h q
      induction q using QuotientGroup.induction_on with
      | H g => rw [acts]; exact h g
  -- count: the congruence for the group G/K of order p^n.
  obtain ⟨n, hn⟩ := order
  have count : Nat.card (fixedPoints (G ⧸ kernel G X) X) ≡ Nat.card X [MOD p] :=
    ((IsPGroup.of_card hn).card_modEq_card_fixedPoints X).symm
  rwa [same] at count

/-- The remark of grp.actions.p-group-fixed-point-congruence on the empty set. -/
theorem empty_case [IsEmpty X] : Nat.card (fixedPoints G X) = 0 ∧ Nat.card X = 0 :=
  ⟨Nat.card_of_isEmpty, Nat.card_of_isEmpty⟩

/-- x.grp.actions.p-group-fixed-point-congruence.solution, with its closing remark as the second
conclusion. -/
theorem problem {p : ℕ} (hp : p.Prime) (powers : ∀ g : G, ∃ k : ℕ, orderOf g = p ^ k)
    [Finite X] :
    (p ∣ Nat.card X ↔ p ∣ Nat.card (fixedPoints G X)) ∧
      (¬ p ∣ Nat.card X → (fixedPoints G X).Nonempty) := by
  -- difference
  have difference : ∃ m : ℤ, (Nat.card X : ℤ) = Nat.card (fixedPoints G X) + m * p := by
    obtain ⟨m, hm⟩ := (Nat.modEq_iff_dvd.mp (card_fixedPoints_modEq (X := X) hp powers))
    exact ⟨m, by rw [mul_comm m, ← hm]; ring⟩
  -- both
  obtain ⟨m, hm⟩ := difference
  have both : p ∣ Nat.card X ↔ p ∣ Nat.card (fixedPoints G X) := by
    rw [← Int.natCast_dvd_natCast, ← Int.natCast_dvd_natCast]
    constructor
    · intro h
      have : (Nat.card (fixedPoints G X) : ℤ) = Nat.card X - m * p := by rw [hm]; ring
      rw [this]
      exact dvd_sub h (dvd_mul_left _ _)
    · intro h
      rw [hm]
      exact dvd_add h (dvd_mul_left _ _)
  refine ⟨both, fun h => ?_⟩
  rw [both] at h
  by_contra none
  rw [Set.not_nonempty_iff_eq_empty] at none
  exact h (by simp [none])

end Arche.Lessons.Actions.PGroupCongruence
