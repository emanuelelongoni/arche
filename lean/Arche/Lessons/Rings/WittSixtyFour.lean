import Mathlib.GroupTheory.Sylow
import Mathlib.SetTheory.Cardinal.NatCard
import Arche.Lessons.Rings.WittConventions

set_option autoImplicit false

namespace Arche.Witt

/-- The Sylow argument for x.ring.witt.sixty-four.sylow.solution. -/
theorem nineUnits {R : Type*} [Ring R] (card : Nat.card R = 64)
    (inv : ∀ x : R, x ≠ 0 → IsUnit x) :
    Nat.card Rˣ = 63 ∧
    ∃ G : Subgroup Rˣ, Nat.card G = 9 ∧ ∀ a ∈ G, ∀ b ∈ G, (a : R) * b = b * a := by
  have : Finite R := Nat.finite_of_card_ne_zero (by rw [card]; exact Nat.succ_ne_zero _)
  -- A nonzero element would vanish if zero were the identity.
  have distinct : (0 : R) ≠ 1 := by
    have : Nontrivial R := Finite.one_lt_card_iff_nontrivial.mp (by rw [card]; omega)
    obtain ⟨x, hx⟩ := exists_ne (0 : R)
    intro h
    apply hx
    calc
      x = x * 1 := (mul_one x).symm
      _ = x * 0 := congrArg (x * ·) h.symm
      _ = 0 := mul_zero x
  -- Forget the inverse to identify units with the complement of zero.
  have count : Nat.card Rˣ = 63 := by
    classical
    let := Fintype.ofFinite R
    let e : Rˣ ≃ {x : R // x ≠ 0} :=
      { toFun := fun u => ⟨u, (unitsIff distinct inv u).mp u.isUnit⟩
        invFun := fun x => ((unitsIff distinct inv x).mpr x.property).unit
        left_inv := fun _ => Units.ext rfl
        right_inv := fun _ => Subtype.ext rfl }
    calc
      Nat.card Rˣ = Nat.card {x : R // x ≠ 0} := Nat.card_congr e
      _ = Nat.card R - 1 := by
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
          Fintype.card_subtype_compl (fun x : R => x = 0), Fintype.card_subtype_eq]
      _ = 63 := by rw [card]
  have prime : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  -- The full power of three in the unit group order is nine.
  have subgroup : ∃ G : Subgroup Rˣ, Nat.card G = 3 ^ 2 := by
    have factor : 63 = 3 ^ 2 * 7 := rfl
    have _coprime : ¬ 3 ∣ 7 := by omega
    have : Finite Rˣ := Nat.finite_of_card_ne_zero (by rw [count]; exact Nat.succ_ne_zero _)
    exact Sylow.exists_subgroup_card_pow_prime 3 ⟨7, count.trans factor⟩
  obtain ⟨G, hG⟩ := subgroup
  -- Prime-square order gives commutativity, which descends to ring products.
  have abelian : IsMulCommutative G :=
    IsPGroup.isMulCommutative_of_card_eq_prime_sq hG
  refine ⟨count, G, hG, ?_⟩
  intro a ha b hb
  exact congrArg (fun g : G => ((g : Rˣ) : R)) (abelian.is_comm.comm ⟨a, ha⟩ ⟨b, hb⟩)

end Arche.Witt
