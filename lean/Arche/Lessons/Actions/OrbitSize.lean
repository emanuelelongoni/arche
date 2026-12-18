import Arche.Lessons.Actions.OrbitStabiliser
import Arche.Lessons.Cosets.Lagrange

set_option autoImplicit false

namespace Arche.Lessons.Actions.OrbitSize

open Arche.Lessons.Cosets.Lagrange
open scoped Pointwise

universe u v
variable (G : Type u) {X : Type v} [Group G] [MulAction G X] (x : X)

/-- grp.actions.orbit-stabiliser.proof-coset-bijection-index compares both cardinal
and natural sizes using the same representative formula. -/
theorem orbit_index :
    Cardinal.lift.{u} (Cardinal.mk ↥(MulAction.orbit G x)) =
      Cardinal.lift.{v} (Cardinal.mk (G ⧸ MulAction.stabilizer G x)) ∧
    Nat.card ↥(MulAction.orbit G x) = (MulAction.stabilizer G x).index := by
  have pair := OrbitStabiliser.orbitPairing G x
  obtain ⟨φ, _formula, bij⟩ := pair
  let e := (Equiv.ofBijective φ bij).symm
  have compare := Cardinal.lift_mk_eq'.mpr ⟨e⟩
  exact ⟨compare, Nat.card_congr e⟩

/-- grp.actions.orbit-stabiliser.proof-coset-bijection-count applies Lagrange
to the stabiliser and substitutes the orbit size. -/
theorem orbit_count [Finite G] :
    Nat.card G = Nat.card ↥(MulAction.orbit G x) * Nat.card ↥(MulAction.stabilizer G x) := by
  let H := MulAction.stabilizer G x
  have cosets_as_sets : Nat.card (LeftClasses H) = H.index := by
    let label : G → LeftClasses H := fun g => ⟨g • (H : Set G), g, rfl⟩
    have criterion (a b : G) : label a = label b ↔
        (QuotientGroup.mk a : G ⧸ H) = QuotientGroup.mk b := by
      rw [QuotientGroup.eq]
      exact ⟨fun h => (leftCoset_eq_iff H).mp (congrArg Subtype.val h),
        fun h => Subtype.ext ((leftCoset_eq_iff H).mpr h)⟩
    let f : G ⧸ H → LeftClasses H :=
      Quotient.lift label (fun a b h => (criterion a b).mpr (Quotient.sound h))
    have bij : Function.Bijective f := by
      constructor
      · intro p q
        exact Quotient.inductionOn₂ p q fun a b => (criterion a b).mp
      · rintro ⟨s, g, rfl⟩
        exact ⟨QuotientGroup.mk g, rfl⟩
    exact Nat.card_congr (Equiv.ofBijective f bij).symm
  have lagrange : Nat.card G = H.index * Nat.card H := by
    rw [← cosets_as_sets]
    exact (lagrangeByEqualBlocks H).1
  have substitute : H.index = Nat.card ↥(MulAction.orbit G x) := (orbit_index G x).2.symm
  exact lagrange.trans (congrArg (· * Nat.card H) substitute)

/-- grp.actions.orbit-size-divides-group-order.proof-divide-the-count divides
by the positive stabiliser order and exhibits it as the cofactor. -/
theorem orbit_quotient_divides [Finite G] :
    Finite ↥(MulAction.orbit G x) ∧
    Nat.card ↥(MulAction.orbit G x) = Nat.card G / Nat.card ↥(MulAction.stabilizer G x) ∧
    Nat.card ↥(MulAction.orbit G x) ∣ Nat.card G := by
  have finite_orbit : Finite ↥(MulAction.orbit G x) :=
    Set.finite_range (fun g : G => g • x) |>.to_subtype
  have count := orbit_count G x
  have positive : 0 < Nat.card ↥(MulAction.stabilizer G x) := by
    let : Nonempty ↥(MulAction.stabilizer G x) := ⟨⟨1, (MulAction.stabilizer G x).one_mem⟩⟩
    exact Nat.card_pos
  have divide : Nat.card ↥(MulAction.orbit G x) = Nat.card G / Nat.card ↥(MulAction.stabilizer G x) := by
    rw [count, Nat.mul_div_cancel _ positive]
  have divisor : Nat.card ↥(MulAction.orbit G x) ∣ Nat.card G :=
    ⟨Nat.card ↥(MulAction.stabilizer G x), count⟩
  exact ⟨finite_orbit, divide, divisor⟩

end Arche.Lessons.Actions.OrbitSize
