import Arche.Lessons.Actions.OrbitCounting

set_option autoImplicit false

namespace Arche.Developments.BurnsideCountingOrbits.Claim4
open MulAction Arche.OrbitCounting

/-!
Certificate for the claim `m4` of `dev.grp.actions.burnside.counting-orbits`, stated in the section
"What one orbit contributes".

A finite group `G` acts on a finite set `X`, which may be empty, with
`N = Nat.card (orbitRel.Quotient G X)` orbits. The point `x` has the weight `1 / m`, where `m` is the
number of points in its orbit.

1. The weights of the points of any orbit add up to `1`.
2. The weights of all points add up to `N`.
3. The weight of `x` is `|G_x| / |G|`.

The weights are rational numbers. Part 2 is `totalWeight` in `Arche.Lessons.Actions.OrbitCounting`,
and part 3 is the orbit–stabiliser formula.
-/

universe u v

variable (G : Type u) (X : Type v) [Group G] [MulAction G X]

/-- The weight of the point `x`: one divided by the number of points in its orbit. -/
noncomputable def weight (x : X) : ℚ := 1 / Nat.card (orbit G x)

/-- The weights of the points in the orbit of `x` add up to `1`. -/
theorem weight_orbit [Finite X] (x : X) [Fintype (orbit G x)] :
    ∑ y : orbit G x, weight G X (y : X) = 1 := by
  have same (y : orbit G x) : weight G X (y : X) = 1 / Nat.card (orbit G x) := by
    rw [weight, orbit_eq_iff.mpr y.property]
  have : Nonempty (orbit G x) := ⟨⟨x, mem_orbit_self x⟩⟩
  rw [Finset.sum_congr rfl fun y _ => same y, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card, mul_one_div, div_self (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]

/-- The weight of `x` is `|G_x| / |G|`. -/
theorem weight_eq [Finite G] [Finite X] (x : X) :
    weight G X x = Nat.card (stabilizer G x) / Nat.card G := by
  have := Fintype.ofFinite G
  have := Fintype.ofFinite X
  have hG : (Nat.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [weight, columnSize G X x, div_div, mul_comm, ← div_div, div_self hG]

/-- The claim `m4`. -/
theorem certificate [Finite G] [Fintype X] :
    (∀ (x : X) [Fintype (orbit G x)], ∑ y : orbit G x, (1 : ℚ) / Nat.card (orbit G (y : X)) = 1) ∧
    ∑ x : X, (1 : ℚ) / Nat.card (orbit G x) = Nat.card (orbitRel.Quotient G X) ∧
    ∀ x : X, (1 : ℚ) / Nat.card (orbit G x) = Nat.card (stabilizer G x) / Nat.card G :=
  ⟨fun x _ => weight_orbit G X x, totalWeight G X, weight_eq G X⟩

end Arche.Developments.BurnsideCountingOrbits.Claim4
