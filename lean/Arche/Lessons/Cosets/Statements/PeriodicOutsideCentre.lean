import Mathlib

namespace Arche.Lessons.Cosets.Statements.PeriodicOutsideCentre

open Subgroup

variable {G : Type*} [Group G]

private theorem centreElementSplitsThroughOutsideFactors (z y : G) (central : z ∈ center G)
    (outside : y ∉ center G) :
    z * y ∉ center G ∧ y⁻¹ ∉ center G ∧
      Commute (z * y) y⁻¹ ∧ z = (z * y) * y⁻¹ := by
  have zyOutside : z*y ∉ center G := by
    intro h
    exact outside (by simpa only [inv_mul_cancel_left] using (center G).mul_mem ((center G).inv_mem central) h)
  have inverseOutside : y⁻¹ ∉ center G := fun h =>
    outside (by simpa only [inv_inv] using (center G).inv_mem h)
  have zyComm : Commute (z*y) y⁻¹ := by
    have move := mem_center_iff.mp central y⁻¹
    change (z*y)*y⁻¹ = y⁻¹*(z*y)
    calc
      _ = z := mul_inv_cancel_right z y
      _ = z * (y⁻¹ * y) := by simp
      _ = (z * y⁻¹) * y := (mul_assoc _ _ _).symm
      _ = (y⁻¹ * z) * y := by rw [move]
      _ = _ := mul_assoc _ _ _
  exact ⟨zyOutside, inverseOutside, zyComm, (mul_inv_cancel_right z y).symm⟩

private theorem centreElementOrderDividesLCM (z y : G) (central : z ∈ center G)
    (outside : y ∉ center G) :
    orderOf z ∣ Nat.lcm (orderOf (z*y)) (orderOf y) := by
  let L := Nat.lcm (orderOf (z*y)) (orderOf y)
  obtain ⟨_, _, co, eq⟩ := centreElementSplitsThroughOutsideFactors z y central outside
  have a : (z * y) ^ L = 1 := orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_lcm_left _ _)
  have b : y⁻¹ ^ L = 1 := orderOf_dvd_iff_pow_eq_one.mp (by rw [orderOf_inv]; exact Nat.dvd_lcm_right _ _)
  apply orderOf_dvd_iff_pow_eq_one.mpr
  calc
    z ^ L = ((z * y) * y⁻¹) ^ L := congrArg (· ^ L) eq
    _ = 1 := by rw [co.mul_pow, a, b, mul_one]

private theorem allOrdersFiniteFromOutsideCentre (proper : center G ≠ ⊤)
    (every : ∀ x : G, x ∉ center G → IsOfFinOrder x) (x : G) : IsOfFinOrder x := by
  by_cases hx : x ∈ center G
  · obtain ⟨y, _, outside⟩ := (not_le_iff_exists_mem_notMem).mp (mt top_le_iff.mp proper)
    have zy := (centreElementSplitsThroughOutsideFactors x y hx outside).1
    have dvd := centreElementOrderDividesLCM x y hx outside
    have positive : 0 < Nat.lcm (orderOf (x*y)) (orderOf y) :=
      Nat.lcm_pos (orderOf_pos_iff.mpr (every _ zy)) (orderOf_pos_iff.mpr (every _ outside))
    exact orderOf_pos_iff.mp (Nat.pos_of_dvd_of_pos dvd positive)
  · exact every x hx

private theorem exponentFromOutsideCentre (proper : center G ≠ ⊤) (m : ℕ)
    (every : ∀ x : G, x ∉ center G → x ^ m = 1) (x : G) : x ^ m = 1 := by
  by_cases hx : x ∈ center G
  · obtain ⟨y, _, outside⟩ := (not_le_iff_exists_mem_notMem).mp (mt top_le_iff.mp proper)
    obtain ⟨zy, yInv, co, eq⟩ := centreElementSplitsThroughOutsideFactors x y hx outside
    rw [eq, co.mul_pow, every _ zy, every _ yInv, mul_one]
  · exact every x hx

/-- Source: grp.cosets.periodic-outside-centre. -/
theorem periodicOutsideCentre (proper : center G ≠ ⊤) :
    (∀ z y : G, z ∈ center G → y ∉ center G →
      (z * y ∉ center G ∧ y⁻¹ ∉ center G ∧ Commute (z * y) y⁻¹ ∧ z = (z * y) * y⁻¹) ∧
      (IsOfFinOrder (z * y) → IsOfFinOrder y →
        IsOfFinOrder z ∧ orderOf z ∣ Nat.lcm (orderOf (z * y)) (orderOf y))) ∧
    ((∀ x : G, x ∉ center G → IsOfFinOrder x) → ∀ x : G, IsOfFinOrder x) ∧
    (∀ n : ℕ, 1 ≤ n → (∀ x : G, x ∉ center G → x ^ n = 1) → ∀ x : G, x ^ n = 1) := by
  refine ⟨?_, allOrdersFiniteFromOutsideCentre proper, fun n _ => exponentFromOutsideCentre proper n⟩
  intro z y hz hy
  refine ⟨centreElementSplitsThroughOutsideFactors z y hz hy, ?_⟩
  intro a b
  have dvd := centreElementOrderDividesLCM z y hz hy
  exact ⟨orderOf_pos_iff.mp (Nat.pos_of_dvd_of_pos dvd
    (Nat.lcm_pos (orderOf_pos_iff.mpr a) (orderOf_pos_iff.mpr b))), dvd⟩

end Arche.Lessons.Cosets.Statements.PeriodicOutsideCentre
