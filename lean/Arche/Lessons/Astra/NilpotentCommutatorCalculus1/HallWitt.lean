import Arche.Lessons.Astra.NilpotentCommutatorCalculus1.Shared

namespace Arche.Lessons.Astra.NilpotentCommutatorCalculus1.HallWitt
open Subgroup
open scoped commutatorElement
variable {G : Type*} [Group G]

-- The lesson uses [x,y] = x⁻¹ y⁻¹ x y. Mathlib uses x y x⁻¹ y⁻¹.
-- Inverting both inputs gives the lesson's bracket, with the same subgroup
-- generators since inversion permutes the elements of each subgroup.
private def br (x y : G) : G := ⁅x⁻¹,y⁻¹⁆

private lemma br_mem {A B : Subgroup G} {x y : G} (hx : x ∈ A) (hy : y ∈ B) :
    br x y ∈ ⁅A,B⁆ :=
  commutator_mem_commutator (A.inv_mem hx) (B.inv_mem hy)

private lemma identity (x y z : G) :
    (y⁻¹ * br (br x y⁻¹) z * y) * (z⁻¹ * br (br y z⁻¹) x * z) *
      (x⁻¹ * br (br z x⁻¹) y * x) = 1 := by
  simp [br,commutatorElement_def,mul_assoc]

theorem trivialCase (H K L : Subgroup G) (h : ⁅⁅H,K⁆,L⁆ = ⊥) (k : ⁅⁅K,L⁆,H⁆ = ⊥) :
    ⁅⁅L,H⁆,K⁆ = ⊥ := by
  have third (x : G) (hx : x ∈ H) (y : G) (hy : y ∈ K) (z : G) (hz : z ∈ L) :
      br (br z x⁻¹) y = 1 := by
    have a := br_mem (br_mem hx (K.inv_mem hy)) hz
    have b := br_mem (br_mem hy (L.inv_mem hz)) hx
    rw [h,mem_bot] at a
    rw [k,mem_bot] at b
    have hw := identity x y z
    rw [a,b] at hw
    simp only [mul_one,inv_mul_cancel,one_mul] at hw
    rw [mul_assoc,inv_mul_eq_one] at hw
    exact mul_right_cancel (hw.symm.trans (one_mul x).symm)
  rw [commutator_eq_bot_iff_le_centralizer,commutator_le]
  intro z hz x hx
  rw [mem_centralizer_iff_commutator_eq_one]
  intro y hy
  have e := third x hx y hy z⁻¹ (L.inv_mem hz)
  rw [br,br,inv_inv] at e
  rw [commutatorElement_eq_one_iff_mul_comm] at e ⊢
  simpa using congrArg Inv.inv e

theorem certificate (A : Type*) [Group A] : Arche.Lessons.Astra.NilpotentCommutatorCalculus1.Shared.Claim A :=
  Arche.Lessons.Astra.NilpotentCommutatorCalculus1.Shared.conclude (@trivialCase) A

end Arche.Lessons.Astra.NilpotentCommutatorCalculus1.HallWitt

