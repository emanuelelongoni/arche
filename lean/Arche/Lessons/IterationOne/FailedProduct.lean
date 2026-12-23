import Mathlib
import Arche.Lessons.IterationOne.Reduction
namespace Arche.Lessons.IterationOne.FailedProduct
open Reduction
local notation "T" => theta 2 4

/-- x.grp.products.crt.10.solution -/
theorem failure :
    (∀ k : ℤ, T k = (↑k,↑k)) ∧
    ((2 : ℤ) ∣ 4 ∧ (4 : ℤ) ∣ 4 ∧ ¬(8 : ℤ) ∣ 4 ∧ Nat.lcm 2 4 = 4) ∧
    T 4 = 0 ∧ (∀ x, T x = 0 ↔ x = 0 ∨ x = 4) ∧
    ((theta 2 4).ker = ⊥ → Function.Injective T) ∧
    (Function.Injective T → Function.Bijective T) ∧
    addOrderOf (1 : ZMod 8) = 8 ∧
    (∀ y : ZMod 2 × ZMod 4, addOrderOf y ∣ 4) ∧
    IsEmpty (ZMod 8 ≃+ ZMod 2 × ZMod 4) := by
  have K : ∀ x, T x = 0 ↔ x = 0 ∨ x = 4 := by
    intro x
    obtain ⟨k,rfl⟩ := ZMod.intCast_surjective x
    rw [reduce, Prod.ext_iff]
    change ((k : ZMod 2) = 0 ∧ (k : ZMod 4) = 0) ↔ _
    rw [show (4 : ZMod (2*4)) = ((4 : ℤ) : ZMod (2*4)) by norm_num,
      ZMod.intCast_eq_intCast_iff]
    simp only [ZMod.intCast_zmod_eq_zero_iff_dvd, Int.modEq_iff_dvd]
    norm_num
    omega
  have O : addOrderOf (1 : ZMod 8) = 8 := by simp
  have P : ∀ y : ZMod 2 × ZMod 4, addOrderOf y ∣ 4 := by
    intro y
    rw [addOrderOf_dvd_iff_nsmul_eq_zero]
    exact (by decide : ∀ z : ZMod 2 × ZMod 4, 4 • z = 0) y
  refine ⟨reduce 2 4, by decide, (K 4).mpr (.inr rfl), K,
    fun h => ((injective_iff_map_eq_zero T).mpr (fun x hx => by have : x ∈ (theta 2 4).ker := hx; rwa [h, AddSubgroup.mem_bot] at this)), fun h =>
      (Nat.bijective_iff_injective_and_card _).mpr ⟨h, by
        rw [Nat.card_prod, Nat.card_zmod, Nat.card_zmod, Nat.card_zmod]⟩, O, P, ⟨?_⟩⟩
  intro e
  have h := P (e 1)
  rw [e.addOrderOf_eq, O] at h
  norm_num at h
end Arche.Lessons.IterationOne.FailedProduct
