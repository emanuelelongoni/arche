import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.QuotientGroup.Basic

namespace Arche.Lessons.Permutations.CayleyRight
open MulAction
variable {G : Type*} [Group G]

theorem certificate (G : Type*) [Group G] :
    ∃ R L : G →* Equiv.Perm G, (∀ g x, R g x = x*g⁻¹) ∧ Function.Injective R ∧
      Nonempty (G ≃* R.range) ∧
      (∀ n : ℕ, Nat.card G = n → n ≠ 0 →
        ∃ H : Subgroup (Equiv.Perm (Fin n)), Nonempty (G ≃* H)) ∧
      (∀ g x, L g x = g*x) ∧ Function.Injective L ∧ Nonempty (G ≃* L.range) := by
  let R : G →* Equiv.Perm G := {
    toFun g := { -- s1
      toFun := (· * g⁻¹)
      invFun := (· * g)
      left_inv := fun x => inv_mul_cancel_right x g
      right_inv := fun x => mul_inv_cancel_right x g }
    map_one' := Equiv.ext fun x => by change x * (1 : G)⁻¹ = x; simp
    map_mul' := fun g h => Equiv.ext fun x => by -- s2
      change x * (g*h)⁻¹ = x*h⁻¹*g⁻¹
      rw [mul_inv_rev, mul_assoc] }
  have s3 : Function.Injective R := by
    intro g h e
    have h1 : (1 : G)*g⁻¹ = 1*h⁻¹ := DFunLike.congr_fun e 1
    simpa using h1
  have s4 (n : ℕ) (h : Nat.card G = n) (hn : n ≠ 0) :
      ∃ H : Subgroup (Equiv.Perm (Fin n)), Nonempty (G ≃* H) := by
    have : Finite G := Nat.finite_of_card_ne_zero (h.trans_ne hn)
    let := Fintype.ofFinite G
    let e := (Fintype.equivFinOfCardEq (show Fintype.card G = n by simpa using h)).permCongrHom
    exact ⟨(e.toMonoidHom.comp R).range, ⟨MonoidHom.ofInjective (e.injective.comp s3)⟩⟩
  let i := (Equiv.inv G).permCongrHom
  let L := i.toMonoidHom.comp R
  have s5 : Function.Injective L := i.injective.comp s3
  refine ⟨R,L,fun _ _ => rfl,s3,⟨MonoidHom.ofInjective s3⟩,s4,?_,s5,⟨MonoidHom.ofInjective s5⟩⟩
  intro g x
  change (x⁻¹*g⁻¹)⁻¹ = g*x
  simp

end Arche.Lessons.Permutations.CayleyRight
