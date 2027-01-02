import Arche.Lessons.Products.OrderPQ

namespace Arche.Lessons.Astra.FreeWordsAndRelations1.Semi

open Arche.Lessons.Products.OrderPQ SemidirectProduct
open scoped SemidirectProduct

noncomputable section

private def coord (m : ℕ) [NeZero m] : Fin m ≃ Multiplicative (ZMod m) where
  toFun i := Multiplicative.ofAdd (1 : ZMod m) ^ i.val
  invFun x := ⟨x.toAdd.val, x.toAdd.val_lt⟩
  left_inv i := by
    apply Fin.ext
    change (i.val • (1 : ZMod m)).val = i.val
    rw [nsmul_one, ZMod.val_natCast_of_lt i.isLt]
  right_inv x := by
    change Multiplicative.ofAdd (x.toAdd.val • (1 : ZMod m)) = x
    rw [nsmul_one, ZMod.natCast_zmod_val]
    rfl

theorem construction (m n : ℕ) [NeZero m] [NeZero n] (t : ℤ) (h : (t : ZMod m) ^ n = 1) :
    ∃ (G : Type) (_ : Group G) (a b : G), a ^ m = 1 ∧ b ^ n = 1 ∧ b * a * b⁻¹ = a ^ t ∧
      Function.Bijective (fun z : Fin m × Fin n => a ^ z.1.val * b ^ z.2.val) := by
  have inv : (t : ZMod m) * (t : ZMod m) ^ (n - 1) = 1 := by
    rw [← pow_succ', Nat.sub_add_cancel (NeZero.pos n), h]
  let u : (ZMod m)ˣ := ⟨t, (t : ZMod m) ^ (n - 1), inv, (mul_comm _ _).trans inv⟩
  have hu : orderOf u ∣ n := orderOf_dvd_iff_pow_eq_one.mpr (Units.ext (by rw [Units.val_pow_eq_pow_val]; exact h))
  let φ := multiplierAction u hu
  let c := Multiplicative.ofAdd (1 : ZMod m)
  let d := Multiplicative.ofAdd (1 : ZMod n)
  refine ⟨Multiplicative (ZMod m) ⋊[φ] Multiplicative (ZMod n), inferInstance,
    inl c, inr d, ?_, ?_, ?_, ?_⟩
  · rw [← map_pow, orderOf_dvd_iff_pow_eq_one.mp (show orderOf c = m from ZMod.addOrderOf_one m).dvd, map_one]
  · rw [← map_pow, orderOf_dvd_iff_pow_eq_one.mp (show orderOf d = n from ZMod.addOrderOf_one n).dvd, map_one]
  · rw [← map_inv, ← inl_aut, ← map_zpow]
    congr 1
    unfold φ d
    rw [multiplierAction_generator]
    change Multiplicative.ofAdd ((t : ZMod m) * 1) = Multiplicative.ofAdd (t • (1 : ZMod m))
    rw [mul_one, zsmul_one]
  · let e := ((coord m).prodCongr (coord n)).trans (equivProd (φ := φ)).symm
    have eq : (fun z : Fin m × Fin n => (inl c ^ z.1.val * inr d ^ z.2.val :
        Multiplicative (ZMod m) ⋊[φ] Multiplicative (ZMod n))) = e := by
      funext z
      rw [← map_pow (inl (φ := φ)), ← map_pow (inr (φ := φ)), ← mk_eq_inl_mul_inr]
      rfl
    rw [eq]
    exact e.bijective


end
end Arche.Lessons.Astra.FreeWordsAndRelations1.Semi
