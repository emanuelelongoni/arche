import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevModSequencesShortFiveNotYetRight1.Scalar

lemma count (n : ℕ) [NeZero n] (a : ZMod n) :
    Nat.card {x : ZMod n // a*x = 0} = Nat.gcd a.val n := by
  let f : ZMod n →+ ZMod n := {
    toFun := fun x => a*x
    map_add' := mul_add a
    map_zero' := mul_zero a }
  have range_eq : f.range = AddSubgroup.zmultiples a := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      apply AddSubgroup.mem_zmultiples_iff.mpr
      exact ⟨x.val, by rw [natCast_zsmul, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm]; rfl⟩
    · exact AddSubgroup.zmultiples_le.mpr ⟨1, mul_one a⟩
  have ho := ZMod.addOrderOf_coe a.val (NeZero.ne n)
  rw [ZMod.natCast_zmod_val, Nat.gcd_comm] at ho
  have h := AddSubgroup.card_ker_mul_card_range f
  rw [range_eq, Nat.card_zmultiples, Nat.card_eq_fintype_card (α := ZMod n), ZMod.card] at h
  change Nat.card f.ker = _
  apply Nat.eq_of_mul_eq_mul_right (addOrderOf_pos a)
  rw [h, ho, Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]

end Arche.Lessons.Astra.ClaimsDevModSequencesShortFiveNotYetRight1.Scalar
