import Arche.Lessons.Astra.AbelianNotSumsOfCyclics1.Torsion

namespace Arche.Lessons.Astra.AbelianNotSumsOfCyclics2.Quotient

open Arche.Lessons.Astra.AbelianNotSumsOfCyclics1.Torsion

theorem quotient :
    (∀ x : P ⧸ T, ∀ n : ℕ, 0 < n → n • x = 0 → x = 0) ∧
    Nontrivial (P ⧸ T) ∧ ∀ x : P ⧸ T, ∀ n : ℕ, 0 < n → ∃ y : P ⧸ T, n • y = x := by
  refine ⟨fun x n hn h => nsmul_right_injective hn.ne' (h.trans (smul_zero n).symm), ?_, ?_⟩
  · let u : P := fun _ => 1
    refine ⟨⟨QuotientAddGroup.mk' T u, 0, fun h => ?_⟩⟩
    obtain ⟨p,hp⟩ := ((finite_support u).mp ((QuotientAddGroup.eq_zero_iff u).mp h)).exists_notMem
    have : Fact p.val.Prime := ⟨p.property⟩
    exact hp (one_ne_zero : (1 : ZMod p.val) ≠ 0)
  · intro z n hn
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective T z
    let y : P := fun p => (n : ZMod p.val)⁻¹ * x p
    refine ⟨QuotientAddGroup.mk' T y, ?_⟩
    symm
    rw [← map_nsmul, ← sub_eq_zero, ← map_sub]
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    apply (finite_support _).mpr
    refine ((Set.finite_Iic n).preimage
      (Function.Injective.injOn (Subtype.val_injective (p := Nat.Prime)))).subset ?_
    intro p hp
    change Nat.Primes at p
    have : Fact p.val.Prime := ⟨p.property⟩
    apply Nat.le_of_dvd hn
    by_contra h
    have hne : (n : ZMod p.val) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp h
    apply hp
    change x p - n • y p = 0
    rw [nsmul_eq_mul, sub_eq_zero]
    exact (mul_inv_cancel_left₀ hne (x p)).symm

end Arche.Lessons.Astra.AbelianNotSumsOfCyclics2.Quotient
