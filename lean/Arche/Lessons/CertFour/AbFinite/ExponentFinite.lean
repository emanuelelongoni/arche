import Arche.Lessons.CertFour.AbFinite.InvariantFactors

set_option autoImplicit false

namespace Arche.Lessons.CertFour.AbFinite.ExponentFinite

open Shared Monoid InvariantFactors

universe u

/-- grp.abelian.exponent.proof-from-invariant-factors. -/
theorem from_invariant_factors (G : Type u) [CommGroup G] [Finite G] :
    ∃ m, IsLargestOrder G m ∧ (∀ g : G, orderOf g ∣ m) ∧ m = exponent G ∧
      ∃ g : G, orderOf g = exponent G := by
  classical
  obtain ⟨r, d, h1, chain, ⟨e⟩⟩ := exists_chain G
  -- a common multiple `D` of the orders that is itself the order of some `z`
  obtain ⟨D, Dpos, kills, z, oz⟩ : ∃ D, 0 < D ∧ (∀ g : G, g ^ D = 1) ∧ ∃ z : G, orderOf z = D := by
    cases r with
    | zero =>
      -- `G` is trivial
      have : Subsingleton G := e.toEquiv.subsingleton
      exact ⟨1, one_pos, fun g => Subsingleton.elim _ _, 1, orderOf_one⟩
    | succ s =>
      -- the last invariant factor `d_r`
      have pos : 0 < d (Fin.last s) := Nat.lt_of_lt_of_le one_pos (h1 _).le
      have killed_factor (i : Fin (s + 1)) (x : C (d i)) : x ^ d i = 1 := by
        apply Multiplicative.toAdd.injective
        rw [toAdd_pow, toAdd_one, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
      refine ⟨d (Fin.last s), pos, fun g => e.injective ?_,
        e.symm (Pi.mulSingle (Fin.last s) (Multiplicative.ofAdd 1)), ?_⟩
      · rw [map_pow, map_one]
        funext i
        obtain ⟨q, hq⟩ := chain i (Fin.last s) (Fin.le_last i)
        rw [Pi.pow_apply, hq, pow_mul, killed_factor, one_pow, Pi.one_apply]
      · rw [e.symm.orderOf_eq, orderOf_piMulSingle, orderOf_ofAdd_eq_addOrderOf,
          ZMod.addOrderOf_one]
  have ord (g : G) : orderOf g ∣ D := orderOf_dvd_of_pow_eq_one (kills g)
  have exp : D = exponent G := by
    refine le_antisymm ?_ (exponent_min' D Dpos kills)
    rw [← oz]
    exact orderOf_le_of_pow_eq_one (ExponentExists.exponent_pos ⟨D, Dpos, kills⟩)
      (pow_exponent_eq_one z)
  refine ⟨D, ⟨fun g => isOfFinOrder_of_finite g, ⟨z, oz⟩, ?_⟩, ord, exp, z, oz.trans exp⟩
  rintro _ ⟨g, rfl⟩
  exact Nat.le_of_dvd Dpos (ord g)

end Arche.Lessons.CertFour.AbFinite.ExponentFinite
