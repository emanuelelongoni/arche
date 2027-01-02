import Arche.Lessons.CertFour.AbFinite.Shared

set_option autoImplicit false

namespace Arche.Lessons.CertFour.AbFinite.LiftCosets

open Subgroup Monoid

universe u

/-- The order of a coset divides the order of each of its elements. -/
theorem coset_order_dvd {G : Type u} [CommGroup G] (N : Subgroup G) (c : G) :
    orderOf (c : G ⧸ N) ∣ orderOf c := by
  apply orderOf_dvd_of_pow_eq_one
  rw [← QuotientGroup.mk_pow, pow_orderOf_eq_one, QuotientGroup.mk_one]

/-- grp.abelian.lift-cosets-mod-exponent-element.proof-correct-by-a-power-of-u. -/
theorem lift_coset {G : Type u} [CommGroup G] [Finite G] (u : G) (hu : orderOf u = exponent G)
    (b : G) (n : ℕ) (hn : orderOf (b : G ⧸ zpowers u) = n) :
    n ∣ exponent G ∧ ∃ c : G, (c : G ⧸ zpowers u) = b ∧ orderOf c = n := by
  have hbE : b ^ exponent G = 1 := pow_exponent_eq_one b
  have nE : n ∣ exponent G :=
    (hn ▸ coset_order_dvd (zpowers u) b).trans (orderOf_dvd_of_pow_eq_one hbE)
  refine ⟨nE, ?_⟩
  have Epos : 0 < exponent G := hu ▸ orderOf_pos u
  have npos : 0 < n := Nat.pos_of_dvd_of_pos nE Epos
  -- `b ^ n = u ^ k`
  have mem : b ^ n ∈ zpowers u := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, ← hn, pow_orderOf_eq_one]
  obtain ⟨k, hk⟩ := mem_zpowers_iff.mp mem
  obtain ⟨q, hq⟩ := nE
  have qpos : 0 < q := Nat.pos_of_ne_zero fun h => by simp [h] at hq; omega
  -- raise both sides to the power `E / n = q`
  have raised : u ^ (k * q) = 1 := by
    rw [zpow_mul, hk, zpow_natCast, ← pow_mul, ← hq, hbE]
  have dvd : ((n * q : ℕ) : ℤ) ∣ k * q := by
    rw [← hq, ← hu]; exact orderOf_dvd_iff_zpow_eq_one.mpr raised
  have nk : (n : ℤ) ∣ k := by
    rw [Nat.cast_mul] at dvd
    exact Int.dvd_of_mul_dvd_mul_right (by exact_mod_cast qpos.ne') dvd
  obtain ⟨t, ht⟩ := nk
  have same : ((b * u ^ (-t) : G) : G ⧸ zpowers u) = b := by
    rw [QuotientGroup.eq]
    exact ⟨t, by simp⟩
  refine ⟨b * u ^ (-t), same, Nat.dvd_antisymm ?_ ?_⟩
  · apply orderOf_dvd_of_pow_eq_one
    rw [mul_pow, ← hk, ← zpow_natCast (u ^ (-t)), ← zpow_mul, ← zpow_add, ht]
    simp [mul_comm]
  · rw [← hn, ← same]
    exact coset_order_dvd _ _

end Arche.Lessons.CertFour.AbFinite.LiftCosets
