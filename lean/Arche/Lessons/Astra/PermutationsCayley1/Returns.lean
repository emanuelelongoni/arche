import Arche.Lessons.CertFour.PermCycles.Regular

namespace Arche.Lessons.Astra.PermutationsCayley1.Returns
open Arche.Lessons.CertFour.PermCycles.Regular
open Function Equiv

private lemma length_of_returns {X : Type*} [Finite X] (σ : Perm X) (x : X) (m : ℕ)
    (ret : ∀ k : ℕ, (σ ^ k) x = x ↔ m ∣ k) :
    Nat.card {y : X // σ.SameCycle x y} = m := by
  classical
  let _ := Fintype.ofFinite X
  have cycle : {y : X | σ.SameCycle x y} = MulAction.orbit (Subgroup.zpowers σ) x := by
    ext y
    constructor
    · rintro ⟨k,rfl⟩
      exact ⟨⟨_,k,rfl⟩, rfl⟩
    · rintro ⟨⟨_,k,rfl⟩,rfl⟩
      exact ⟨k,rfl⟩
  have period (k : ℕ) : minimalPeriod σ x ∣ k ↔ m ∣ k := by
    rw [← isPeriodicPt_iff_minimalPeriod_dvd, ← ret, Perm.coe_pow]
    rfl
  change Nat.card ↥{y : X | σ.SameCycle x y} = _
  rw [cycle, Nat.card_eq_fintype_card, ← MulAction.minimalPeriod_eq_card]
  exact Nat.dvd_antisymm ((period m).mpr dvd_rfl) ((period _).mp dvd_rfl)

theorem sizes {G : Type*} [Group G] [Finite G] (g x : G) :
    Nat.card {y : G // (lam G g).SameCycle x y} = orderOf g ∧
    Nat.card {y : G // (rho G g).SameCycle x y} = orderOf g := by
  constructor
  · apply length_of_returns
    intro k
    rw [← map_pow, lam_apply, mul_eq_right, orderOf_dvd_iff_pow_eq_one]
  · apply length_of_returns
    intro k
    rw [← map_pow, rho_apply, mul_eq_left, inv_eq_one, orderOf_dvd_iff_pow_eq_one]

end Arche.Lessons.Astra.PermutationsCayley1.Returns
