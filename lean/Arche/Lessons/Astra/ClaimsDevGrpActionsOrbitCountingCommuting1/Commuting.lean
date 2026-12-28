import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevGrpActionsOrbitCountingCommuting1.Commuting

open Subgroup

private lemma det : ∀ a b : ZMod 2 × ZMod 2,
    a.1 * b.2 - a.2 * b.1 = 0 ↔ a = 0 ∨ b = 0 ∨ a = b := by decide

theorem m1 (G : Type*) [Group G] (h : (center G).index = 4) :
    ∃ e : (G ⧸ center G) ≃* Multiplicative (ZMod 2 × ZMod 2), ∀ x y : G,
      let a := (e (QuotientGroup.mk x)).toAdd
      let b := (e (QuotientGroup.mk y)).toAdd
      x * y = y * x ↔ a.1 * b.2 - a.2 * b.1 = 0 := by
  have hc : Nat.card (G ⧸ center G) = 4 := h
  have : IsKleinFour (G ⧸ center G) := by
    refine ⟨hc, (not_isCyclic_iff_exponent_eq_prime Nat.prime_two hc).mp ?_⟩
    intro cyc
    rw [center_eq_top_iff.mpr (isMulCommutative_of_isCyclic_quotient_center_self G),
      index_top] at h
    contradiction
  obtain ⟨e⟩ := IsKleinFour.nonempty_mulEquiv (G₁ := G ⧸ center G)
    (G₂ := Multiplicative (ZMod 2 × ZMod 2))
  refine ⟨e, fun x y => ?_⟩
  let q := QuotientGroup.mk' (center G)
  have lift (a b : G) (he : q a = q b) (ha : Commute x a) : Commute x b := by
    have hz : a⁻¹ * b ∈ center G := QuotientGroup.eq.mp he
    have hh : Commute x (a⁻¹ * b) := mem_center_iff.mp hz x
    simpa using ha.mul_right hh
  dsimp only
  rw [det]
  change Commute x y ↔ e (q x) = 1 ∨ e (q y) = 1 ∨ e (q x) = e (q y)
  simp only [map_eq_one_iff e e.injective, e.injective.eq_iff]
  constructor
  · intro hxy
    by_contra! hn
    apply hn.1
    apply (QuotientGroup.eq_one_iff x).mpr
    apply mem_center_iff.mpr
    intro z
    suffices Commute x z from this.symm.eq
    by_cases hz : q z = 1
    · exact lift 1 z ((map_one q).trans hz.symm) (Commute.one_right _)
    by_cases hx : q z = q x
    · exact lift x z hx.symm (Commute.refl _)
    by_cases hy : q z = q y
    · exact lift y z hy.symm hxy
    apply lift (x * y) z _ ((Commute.refl x).mul_right hxy)
    rw [map_mul]
    exact (IsKleinFour.eq_mul_of_ne_all hn.1 hn.2.1 hn.2.2 hz hx hy).symm
  · rintro (hx | hy | he)
    · exact (mem_center_iff.mp ((QuotientGroup.eq_one_iff x).mp hx) y).symm
    · exact mem_center_iff.mp ((QuotientGroup.eq_one_iff y).mp hy) x
    · exact lift x y he (Commute.refl _)

end Arche.Lessons.Astra.ClaimsDevGrpActionsOrbitCountingCommuting1.Commuting
