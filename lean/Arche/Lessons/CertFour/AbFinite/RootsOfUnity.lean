import Arche.Lessons.CertFour.AbFinite.Shared

set_option autoImplicit false

namespace Arche.Lessons.CertFour.AbFinite.RootsOfUnity

open Subgroup Shared

/-- `(R)`: the group of `n`-th roots of unity in `ℂ` is cyclic of order `n`. -/
theorem fact_R (n : ℕ) (hn : 0 < n) :
    Nat.card (rootsOfUnity n ℂ) = n ∧ ∃ ζ : ℂˣ, orderOf ζ = n := by
  have : NeZero n := ⟨hn.ne'⟩
  have card : Nat.card (rootsOfUnity n ℂ) = n := Complex.card_rootsOfUnity n
  obtain ⟨ζ, hζ⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := rootsOfUnity n ℂ)
  exact ⟨card, ζ, by rw [Subgroup.orderOf_coe, hζ, card]⟩

/-- grp.abelian.roots-of-roots-of-unity.proof-power-map-on-roots. -/
theorem roots_of_roots (m k : ℕ) (hm : 0 < m) (hk : 0 < k) (z : ℂˣ)
    (hz : z ∈ rootsOfUnity m ℂ) :
    {w : ℂˣ | w ^ k = z}.ncard = k ∧ ∀ w : ℂˣ, w ^ k = z → w ∈ rootsOfUnity (m * k) ℂ := by
  obtain ⟨_, ζ, oζ⟩ := fact_R (m * k) (Nat.mul_pos hm hk)
  -- `ζ ^ k` has order `m`, so it generates `μ_m`
  have ok : orderOf (ζ ^ k) = m := by
    rw [orderOf_pow_of_dvd hk.ne' (by rw [oζ]; exact Dvd.intro_left _ rfl), oζ,
      Nat.mul_div_cancel _ hk]
  have cm := (fact_R m hm).1
  have : Finite (rootsOfUnity m ℂ) := Nat.finite_of_card_ne_zero (by rw [cm]; exact hm.ne')
  have gen : zpowers (ζ ^ k) = rootsOfUnity m ℂ := by
    refine eq_of_le_of_card_ge (zpowers_le.mpr ?_) (by rw [cm, card_zpowers_eq ok])
    rw [mem_rootsOfUnity, ← ok, pow_orderOf_eq_one]
  obtain ⟨t, ht⟩ := mem_zpowers_iff.mp (gen ▸ hz : z ∈ zpowers (ζ ^ k))
  let w₀ := ζ ^ t
  have hw₀ : w₀ ^ k = z := by
    rw [← ht, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
  -- the solutions are `w₀ u` with `u ∈ μ_k`
  have sol : {w : ℂˣ | w ^ k = z} = (fun u => w₀ * u) '' (rootsOfUnity k ℂ : Set ℂˣ) := by
    ext w
    constructor
    · intro hw
      refine ⟨w * w₀⁻¹, ?_, by simp⟩
      change (w * w₀⁻¹) ^ k = 1
      rw [mul_pow, inv_pow, hw₀, show w ^ k = z from hw, mul_inv_cancel]
    · rintro ⟨u, hu, rfl⟩
      change (w₀ * u) ^ k = z
      rw [mul_pow, hw₀, show u ^ k = 1 from hu, mul_one]
  refine ⟨?_, fun w hw => ?_⟩
  · rw [sol, Set.ncard_image_of_injective _ (mul_right_injective w₀)]
    exact (fact_R k hk).1
  · rw [mem_rootsOfUnity, mul_comm, pow_mul, hw]
    exact hz

end Arche.Lessons.CertFour.AbFinite.RootsOfUnity
