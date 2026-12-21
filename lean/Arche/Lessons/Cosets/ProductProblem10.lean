import Mathlib

set_option autoImplicit false

open scoped Pointwise

namespace Arche.Lessons.Cosets.ProductProblem10

/-!
Certificate for `x.grp.cosets.product-of-subgroups.10.solution`.

Part (a) is proved as in the prose: a trivial intersection forces `h'⁻¹h = k'k⁻¹ = e`, and a
non-trivial `x` in the intersection gives the two factorisations `e·e` and `x·x⁻¹` of `e`.
Part (b) reads unique factorisation as injectivity of the onto map `(h, k) ↦ hk`, and compares sizes.
-/

/-- Every element of `HK` has exactly one factorisation `hk`. -/
def UniqueFactorisation {G : Type} [Group G] (H K : Subgroup G) : Prop :=
  ∀ g ∈ (H : Set G) * (K : Set G), ∃! p : H × K, (p.1 : G) * p.2 = g

/-- Part (a): unique factorisation holds exactly when `H ⊓ K = ⊥`. -/
theorem partA (G : Type) [Group G] (H K : Subgroup G) :
    UniqueFactorisation H K ↔ H ⊓ K = ⊥ := by
  constructor
  · intro hU
    rw [eq_bot_iff]
    intro x hx
    rw [Subgroup.mem_bot]
    have he : (1 : G) ∈ (H : Set G) * (K : Set G) :=
      Set.mem_mul.2 ⟨1, H.one_mem, 1, K.one_mem, by simp⟩
    obtain ⟨p, _, hp⟩ := hU 1 he
    have h1 := hp (1, 1) (by simp)
    have h2 := hp (⟨x, hx.1⟩, ⟨x⁻¹, K.inv_mem hx.2⟩) (by simp)
    have := congrArg (fun q : H × K => (q.1 : G)) (h2.trans h1.symm)
    simpa using this
  · intro hI g hg
    obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_mul.1 hg
    refine ⟨(⟨a, ha⟩, ⟨b, hb⟩), hab, ?_⟩
    rintro ⟨⟨h, hh⟩, ⟨k, hk⟩⟩ hq
    simp only at hq
    have hmem : a⁻¹ * h ∈ H ⊓ K := by
      have e : a⁻¹ * h = b * k⁻¹ := by
        have : a * b = h * k := hab.trans hq.symm
        calc a⁻¹ * h = a⁻¹ * (h * k) * k⁻¹ := by group
          _ = a⁻¹ * (a * b) * k⁻¹ := by rw [this]
          _ = b * k⁻¹ := by group
      exact ⟨H.mul_mem (H.inv_mem ha) hh, e ▸ K.mul_mem hb (K.inv_mem hk)⟩
    rw [hI, Subgroup.mem_bot] at hmem
    have hha : h = a := by
      have := mul_eq_one_iff_eq_inv.1 hmem
      simpa using this.symm
    subst hha
    have : h * b = h * k := hab.trans hq.symm
    have := mul_left_cancel this
    subst this
    rfl

/-- Part (b): for finite `H`, `K`, unique factorisation holds exactly when
`|HK| = |H| · |K|`. -/
theorem partB (G : Type) [Group G] (H K : Subgroup G) [Finite H] [Finite K] :
    UniqueFactorisation H K ↔
      ((H : Set G) * (K : Set G)).ncard = Nat.card H * Nat.card K := by
  let f : H × K → G := fun p => (p.1 : G) * p.2
  have hrange : Set.range f = (H : Set G) * (K : Set G) := by
    ext g
    simp only [Set.mem_range, Set.mem_mul, f]
    constructor
    · rintro ⟨p, hp⟩; exact ⟨p.1, p.1.2, p.2, p.2.2, hp⟩
    · rintro ⟨a, ha, b, hb, hab⟩; exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), hab⟩
  have hU : UniqueFactorisation H K ↔ Function.Injective f := by
    constructor
    · intro hU p q hpq
      have hg : f p ∈ (H : Set G) * (K : Set G) := hrange ▸ ⟨p, rfl⟩
      obtain ⟨r, _, hr⟩ := hU _ hg
      exact (hr p rfl).trans (hr q hpq.symm).symm
    · intro hinj g hg
      obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_mul.1 hg
      exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), hab, fun q hq => hinj (hq.trans hab.symm)⟩
  have hcard : ((H : Set G) * (K : Set G)).ncard = Nat.card (Set.range f) := by
    rw [← hrange]; rfl
  have hsurj : Function.Surjective (Set.rangeFactorization f) := fun y => by obtain ⟨x, hx⟩ := y.2; exact ⟨x, Subtype.ext hx⟩
  rw [hU, hcard, ← Nat.card_prod]
  constructor
  · intro hinj
    exact (Nat.card_congr (Equiv.ofInjective f hinj)).symm
  · intro hc
    have hfin : Finite (H × K) := inferInstance
    have hb : Function.Bijective (Set.rangeFactorization f) :=
      hsurj.bijective_of_nat_card_le (by omega)
    intro p q hpq
    exact hb.1 (Subtype.ext hpq)

/-- The solution of exercise 10: (a) for every group, unique factorisation iff trivial
intersection; (b) for finite subgroups, unique factorisation iff `|HK| = |H||K|`. -/
theorem solution :
    (∀ (G : Type) [Group G] (H K : Subgroup G),
      UniqueFactorisation H K ↔ H ⊓ K = ⊥) ∧
    (∀ (G : Type) [Group G] (H K : Subgroup G) [Finite H] [Finite K],
      UniqueFactorisation H K ↔
        ((H : Set G) * (K : Set G)).ncard = Nat.card H * Nat.card K) :=
  ⟨partA, partB⟩

end Arche.Lessons.Cosets.ProductProblem10
