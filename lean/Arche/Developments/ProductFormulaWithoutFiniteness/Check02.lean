import Mathlib
import Arche.Lessons.Cosets.Poincare

set_option autoImplicit false

open Pointwise

namespace Arche.Developments.ProductFormulaWithoutFiniteness.Check02

/-!
Certificate for the check `dev.grp.cosets.product-formula.without-finiteness.check-02`.

For subgroups `H`, `K` of an arbitrary group `G` (no finiteness hypothesis anywhere), the map
`φ : H/(H ∩ K) → G/K`, `h(H ∩ K) ↦ hK`, is Mathlib-style
`Arche.Lessons.Cosets.Poincare.cosetsInsideFirstSubgroup H K`. We prove that it is well defined and
injective, that it is bijective exactly when `HK = G`, and that the existence of *some* bijection
between the two coset sets does not force `HK = G`, by the instance `H = 2ℤ`, `K = {0}` in `ℤ`.
Nothing is stated through `index`, `relIndex` or `Nat.card`, which are `0` for infinite sets.
-/

/-- Coset equality for any `h, h'` : `hK = h'K` iff `h⁻¹h' ∈ K`. -/
theorem coset_eq_iff {G : Type} [Group G] (K : Subgroup G) (h h' : G) :
    h • (K : Set G) = h' • (K : Set G) ↔ h⁻¹ * h' ∈ K := by
  constructor
  · intro e
    have : h' ∈ h • (K : Set G) := by
      rw [e]; exact ⟨1, K.one_mem, by simp⟩
    obtain ⟨k, hk, rfl⟩ := this
    simpa using hk
  · intro m
    ext x
    simp only [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul, SetLike.mem_coe]
    constructor
    · intro hx
      have := K.mul_mem (K.inv_mem m) hx
      simpa [mul_assoc] using this
    · intro hx
      have := K.mul_mem m hx
      simpa [mul_assoc] using this

/-- (A) Option 1: for `h, h' ∈ H`, `h(H ∩ K) = h'(H ∩ K) ↔ hK = h'K`. The direction `→` says the
rule `h(H ∩ K) ↦ hK` is well defined, the direction `←` says it is injective. -/
theorem well_defined_and_injective {G : Type} [Group G] (H K : Subgroup G) (h h' : G)
    (hh : h ∈ H) (hh' : h' ∈ H) :
    h • ((H ⊓ K : Subgroup G) : Set G) = h' • ((H ⊓ K : Subgroup G) : Set G) ↔
      h • (K : Set G) = h' • (K : Set G) := by
  rw [coset_eq_iff, coset_eq_iff]
  exact ⟨fun m => (Subgroup.mem_inf.mp m).2,
    fun m => Subgroup.mem_inf.mpr ⟨H.mul_mem (H.inv_mem hh) hh', m⟩⟩

/-- The map `φ` sends the class of `h : H` to the class of `(h : G)` in `G ⧸ K`. -/
theorem phi_apply {G : Type} [Group G] (H K : Subgroup G) (h : H) :
    Arche.Lessons.Cosets.Poincare.cosetsInsideFirstSubgroup H K
        (QuotientGroup.mk h : H ⧸ (H ⊓ K).subgroupOf H) =
      (QuotientGroup.mk (h : G) : G ⧸ K) := rfl

/-- `φ` is injective. -/
theorem phi_injective {G : Type} [Group G] (H K : Subgroup G) :
    Function.Injective (Arche.Lessons.Cosets.Poincare.cosetsInsideFirstSubgroup H K) :=
  (Arche.Lessons.Cosets.Poincare.cosetsInsideFirstSubgroup H K).injective

/-- (B) Option 2: `HK = G` implies `φ` is a bijection. -/
theorem bijective_of_product {G : Type} [Group G] (H K : Subgroup G)
    (e : (H : Set G) * (K : Set G) = Set.univ) :
    Function.Bijective (Arche.Lessons.Cosets.Poincare.cosetsInsideFirstSubgroup H K) :=
  ⟨phi_injective H K,
    (Arche.Lessons.Cosets.Poincare.cosetsInsideFirstSubgroupOntoIff H K).mpr e⟩

/-- (C) Option 3: if `φ` is a bijection then `HK = G`. -/
theorem product_of_bijective {G : Type} [Group G] (H K : Subgroup G)
    (b : Function.Bijective (Arche.Lessons.Cosets.Poincare.cosetsInsideFirstSubgroup H K)) :
    (H : Set G) * (K : Set G) = Set.univ :=
  (Arche.Lessons.Cosets.Poincare.cosetsInsideFirstSubgroupOntoIff H K).mp b.2

/-- The instance for (D): `H = 2ℤ`, `K = {0}` in `ℤ`. -/
def twoZ : AddSubgroup ℤ := AddSubgroup.zmultiples (2 : ℤ)

/-- In `ℤ`, `2ℤ ⊓ ⊥` pulled back to `2ℤ` is trivial. -/
theorem inf_bot_addSubgroupOf : (twoZ ⊓ (⊥ : AddSubgroup ℤ)).addSubgroupOf twoZ = ⊥ := by
  ext x
  simp

/-- `2ℤ ≃ ℤ` by `n ↦ 2n` (inverse of the halving map). -/
noncomputable def twoZEquiv : twoZ ≃ ℤ :=
  (Equiv.ofBijective (fun n : ℤ => (⟨2 * n, by
      simp only [twoZ]; exact Int.mem_zmultiples_iff.mpr ⟨n, by ring⟩⟩ : twoZ))
    ⟨by
      intro a b hab
      have := congrArg Subtype.val hab
      simp only at this
      omega,
     by
      rintro ⟨x, hx⟩
      obtain ⟨n, rfl⟩ := Int.mem_zmultiples_iff.mp hx
      exact ⟨n, Subtype.ext (by simp)⟩⟩).symm

/-- There is a bijection between `2ℤ/(2ℤ ∩ ⊥)` and `ℤ/⊥`. -/
theorem exists_equiv :
    Nonempty ((twoZ ⧸ (twoZ ⊓ (⊥ : AddSubgroup ℤ)).addSubgroupOf twoZ) ≃
      (ℤ ⧸ (⊥ : AddSubgroup ℤ))) := by
  refine ⟨?_⟩
  exact (QuotientAddGroup.quotientAddEquivOfEq inf_bot_addSubgroupOf).toEquiv.trans
    ((QuotientAddGroup.quotientBot (G := twoZ)).toEquiv.trans
      (twoZEquiv.trans (QuotientAddGroup.quotientBot (G := ℤ)).toEquiv.symm))

/-- `2ℤ + {0} ≠ ℤ`. -/
theorem sum_ne_univ : (twoZ : Set ℤ) + ((⊥ : AddSubgroup ℤ) : Set ℤ) ≠ Set.univ := by
  intro e
  have h1 : (1 : ℤ) ∈ (twoZ : Set ℤ) + ((⊥ : AddSubgroup ℤ) : Set ℤ) := by rw [e]; trivial
  obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_add.mp h1
  have hb0 : b = 0 := by simpa using hb
  subst hb0
  obtain ⟨n, hn⟩ := Int.mem_zmultiples_iff.mp ha
  omega

/-- For this instance, the map `h + (H ∩ K) ↦ h + K` is not onto: the class of `1` is missed. -/
theorem phi_not_surjective :
    ¬ ∀ q : ℤ ⧸ (⊥ : AddSubgroup ℤ), ∃ h : twoZ, ((h : ℤ) : ℤ ⧸ (⊥ : AddSubgroup ℤ)) = q := by
  intro H
  obtain ⟨h, hh⟩ := H ((1 : ℤ) : ℤ ⧸ (⊥ : AddSubgroup ℤ))
  have h1 : (h : ℤ) = 1 := by
    have := QuotientAddGroup.eq.mp hh
    simp only [AddSubgroup.mem_bot] at this
    omega
  obtain ⟨n, hn⟩ := Int.mem_zmultiples_iff.mp h.2
  omega

/-- Every group: `φ` is well defined and injective; `φ` is bijective iff `HK = G`.
In `ℤ` with `H = 2ℤ`, `K = {0}`: a bijection of the coset sets exists, `H + K ≠ ℤ`, and the map
`φ` is not onto. -/
theorem certificate :
    (∀ {G : Type} [Group G] (H K : Subgroup G) (h h' : G), h ∈ H → h' ∈ H →
      (h • ((H ⊓ K : Subgroup G) : Set G) = h' • ((H ⊓ K : Subgroup G) : Set G) ↔
        h • (K : Set G) = h' • (K : Set G))) ∧
    (∀ {G : Type} [Group G] (H K : Subgroup G) (h : H),
      Arche.Lessons.Cosets.Poincare.cosetsInsideFirstSubgroup H K
          (QuotientGroup.mk h : H ⧸ (H ⊓ K).subgroupOf H) =
        (QuotientGroup.mk (h : G) : G ⧸ K)) ∧
    (∀ {G : Type} [Group G] (H K : Subgroup G),
      Function.Injective (Arche.Lessons.Cosets.Poincare.cosetsInsideFirstSubgroup H K)) ∧
    (∀ {G : Type} [Group G] (H K : Subgroup G),
      (H : Set G) * (K : Set G) = Set.univ →
        Function.Bijective (Arche.Lessons.Cosets.Poincare.cosetsInsideFirstSubgroup H K)) ∧
    (∀ {G : Type} [Group G] (H K : Subgroup G),
      Function.Bijective (Arche.Lessons.Cosets.Poincare.cosetsInsideFirstSubgroup H K) →
        (H : Set G) * (K : Set G) = Set.univ) ∧
    (Nonempty ((twoZ ⧸ (twoZ ⊓ (⊥ : AddSubgroup ℤ)).addSubgroupOf twoZ) ≃
        (ℤ ⧸ (⊥ : AddSubgroup ℤ))) ∧
      (twoZ : Set ℤ) + ((⊥ : AddSubgroup ℤ) : Set ℤ) ≠ Set.univ) ∧
    (¬ ∀ q : ℤ ⧸ (⊥ : AddSubgroup ℤ), ∃ h : twoZ, ((h : ℤ) : ℤ ⧸ (⊥ : AddSubgroup ℤ)) = q) :=
  ⟨fun H K h h' hh hh' => well_defined_and_injective H K h h' hh hh',
   fun H K h => phi_apply H K h,
   fun H K => phi_injective H K,
   fun H K e => bijective_of_product H K e,
   fun H K b => product_of_bijective H K b,
   ⟨exists_equiv, sum_ne_univ⟩,
   phi_not_surjective⟩

end Arche.Developments.ProductFormulaWithoutFiniteness.Check02
