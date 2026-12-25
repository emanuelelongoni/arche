import Arche.Lessons.First.W7Symmetry.Product
import Mathlib.FieldTheory.Galois.Basic

set_option autoImplicit false

namespace Arche.Developments.WhatIsLeft.Claim5

/-!
Certificate for the claim `m5` of `dev.fld.symmetry.larger-base.what-is-left`, stated in the problem
"One statement behind two", (c).

The fields `L₁` and `L₂` lie between `K` and `Ω`, `L₁ ⊔ L₂` is `L₁L₂` and `L₁ ⊓ L₂` is `D`. `IsGal`
is the definition of the atom `fld.galois.group`: only the elements of `K` are fixed by all
automorphisms. A coset `gM` is the set `g • (M : Set G)`, and `MN` is the set of all products.
-/

open IntermediateField Arche.Lessons.First.W7Symmetry
open Arche.Lessons.First.W7Symmetry.Torsor (IsGal gal_iff)
open scoped Pointwise

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]

/-- The automorphisms of `A` over `K` that fix the elements of `A` that lie in `F`. -/
def fixing (A F : IntermediateField K Ω) : Subgroup (A ≃ₐ[K] A) where
  carrier := {σ | ∀ x : A, (x : Ω) ∈ F → σ x = x}
  one_mem' _ _ := rfl
  mul_mem' {σ τ} hσ hτ x hx := by
    change σ (τ x) = x
    rw [hτ x hx, hσ x hx]
  inv_mem' {σ} hσ x hx := by
    change σ.symm x = x
    rw [AlgEquiv.symm_apply_eq, hσ x hx]

/-- It is the group that Mathlib attaches to the field `A ∩ F`. -/
theorem fixing_eq (A F : IntermediateField K Ω) :
    fixing A F = (F.comap A.val).fixingSubgroup := by
  ext σ
  rw [IntermediateField.mem_fixingSubgroup_iff]
  rfl

/-- Two automorphisms lie in the same coset exactly if they agree on `F`. -/
theorem coset_iff (A F : IntermediateField K Ω) (g h : A ≃ₐ[K] A) :
    g • (fixing A F : Set (A ≃ₐ[K] A)) = h • (fixing A F : Set (A ≃ₐ[K] A)) ↔
      ∀ x : A, (x : Ω) ∈ F → g x = h x := by
  rw [leftCoset_eq_iff]
  refine forall₂_congr fun x _ => ?_
  change g.symm (h x) = x ↔ _
  rw [AlgEquiv.symm_apply_eq, eq_comm]

/-- If `F/K` is a finite Galois extension inside `A`, each automorphism of `A` maps `F` to `F`, and
so the group is normal. -/
theorem fixing_normal {A F : IntermediateField K Ω} (hle : F ≤ A) [FiniteDimensional K F]
    (hF : IsGal K F) : (fixing A F).Normal := by
  refine ⟨fun σ hσ g x hx => ?_⟩
  obtain ⟨t, ht⟩ := LargerBase.exists_res (gal_iff.1.mp hF).1 (inclusion hle) g⁻¹
  have h : g⁻¹ x = inclusion hle (t ⟨x, hx⟩) := (ht ⟨x, hx⟩).symm
  change g (σ (g⁻¹ x)) = x
  rw [hσ _ (by rw [h]; exact (t ⟨x, hx⟩).2)]
  exact g.apply_symm_apply x

/-- The claim `m5`. -/
theorem certificate {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] (L₁ L₂ : IntermediateField K Ω)
    [FiniteDimensional K L₁] [FiniteDimensional K L₂] (h₁ : IsGal K L₁) (h₂ : IsGal K L₂)
    -- `M` fixes the elements of `L₁`, and `N` those of `L₂`
    (M N : Subgroup (↥(L₁ ⊔ L₂) ≃ₐ[K] ↥(L₁ ⊔ L₂)))
    (hM : ∀ σ, σ ∈ M ↔ ∀ x : ↥(L₁ ⊔ L₂), (x : Ω) ∈ L₁ → σ x = x)
    (hN : ∀ σ, σ ∈ N ↔ ∀ x : ↥(L₁ ⊔ L₂), (x : Ω) ∈ L₂ → σ x = x) :
    M.Normal ∧ N.Normal ∧ M ⊓ N = ⊥ ∧
    -- the cosets of `M` are the restrictions to `L₁`, those of `N` the restrictions to `L₂`
    (∀ g h : ↥(L₁ ⊔ L₂) ≃ₐ[K] ↥(L₁ ⊔ L₂), g • (M : Set (↥(L₁ ⊔ L₂) ≃ₐ[K] ↥(L₁ ⊔ L₂))) =
        h • (M : Set (↥(L₁ ⊔ L₂) ≃ₐ[K] ↥(L₁ ⊔ L₂))) ↔
      ∀ x : ↥(L₁ ⊔ L₂), (x : Ω) ∈ L₁ → g x = h x) ∧
    (∀ g h : ↥(L₁ ⊔ L₂) ≃ₐ[K] ↥(L₁ ⊔ L₂), g • (N : Set (↥(L₁ ⊔ L₂) ≃ₐ[K] ↥(L₁ ⊔ L₂))) =
        h • (N : Set (↥(L₁ ⊔ L₂) ≃ₐ[K] ↥(L₁ ⊔ L₂))) ↔
      ∀ x : ↥(L₁ ⊔ L₂), (x : Ω) ∈ L₂ → g x = h x) ∧
    -- the elements that `MN` fixes are those of `D`
    (∀ x : ↥(L₁ ⊔ L₂), (∀ m ∈ M, ∀ n ∈ N, (m * n) x = x) ↔ (x : Ω) ∈ L₁ ⊓ L₂) ∧
    -- `MN` consists of all automorphisms that fix the elements of `D`
    (∀ σ, σ ∈ (M : Set (↥(L₁ ⊔ L₂) ≃ₐ[K] ↥(L₁ ⊔ L₂))) * (N : Set (↥(L₁ ⊔ L₂) ≃ₐ[K] ↥(L₁ ⊔ L₂))) ↔
      ∀ x : ↥(L₁ ⊔ L₂), (x : Ω) ∈ L₁ ⊓ L₂ → σ x = x) ∧
    -- `gMN = hMN` exactly if `g` and `h` agree on `D`
    (∀ g h : ↥(L₁ ⊔ L₂) ≃ₐ[K] ↥(L₁ ⊔ L₂),
      g • ((M : Set (↥(L₁ ⊔ L₂) ≃ₐ[K] ↥(L₁ ⊔ L₂))) * (N : Set (↥(L₁ ⊔ L₂) ≃ₐ[K] ↥(L₁ ⊔ L₂)))) =
        h • ((M : Set (↥(L₁ ⊔ L₂) ≃ₐ[K] ↥(L₁ ⊔ L₂))) * (N : Set (↥(L₁ ⊔ L₂) ≃ₐ[K] ↥(L₁ ⊔ L₂)))) ↔
      ∀ x : ↥(L₁ ⊔ L₂), (x : Ω) ∈ L₁ ⊓ L₂ → g x = h x) ∧
    -- every automorphism of `L₁` and every one of `L₂` is the restriction of an element of `G`, so
    -- the pairs of cosets are all pairs of automorphisms
    (∀ s : L₁ ≃ₐ[K] L₁, ∃ g : ↥(L₁ ⊔ L₂) ≃ₐ[K] ↥(L₁ ⊔ L₂),
      ∀ x : ↥(L₁ ⊔ L₂), ∀ hx : (x : Ω) ∈ L₁, (g x : Ω) = s ⟨x, hx⟩) ∧
    ∀ s : L₂ ≃ₐ[K] L₂, ∃ g : ↥(L₁ ⊔ L₂) ≃ₐ[K] ↥(L₁ ⊔ L₂),
      ∀ x : ↥(L₁ ⊔ L₂), ∀ hx : (x : Ω) ∈ L₂, (g x : Ω) = s ⟨x, hx⟩ := by
  obtain rfl : M = fixing (L₁ ⊔ L₂) L₁ := Subgroup.ext hM
  obtain rfl : N = fixing (L₁ ⊔ L₂) L₂ := Subgroup.ext hN
  obtain ⟨fd, hG⟩ := Product.step1 L₁ L₂ h₁ h₂
  have nM := fixing_normal (A := L₁ ⊔ L₂) le_sup_left h₁
  have nN := fixing_normal (A := L₁ ⊔ L₂) le_sup_right h₂
  have gal : IsGalois K ↥(L₁ ⊔ L₂) := IsGalois.of_fixedField_eq_bot K _
    (eq_bot_iff.mpr fun a ha => mem_bot.mpr (hG a fun g => ha ⟨g, trivial⟩))
  -- as `L₁L₂` is Galois over `F`, only the elements of `F` are fixed by the group of `F`
  have fix (F : IntermediateField K Ω) (x : ↥(L₁ ⊔ L₂)) (hx : ∀ σ ∈ fixing (L₁ ⊔ L₂) F, σ x = x) :
      (x : Ω) ∈ F := by
    have : x ∈ fixedField (fixing (L₁ ⊔ L₂) F) := fun σ => hx σ σ.2
    rw [fixing_eq, IsGalois.fixedField_fixingSubgroup] at this
    exact this
  -- so the elements fixed by `MN` are those of `D`, and Artin's theorem gives `MN`
  have fixMN (x : ↥(L₁ ⊔ L₂)) : (∀ m ∈ fixing (L₁ ⊔ L₂) L₁, ∀ n ∈ fixing (L₁ ⊔ L₂) L₂,
      (m * n) x = x) ↔ (x : Ω) ∈ L₁ ⊓ L₂ := by
    refine ⟨fun h => ⟨fix L₁ x fun m hm => ?_, fix L₂ x fun n hn => ?_⟩, fun h m hm n hn => ?_⟩
    · simpa using h m hm 1 (one_mem _)
    · simpa using h 1 (one_mem _) n hn
    · change m (n x) = x
      rw [hn x h.2, hm x h.1]
  have sup : fixing (L₁ ⊔ L₂) L₁ ⊔ fixing (L₁ ⊔ L₂) L₂ = fixing (L₁ ⊔ L₂) (L₁ ⊓ L₂) := by
    rw [fixing_eq _ (L₁ ⊓ L₂), ← fixingSubgroup_fixedField (fixing (L₁ ⊔ L₂) L₁ ⊔ _)]
    congr 1
    ext x
    refine Iff.trans ⟨fun h => ?_, fun h => ?_⟩ (fixMN x)
    · exact fun m hm n hn => h ⟨m * n, mul_mem (Subgroup.mem_sup_left hm)
        (Subgroup.mem_sup_right hn)⟩
    · rintro ⟨σ, hσ⟩
      rw [← SetLike.mem_coe, Subgroup.mul_normal] at hσ
      obtain ⟨m, hm, n, hn, rfl⟩ := hσ
      exact h m hm n hn
  have prod := (Subgroup.mul_normal (fixing (L₁ ⊔ L₂) L₁) (fixing (L₁ ⊔ L₂) L₂)).symm
  rw [sup] at prod
  refine ⟨nM, nN, ?_, coset_iff _ _, coset_iff _ _, fixMN, fun σ => ?_, fun g h => ?_,
    fun s => ?_, fun s => ?_⟩
  · refine eq_bot_iff.mpr fun σ hσ => ?_
    refine Product.step2 L₁ L₂ h₁ h₂ ?_
    rw [map_one]
    refine Prod.ext (AlgEquiv.ext fun x => Subtype.ext ?_) (AlgEquiv.ext fun x => Subtype.ext ?_)
    · rw [Product.both_fst, hσ.1 _ x.2]; rfl
    · rw [Product.both_snd, hσ.2 _ x.2]; rfl
  · rw [prod]
    rfl
  · rw [prod]
    exact coset_iff _ _ g h
  · obtain ⟨t, ht⟩ := Product.step3_exists L₁ L₂ h₁ h₂ s
    rw [← Product.step4 L₁ L₂ h₁ h₂] at ht
    obtain ⟨g, hg⟩ := ht
    refine ⟨g, fun x hx => ?_⟩
    have := Product.both_fst L₁ L₂ h₁ h₂ g ⟨x, hx⟩
    rw [hg] at this
    exact this.symm
  · obtain ⟨t, ht⟩ := Product.step3_exists L₂ L₁ h₂ h₁ s
    have ht' : (t, s) ∈ Product.pairs L₁ L₂ := fun x m₁ m₂ => (ht x m₂ m₁).symm
    rw [← Product.step4 L₁ L₂ h₁ h₂] at ht'
    obtain ⟨g, hg⟩ := ht'
    refine ⟨g, fun x hx => ?_⟩
    have := Product.both_snd L₁ L₂ h₁ h₂ g ⟨x, hx⟩
    rw [hg] at this
    exact this.symm

end Arche.Developments.WhatIsLeft.Claim5
