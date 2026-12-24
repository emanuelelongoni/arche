import Arche.Lessons.ModularRepresentations.ProjectiveCharactersDual

/-! Characters of projective modules: the lift to the valuation ring, its trace, and the pairing with
the Brauer characters. -/

namespace Arche.Lessons.ModularRepresentations.ProjectiveCharacters

open Module IsLocalRing MonoidAlgebra Shared ProjectiveHead ProjectiveMaps Projective
  ProjectiveCharactersLift BrauerCharactersLift BrauerCharactersBasic ProjectiveCharactersTrace
  ProjectiveCharactersFixed ProjectiveCharactersDual
noncomputable section
set_option linter.unusedSectionVars false
universe u v w

variable (p : ℕ) [Fact p.Prime] {O K : Type*} [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
  [Field K] [IsAlgClosed K] [CharP K p] {res : O →+* K} (hres : Function.Surjective res)
  {G : Type*} [Group G] [Fintype G]
  (P : Type*) [AddCommGroup P] [Module K P] [Module K[G] P] [IsScalarTower K K[G] P]
  [FiniteDimensional K P]
  (M : Type*) [AddCommGroup M] [Module K M] [Module K[G] M] [IsScalarTower K K[G] M]
  [FiniteDimensional K M]

/-- The eigenvalues of `g` on `P*` are those of `g⁻¹` on `P`. -/
theorem phi_dual {g : G} (hg : ¬ p ∣ orderOf g) :
    phi p res (DualMod K (G := G) P) g = phi p res P g⁻¹ := by
  classical
  have hg' : ¬ p ∣ orderOf g⁻¹ := by rwa [orderOf_inv]
  obtain ⟨b, μ, hb, -⟩ := exists_eigenbasis p hg' (act_pow K P (pow_orderOf_eq_one g⁻¹))
  rw [phi, phi, br_basis p b hb]
  refine br_basis p (b.dualBasis.map (toFun K P).symm) fun i => ?_
  refine (toFun K P).injective (b.ext fun j => ?_)
  rw [act_apply, dual_smul, hb, Basis.map_apply, map_smul, map_smul, LinearEquiv.apply_symm_apply,
    LinearMap.smul_apply, Basis.dualBasis_apply_self]
  split_ifs with h
  · rw [h]
  · simp

include hres in
/-- Step 5. `|G| dim Hom(P, M) = ∑ φ_P(g⁻¹) φ_M(g)`. -/
theorem pairing [Module.Projective K[G] P] : (Fintype.card G : O) * homDim K K[G] P M =
    ∑ g : G with ¬ p ∣ orderOf g, phi p res P g⁻¹ * phi p res M g := by
  have := projective_tensor K (G := G) P M
  have : FiniteDimensional K (Tens K (DualMod K (G := G) P) M (G := G)) :=
    (homEquiv K P M).symm.finiteDimensional
  rw [homDim_fixed K P M, dim_fixed p hres]
  refine Finset.sum_congr rfl fun g hg => ?_
  have hg := (Finset.mem_filter.mp hg).2
  rw [← phi_dual p P hg]
  exact phi_tensor p (DualMod K (G := G) P) M hres hg

variable {F : Type*} [Field F] [Algebra O F]

variable (res G F) in
/-- The pairing `1/|G| ∑ φ_P(g⁻¹) φ_M(g)` with the sum over the `p`-regular elements. -/
def pair : F := (Fintype.card G : F)⁻¹ *
  ∑ g : G with ¬ p ∣ orderOf g, algebraMap O F (phi p res P g⁻¹ * phi p res M g)

include hres in
/-- (c) -/
theorem homDim_eq_pair [CharZero O] (hF : Function.Injective (algebraMap O F))
    [Module.Projective K[G] P] : (homDim K K[G] P M : F) = pair p res G P M F := by
  have : CharZero F := charZero_of_injective_algebraMap hF
  have h := congrArg (algebraMap O F) (pairing p hres (G := G) P M)
  rw [map_mul, map_natCast, map_natCast, map_sum] at h
  rw [pair, ← h, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

variable {ι : Type*} [Fintype ι] {S : ι → Type*} [∀ i, AddCommGroup (S i)]
  [∀ i, Module K[G] (S i)] [∀ i, Module K (S i)] [∀ i, IsScalarTower K K[G] (S i)]
  [∀ i, FiniteDimensional K (S i)]
  {C : ι → Type*} [∀ i, AddCommGroup (C i)]
  [∀ i, Module K[G] (C i)] [∀ i, Module K (C i)] [∀ i, IsScalarTower K K[G] (C i)]
  [∀ i, FiniteDimensional K (C i)]

/-- `dim Hom(P_i, S_j)` is `1` for `i = j` and `0` otherwise. -/
theorem homDim_cover [DecidableEq ι] (hS : IsSimpleList K[G] S) (hC : ∀ i, IsCover K[G] (C i) (S i))
    (i j : ι) : homDim K K[G] (C i) (S j) = if i = j then 1 else 0 := by
  classical
  have := hS.simple
  rw [homDim_head K (isHead_of_equiv (hC i).head.some), homDim_simple K]
  by_cases h : i = j
  · subst h; rw [ite_eq_left rfl, ite_eq_left ⟨LinearEquiv.refl _ _⟩]
  · rw [ite_eq_right h, ite_eq_right fun e => h (hS.distinct j i e).symm]

include hres in
/-- **grp.modular-representations.projective-characters.proof** — `O` is a complete discrete
valuation ring of characteristic 0 with a surjective map `res` to the algebraically closed field `K`
of characteristic `p`, and `F` is a field that contains `O`. -/
theorem projectiveCharacters [CharZero O] (hF : Function.Injective (algebraMap O F))
    [Module.Projective K[G] P] :
    -- (a) existence
    (∃ (n : ℕ) (L : Submodule O[G] (Fin n → O[G])) (π : L →ₛₗ[res] P),
      Module.Projective O[G] L ∧ Module.Finite O[G] L ∧ IsReduction G π) ∧
    -- (a) and (b) for every lift
    (∀ (L : Type w) [AddCommGroup L] [Module O L] [Module O[G] L] [IsScalarTower O O[G] L]
      [Module.Finite O[G] L] [Module.Projective O[G] L] (π : L →ₛₗ[res] P), IsReduction G π →
      Module.Free O L ∧ finrank O L = finrank K P ∧
      ∀ g : G, (¬ p ∣ orderOf g → LinearMap.trace O L (act O L g) = phi p res P g) ∧
        (p ∣ orderOf g → LinearMap.trace O L (act O L g) = 0)) ∧
    -- (c)
    (∀ (M : Type v) [AddCommGroup M] [Module K M] [Module K[G] M] [IsScalarTower K K[G] M]
      [FiniteDimensional K M], (finrank K (P →ₗ[K[G]] M) : F) = (Fintype.card G : F)⁻¹ *
        ∑ g : G with ¬ p ∣ orderOf g, algebraMap O F (phi p res P g⁻¹ * phi p res M g)) ∧
    -- the simple modules and their projective covers
    (∀ [DecidableEq ι], IsSimpleList K[G] S → (∀ i, IsCover K[G] (C i) (S i)) → ∀ i j,
      (Fintype.card G : F)⁻¹ *
        ∑ g : G with ¬ p ∣ orderOf g, algebraMap O F (phi p res (C i) g⁻¹ * phi p res (S j) g) =
      if i = j then 1 else 0) := by
  refine ⟨exists_lift hres P, fun L _ _ _ _ _ _ π hπ => ?_,
    fun M _ _ _ _ _ => homDim_eq_pair p hres P M hF, fun hS hC i j => ?_⟩
  · obtain ⟨h1, h2⟩ := free_of_projective (O := O) (G := G) L
    exact ⟨h2, (hπ.toIsRed.finrank hres).symm, fun g =>
      ⟨fun hg => trace_regular p hres hπ.toIsRed hg (act_pow O L (pow_orderOf_eq_one g)) (hπ.equiv g),
        fun hg => trace_irregular p hres hπ hg⟩⟩
  · have := (hC i).projective
    refine (homDim_eq_pair p hres (C i) (S j) hF).symm.trans ?_
    rw [homDim_cover hS hC]
    push_cast; rfl

end
end Arche.Lessons.ModularRepresentations.ProjectiveCharacters
