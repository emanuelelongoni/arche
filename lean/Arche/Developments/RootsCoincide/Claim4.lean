import Arche.Lessons.First.W7Embeddings.Count

set_option autoImplicit false

namespace Arche.Developments.RootsCoincide.Claim4

open Polynomial Module
open Arche.Lessons.First.W7Embeddings Arche.Lessons.First.W7Embeddings.SharedCount

/-!
Certificate for the claim `m4` of `dev.fld.embeddings.perfect.roots-coincide`, stated in the section
"The good elements form a field".

`SepExt K L` says that every element of `L` is algebraic over `K` and that its minimal polynomial has
only simple roots in every extension of `K`. An embedding over `K` is a `K`-algebra homomorphism
`→ₐ[K]`; between fields it is injective. `finrank K L` is the degree `[L : K]`.

The count for one step is the certificate of the atom `fld.embeddings.count`. The tower is counted
here, as on the page.
-/

/-- One step: if `N/F` is finite and separable and the polynomials split, an embedding `τ` of `F` has
exactly `[N : F]` extensions to `N`. -/
theorem one_step {F N Ω : Type*} [Field F] [Field N] [Field Ω] [Algebra F N]
    [FiniteDimensional F N] (h : SepExt F N) (τ : F →+* Ω)
    (hs : ∀ a : N, ((minpoly F a).map τ).Splits) : Nat.card (Ext τ N) = finrank F N := by
  obtain ⟨r, a, ha⟩ := Count.generators (K := F) (L := N)
  exact Count.step3 τ a ha (fun i => hs _) fun i => h _

/-- The claim `m4`, for fields `K ⊆ M ⊆ L` and a field `Ω` that contains `K`. -/
theorem certificate (K M L Ω : Type*) [Field K] [Field M] [Field L] [Field Ω]
    [Algebra K M] [Algebra M L] [Algebra K L] [IsScalarTower K M L] [Algebra K Ω]
    [FiniteDimensional K L]
    -- `M/K` and `L/M` are separable
    (hM : SepExt K M) (hL : SepExt M L)
    -- the minimal polynomials over `K` of all elements of `L` split over `Ω`
    (hs : ∀ a : L, ((minpoly K a).map (algebraMap K Ω)).Splits) :
    -- `M` has exactly `[M : K]` embeddings into `Ω` over `K`
    Nat.card (M →ₐ[K] Ω) = finrank K M ∧
    -- each of them has exactly `[L : M]` extensions to `L`
    (∀ τ : M →ₐ[K] Ω,
      Nat.card {ρ : L →ₐ[K] Ω // ∀ x : M, ρ (algebraMap M L x) = τ x} = finrank M L) ∧
    -- `L` has exactly `[L : K]` embeddings into `Ω` over `K`
    Nat.card (L →ₐ[K] Ω) = finrank K L ∧
    -- `L/K` is separable
    SepExt K L := by
  have : FiniteDimensional K M := FiniteDimensional.left K M L
  have : FiniteDimensional M L := FiniteDimensional.right K M L
  let σ := algebraMap K Ω
  -- the embeddings of `M`
  have hcM : Nat.card (Ext σ M) = finrank K M := one_step hM σ fun a => by
    have := hs (algebraMap M L a)
    rwa [minpoly.algebraMap_eq (algebraMap M L).injective] at this
  -- the extensions of one of them: the minimal polynomial over `M` divides the one over `K`
  have each (τ : Ext σ M) : Nat.card (Ext τ.1 L) = finrank M L := one_step hL τ.1 fun a => by
    have hd := Polynomial.map_dvd τ.1 (minpoly.dvd_map_of_isScalarTower K M a)
    rw [Polynomial.map_map, τ.2] at hd
    exact (hs a).of_dvd
      (Polynomial.map_ne_zero (minpoly.ne_zero (Algebra.IsIntegral.isIntegral a))) hd
  -- in all `[M : K] [L : M] = [L : K]`
  have total : Nat.card (Ext σ L) = finrank K L := by
    rw [Count.card_eq (M := M) σ (Count.step1 σ).1 fun τ => ⟨(Count.step1 τ.1).1, each τ⟩, hcM,
      Count.degrees]
  refine ⟨by rw [← hcM, Nat.card_congr Ext.algHom], fun τ => ?_,
    by rw [← total, Nat.card_congr Ext.algHom], Count.step2 σ total⟩
  rw [← each (Ext.algHom.symm τ)]
  exact Nat.card_congr
    { toFun := fun ρ => ⟨ρ.1.toRingHom, RingHom.ext ρ.2⟩
      invFun := fun ρ => ⟨{ ρ.1 with
        commutes' := fun c => by
          have h := RingHom.congr_fun ρ.2 (algebraMap K M c)
          change ρ.1 (algebraMap K L c) = _
          rw [IsScalarTower.algebraMap_apply K M L]
          exact h.trans (τ.commutes c) }, fun x => RingHom.congr_fun ρ.2 x⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

end Arche.Developments.RootsCoincide.Claim4
