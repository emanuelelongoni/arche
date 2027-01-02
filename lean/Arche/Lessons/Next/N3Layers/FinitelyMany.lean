import Arche.Lessons.Next.N3Layers.Shared

/-!
# One generator means finitely many fields in between

Certifies `fld.layers.finitely-many.proof`.
-/

namespace Arche.Lessons.Next.N3Layers.FinitelyMany

open Polynomial IntermediateField Module

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- If `L = K(γ)`, then `L = M(γ)` for every field `M` in between. -/
theorem generates_over {γ : L} (hγ : K⟮γ⟯ = ⊤) (M : IntermediateField K L) : M⟮γ⟯ = ⊤ := by
  have h : K⟮γ⟯ ≤ (M⟮γ⟯).restrictScalars K :=
    adjoin_simple_le_iff.mpr (mem_adjoin_simple_self M γ)
  exact eq_top_iff.mpr fun x _ => h (hγ ▸ mem_top)

variable [FiniteDimensional K L]

/-- `[L : M] = deg g_M`. -/
theorem degree {γ : L} (hγ : K⟮γ⟯ = ⊤) (M : IntermediateField K L) :
    finrank M L = (minpoly M γ).natDegree := by
  rw [← adjoin.finrank (IsIntegral.of_finite M γ), generates_over hγ M, finrank_top']

/-- The polynomial `g_M`, with coefficients in `L`. -/
noncomputable def g (γ : L) (M : IntermediateField K L) : L[X] :=
  (minpoly M γ).map (algebraMap M L)

theorem g_monic (γ : L) (M : IntermediateField K L) : (g γ M).Monic :=
  (minpoly.monic (IsIntegral.of_finite M γ)).map _

omit [FiniteDimensional K L] in
/-- `g_M` divides `f`, because `f` has coefficients in `M` and the root `γ`. -/
theorem g_dvd (γ : L) (M : IntermediateField K L) :
    g γ M ∣ (minpoly K γ).map (algebraMap K L) := by
  have h := Polynomial.map_dvd (algebraMap M L) (minpoly.dvd_map_of_isScalarTower K M γ)
  rwa [Polynomial.map_map, ← IsScalarTower.algebraMap_eq] at h

/-- The field `M'` generated over `K` by the coefficients of `g_M`. -/
noncomputable def M' (γ : L) (M : IntermediateField K L) : IntermediateField K L :=
  adjoin K (Set.range (g γ M).coeff)

omit [FiniteDimensional K L] in
theorem M'_le (γ : L) (M : IntermediateField K L) : M' γ M ≤ M := by
  refine adjoin_le_iff.mpr ?_
  rintro _ ⟨n, rfl⟩
  rw [g, coeff_map]
  exact ((minpoly M γ).coeff n).2

/-- `g_M` is irreducible over `M`, so it is irreducible over `M'`, and it is the minimal polynomial
of `γ` over `M'` too. -/
theorem same_polynomial (γ : L) (M : IntermediateField K L) :
    (minpoly (M' γ M) γ).map (algebraMap (M' γ M) L) = g γ M := by
  have lift : g γ M ∈ lifts (algebraMap (M' γ M) L) :=
    (lifts_iff_coeff_lifts _).mpr fun n => ⟨⟨_, subset_adjoin K _ ⟨n, rfl⟩⟩, rfl⟩
  obtain ⟨h, hmap, -, hmonic⟩ := lifts_and_natDegree_eq_and_monic lift (g_monic γ M)
  let i : M' γ M →+* M := (inclusion (M'_le γ M)).toRingHom
  have hi : h.map i = minpoly M γ := by
    apply Polynomial.map_injective (algebraMap M L) (algebraMap M L).injective
    rw [Polynomial.map_map]
    exact hmap
  have irr : Irreducible h := by
    refine hmonic.irreducible_of_irreducible_map i h ?_
    rw [hi]
    exact minpoly.irreducible (IsIntegral.of_finite M γ)
  have root : aeval γ h = 0 := by
    rw [aeval_def, ← eval_map, hmap, g, eval_map_algebraMap, minpoly.aeval]
  rw [← minpoly.eq_of_irreducible_of_monic irr root hmonic, hmap]

/-- `[L : M'] = deg g_M = [L : M]`, and so `M = M'`. -/
theorem recovered {γ : L} (hγ : K⟮γ⟯ = ⊤) (M : IntermediateField K L) : M' γ M = M := by
  refine eq_of_le_of_finrank_eq' (M'_le γ M) ?_
  rw [degree hγ, degree hγ, ← natDegree_map (algebraMap (M' γ M) L), same_polynomial, g,
    natDegree_map]

/-- Step 1. `M` is determined by `g_M`, one of the finitely many divisors of `f` in `L[X]` with
leading coefficient 1. -/
theorem step1 {γ : L} (hγ : K⟮γ⟯ = ⊤) : Finite (IntermediateField K L) := by
  have hf : (minpoly K γ).map (algebraMap K L) ≠ 0 :=
    Polynomial.map_ne_zero (minpoly.ne_zero (IsIntegral.of_finite K γ))
  -- unique factorisation gives finitely many divisors with leading coefficient 1
  have := fintypeSubtypeMonicDvd _ hf
  refine Finite.of_injective (fun M : IntermediateField K L =>
    (⟨g γ M, g_monic γ M, g_dvd γ M⟩ :
      {q : L[X] // q.Monic ∧ q ∣ (minpoly K γ).map (algebraMap K L)})) fun M N h => ?_
  have h : g γ M = g γ N := congrArg Subtype.val h
  rw [← recovered hγ M, ← recovered hγ N, M', M', h]

/-- Step 2. An element outside the finitely many fields different from `L` generates `L`. -/
theorem step2 [Finite (IntermediateField K L)] : ∃ γ : L, K⟮γ⟯ = ⊤ := by
  rcases finite_or_infinite K with hK | hK
  · exact Shared.finite_case K L
  · obtain ⟨γ, hγ⟩ := Shared.avoid
      (fun M : {M : IntermediateField K L // M ≠ ⊤} => M.1.toSubalgebra.toSubmodule)
      fun M h => M.2 (eq_top_iff.mpr fun x _ => by
        have : x ∈ M.1.toSubalgebra.toSubmodule := h ▸ Submodule.mem_top
        exact this)
    refine ⟨γ, by_contra fun h => hγ ⟨K⟮γ⟯, h⟩ (mem_adjoin_simple_self K γ)⟩

/-- `fld.layers.finitely-many.proof`. A finite extension `L/K` has the form `K(γ)` if and only if
there are only finitely many fields between `K` and `L`. -/
theorem finitely_many (K L : Type*) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] :
    (∃ γ : L, K⟮γ⟯ = ⊤) ↔ Finite (IntermediateField K L) :=
  ⟨fun ⟨_, hγ⟩ => step1 hγ, fun _ => step2⟩

end Arche.Lessons.Next.N3Layers.FinitelyMany
