import Arche.Lessons.First.W7Embeddings.FourthRoot
import Arche.Lessons.First.W7Embeddings.NormalLattice
import Arche.Lessons.First.W7Symmetry.LargerBase

/-! The degree over a larger base need not divide the old one: two of three cube roots of 2. -/

namespace Arche.Lessons.First.W7Symmetry.FalseLargerBase

open Polynomial IntermediateField Module
open W7Embeddings.NormalLattice (c ω c_cube ωc_cube cubic cubic_irreducible cubic_natDegree)
open W7Symmetry.Torsor W7Symmetry.LargerBase

/-- `E = ℚ(∛2)` inside `ℂ`. -/
noncomputable abbrev E : IntermediateField ℚ ℂ := ℚ⟮c⟯

/-- `L = ℚ(ω∛2)`. -/
noncomputable abbrev L : IntermediateField ℚ ℂ := ℚ⟮ω * c⟯

/-- The number `∛2` as an element of `E`. -/
noncomputable abbrev γ : E := AdjoinSimple.gen ℚ c

theorem γ_cube : γ ^ 3 = 2 := Subtype.ext c_cube

/-- Both fields have degree 3. -/
theorem degree {x : ℂ} (hx : x ^ 3 = 2) : IsIntegral ℚ x ∧ finrank ℚ ℚ⟮x⟯ = 3 :=
  W7Extensions.FalseFinite.finrank_root (n := 3) Nat.prime_two (by norm_num) (by exact_mod_cast hx)

/-- The factor `X² + ∛2 X + ∛2²`. -/
noncomputable def quad : E[X] := X ^ 2 + C γ * X + C (γ ^ 2)

theorem quad_natDegree : quad.natDegree = 2 := by unfold quad; compute_degree!

theorem quad_monic : quad.Monic := by unfold quad; monicity!

/-- Over `E` the polynomial `X³ - 2` is `(X - ∛2)(X² + ∛2 X + ∛2²)`. -/
theorem factor : cubic.map (algebraMap ℚ E) = (X - C γ) * quad := by
  have h : (C γ : E[X]) ^ 3 = C 2 := by rw [← C_pow, γ_cube]
  have h2 : algebraMap ℚ E 2 = 2 := map_ofNat _ 2
  rw [cubic, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, h2, ← h, quad, C_pow]
  ring

/-- The quadratic factor has no root in `E`, because `E ⊆ ℝ` and `x² + rx + r² > 0` for real `x` and
`r ≠ 0`. -/
theorem quad_irreducible : Irreducible quad := by
  refine irreducible_of_degree_le_three_of_not_isRoot (by rw [quad_natDegree]; decide) fun x hx => ?_
  have h : (x : ℂ) ^ 2 + c * x + c ^ 2 = 0 := by
    have := congrArg (algebraMap E ℂ) (show eval x quad = 0 from hx)
    simpa [quad] using this
  let r : ℝ := W7Extensions.CubeRoots.root
  have hr : r ^ 3 = 2 := W7Extensions.CubeRoots.root_cube
  have hr0 : r ≠ 0 := by rintro h0; rw [h0] at hr; norm_num at hr
  have him : (x : ℂ).im = 0 := W7Embeddings.FourthRoot.real_of_mem (c := r) x.2
  have hx' : (x : ℂ) = ((x : ℂ).re : ℂ) := Complex.ext rfl (by simp [him])
  have hre : (x : ℂ).re ^ 2 + r * (x : ℂ).re + r ^ 2 = 0 := by
    rw [show c = (r : ℂ) from rfl, hx'] at h
    exact_mod_cast h
  have : 0 < r ^ 2 := by positivity
  nlinarith [sq_nonneg ((x : ℂ).re + r / 2)]

/-- `ω∛2` is a root of the quadratic factor. -/
theorem quad_root : aeval (ω * c) quad = 0 := by
  have h : aeval (ω * c) quad = (ω * c) ^ 2 + c * (ω * c) + c ^ 2 := by simp [quad]
  rw [h]
  linear_combination c ^ 2 * W7Embeddings.NormalLattice.ω_eq

/-- If `L = K(a)`, then `LE = E(a)`. -/
theorem joint_simple {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] (E : IntermediateField K Ω)
    (a : Ω) : joint K⟮a⟯ E = E⟮a⟯ := by
  refine le_antisymm (adjoin_le_iff.mpr ?_)
    (adjoin_simple_le_iff.mpr (subset_adjoin E _ (mem_adjoin_simple_self K a)))
  have h : K⟮a⟯ ≤ E⟮a⟯.restrictScalars K :=
    adjoin_simple_le_iff.mpr (mem_adjoin_simple_self E a)
  exact h

/-- `[LE : E] = 2`. -/
theorem degree_joint : finrank E (joint L E) = 2 := by
  have hi : IsIntegral E (ω * c) := ⟨quad, quad_monic, quad_root⟩
  rw [joint_simple, adjoin.finrank hi,
    ← minpoly.eq_of_irreducible_of_monic quad_irreducible quad_root quad_monic, quad_natDegree]

/-- Where the argument breaks. For a Galois extension `L = K(a)` every irreducible factor over `E` of
the minimal polynomial of `a` has the degree `[LE : E]`, because each root generates `L`. -/
theorem same_degree {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] (E : IntermediateField K Ω)
    (a : Ω) (ha : IsIntegral K a) (hL : IsGal K K⟮a⟯) (g : E[X]) (hg : Irreducible g)
    (hd : g ∣ (minpoly K a).map (algebraMap K E)) :
    g.natDegree = finrank E (joint K⟮a⟯ E) := by
  have := adjoin.finiteDimensional ha
  -- the minimal polynomial splits over `K(a)`
  have hs := (minpoly_of_gal hL (AdjoinSimple.gen K a)).1
  rw [minpoly_gen] at hs
  have h0 : (minpoly K a).map (algebraMap K Ω) ≠ 0 := Polynomial.map_ne_zero (minpoly.ne_zero ha)
  have hsΩ : ((minpoly K a).map (algebraMap K Ω)).Splits := by
    have := hs.map (algebraMap K⟮a⟯ Ω)
    rwa [Polynomial.map_map, ← IsScalarTower.algebraMap_eq] at this
  have hdΩ : g.map (algebraMap E Ω) ∣ (minpoly K a).map (algebraMap K Ω) := by
    have := Polynomial.map_dvd (algebraMap E Ω) hd
    rwa [Polynomial.map_map, ← IsScalarTower.algebraMap_eq] at this
  -- a root `b` of `g`, which lies in `K(a)`
  obtain ⟨b, hb⟩ := (hsΩ.of_dvd h0 hdΩ).exists_eval_eq_zero (by
    rw [degree_map]; exact (degree_pos_of_irreducible hg).ne')
  have hbg : aeval b g = 0 := by rwa [← eval_map_algebraMap]
  have hbm : aeval b (minpoly K a) = 0 := by
    rw [← eval_map_algebraMap]
    exact eval_eq_zero_of_dvd_of_eval_eq_zero hdΩ hb
  have hmem : b ∈ K⟮a⟯ := by
    have := (splits_iff_mem hsΩ).mp hs b (mem_rootSet.mpr ⟨minpoly.ne_zero ha, hbm⟩)
    exact this
  -- `b` generates `K(a)`, by the degrees
  have hm : minpoly K b = minpoly K a :=
    (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible ha) hbm (minpoly.monic ha)).symm
  have hbi : IsIntegral K b := ⟨_, minpoly.monic ha, hbm⟩
  have hgen : K⟮b⟯ = K⟮a⟯ := eq_of_le_of_finrank_eq (adjoin_simple_le_iff.mpr hmem) (by
    rw [adjoin.finrank hbi, adjoin.finrank ha, hm])
  have hlc : g.leadingCoeff⁻¹ ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr hg.ne_zero)
  rw [← hgen, joint_simple, adjoin.finrank (hbi.tower_top (A := E)),
    ← minpoly.eq_of_irreducible hg hbg, natDegree_mul_C hlc]

/-- `fld.symmetry.false-larger-base.witness`: `E = ℚ(∛2)` and `L = ℚ(ω∛2)` have degree 3 and
`[LE : E] = 2`, so the claim is false; the factors of `X³ - 2` over `E`; and the remark that for a
Galois extension with a generator all factors have the degree `[LE : E]`. -/
theorem witness :
    (Irreducible cubic ∧ finrank ℚ E = 3 ∧ finrank ℚ L = 3 ∧ finrank E (joint L E) = 2 ∧
      ¬ finrank E (joint L E) ∣ finrank ℚ L) ∧
    (¬ ∀ (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] (L E : IntermediateField K Ω),
      FiniteDimensional K L → finrank E (joint L E) ∣ finrank K L) ∧
    (cubic.map (algebraMap ℚ E) = (X - C γ) * quad ∧ Irreducible quad ∧ quad.natDegree = 2) ∧
    ∀ (K Ω : Type*) [Field K] [Field Ω] [Algebra K Ω] (E : IntermediateField K Ω) (a : Ω),
      IsIntegral K a → IsGal K K⟮a⟯ → ∀ g : E[X], Irreducible g →
        g ∣ (minpoly K a).map (algebraMap K E) → g.natDegree = finrank E (joint K⟮a⟯ E) := by
  have hL := degree ωc_cube
  have not : ¬ finrank E (joint L E) ∣ finrank ℚ L := by
    rw [degree_joint, hL.2]; decide
  exact ⟨⟨cubic_irreducible, (degree c_cube).2, hL.2, degree_joint, not⟩,
    fun h => not (h ℚ ℂ L E (adjoin.finiteDimensional hL.1)),
    ⟨factor, quad_irreducible, quad_natDegree⟩, fun _ _ _ _ _ E a ha hG g => same_degree E a ha hG g⟩

end Arche.Lessons.First.W7Symmetry.FalseLargerBase
