import Arche.Lessons.First.W7Symmetry.FalseLargerBase

/-! An irreducible polynomial over a normal extension: all factors have the same degree. -/

namespace Arche.Lessons.First.W7Symmetry.EqualDegrees

open Polynomial IntermediateField Module
open W7Embeddings.Normal W7Symmetry.LargerBase W7Symmetry.FalseLargerBase
open W7Embeddings.NormalLattice (c c_cube cubic cubic_irreducible not_normal)

section General
variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- If `L` is a splitting field of `h` over `K` and `N` is one of `f` over `L`, then `N` is a
splitting field of `fh` over `K`. -/
theorem splitting {N : Type*} [Field N] [Algebra K N] [Algebra L N] [IsScalarTower K L N]
    {f h : K[X]} (hf : f ≠ 0) (hh : h ≠ 0) (hL : IsSplittingField K L h)
    (hN : IsSplittingField L N (f.map (algebraMap K L))) : IsSplittingField K N (f * h) := by
  obtain ⟨sN, gN⟩ := isSplittingField_iff_intermediateField.mp hN
  obtain ⟨sL, -⟩ := isSplittingField_iff_intermediateField.mp hL
  rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq] at sN
  have sh : (h.map (algebraMap K N)).Splits := by
    have := sL.map (algebraMap L N)
    rwa [Polynomial.map_map, ← IsScalarTower.algebraMap_eq] at this
  refine isSplittingField_iff_intermediateField.mpr ⟨by rw [Polynomial.map_mul]; exact sN.mul sh, ?_⟩
  let T := adjoin K ((f * h).rootSet N)
  have hne := mul_ne_zero hf hh
  -- the roots of `h` generate `L`
  have hT (l : L) : algebraMap L N l ∈ T := by
    have h1 : algebraMap L N l ∈ (IsScalarTower.toAlgHom K L N).fieldRange := ⟨l, rfl⟩
    rw [image_eq hL] at h1
    refine adjoin.mono K _ _ (fun x hx => ?_) h1
    exact mem_rootSet.mpr ⟨hne, by rw [map_mul, (mem_rootSet.mp hx).2, mul_zero]⟩
  -- and the roots of `f` generate `N` over `L`
  let T' : IntermediateField L N := { T.toSubfield with algebraMap_mem' := hT }
  have h2 : adjoin L ((f.map (algebraMap K L)).rootSet N) ≤ T' := by
    rw [rootSet_map]
    refine adjoin_le_iff.mpr fun x hx => subset_adjoin K _ ?_
    exact mem_rootSet.mpr ⟨hne, by rw [map_mul, (mem_rootSet.mp hx).2, zero_mul]⟩
  rw [gN] at h2
  exact eq_top_iff.mpr fun x _ => h2 (mem_top (F := L) (x := x))

/-- Step 1. For two monic irreducible factors `g` and `g'` over `L` there is an automorphism of `L`
that carries `g` to `g'`. -/
theorem step1 [FiniteDimensional K L] (hL : IsNormal K L) {f : K[X]} (hf : Irreducible f)
    {g g' : L[X]} (mg : g.Monic) (ig : Irreducible g) (mg' : g'.Monic) (ig' : Irreducible g')
    (dg : g ∣ f.map (algebraMap K L)) (dg' : g' ∣ f.map (algebraMap K L)) :
    ∃ σ : L ≃ₐ[K] L, g.map (σ : L →+* L) = g' := by
  obtain ⟨h, hpos, hh⟩ := W7Embeddings.Normal.step1 hL
  let N := (f.map (algebraMap K L)).SplittingField
  have hN : IsSplittingField K N (f * h) := splitting hf.ne_zero (ne_zero_of_natDegree_gt hpos) hh
    (inferInstanceAs (IsSplittingField L (f.map (algebraMap K L)).SplittingField _))
  have h0 : f.map (algebraMap K L) ≠ 0 := Polynomial.map_ne_zero hf.ne_zero
  -- a root of each factor
  have root {p : L[X]} (ip : Irreducible p) (dp : p ∣ f.map (algebraMap K L)) :
      ∃ a : N, aeval a p = 0 ∧ aeval a f = 0 := by
    have hs : (p.map (algebraMap L N)).Splits :=
      (SplittingField.splits (f.map (algebraMap K L))).of_dvd (Polynomial.map_ne_zero h0)
        (Polynomial.map_dvd _ dp)
    obtain ⟨a, ha⟩ := hs.exists_eval_eq_zero (by
      rw [degree_map]; exact (degree_pos_of_irreducible ip).ne')
    rw [eval_map_algebraMap] at ha
    refine ⟨a, ha, ?_⟩
    rw [← aeval_map_algebraMap L]
    exact aeval_eq_zero_of_dvd_aeval_eq_zero dp ha
  obtain ⟨a, ha, haf⟩ := root ig dg
  obtain ⟨b, hb, hbf⟩ := root ig' dg'
  -- `fld.symmetry.roots`: an automorphism of `N` sends `a` to `b`
  have : FiniteDimensional K N := IsSplittingField.finiteDimensional N (f * h)
  obtain ⟨ρ, hρ⟩ := send (Algebra.IsIntegral.isIntegral a) (root_minpoly hf haf hbf)
  have hpos' : 0 < (f * h).natDegree := by
    rw [natDegree_mul hf.ne_zero (ne_zero_of_natDegree_gt hpos)]
    exact Nat.add_pos_left hf.natDegree_pos _
  obtain ⟨τ, hτ⟩ := W7Embeddings.NormalBetween.step2 hpos' hN _ ρ
  have hab : τ a = b := (hτ (AdjoinSimple.gen K a)).trans hρ
  -- it maps `L` to itself
  obtain ⟨σ, hσ⟩ := exists_res hL (IsScalarTower.toAlgHom K L N) τ
  refine ⟨σ, ?_⟩
  have hb' : aeval b (g.map (σ : L →+* L)) = 0 := by
    have e : (algebraMap L N).comp (σ : L →+* L) = (τ : N →+* N).comp (algebraMap L N) :=
      RingHom.ext hσ
    rw [aeval_def, eval₂_map, e, ← hab]
    have := hom_eval₂ g (algebraMap L N) (τ : N →+* N) a
    rw [← aeval_def, ha, map_zero] at this
    exact this.symm
  -- both are the minimal polynomial of `b` over `L`
  have ig2 : Irreducible (g.map (σ : L →+* L)) :=
    (MulEquiv.irreducible_iff (mapEquiv σ.toRingEquiv)).mpr ig
  rw [minpoly.eq_of_irreducible_of_monic ig2 hb' (mg.map _),
    minpoly.eq_of_irreducible_of_monic ig' hb mg']

end General

/-- `x.fld.symmetry.equal-degrees.solution`. (a) If `L/K` is normal, any factor `g_i` is carried to any
`g_j` by an automorphism of `L`, so the degrees are equal. (b) For `L = ℚ(∛2)`, which is not normal,
`X³ - 2` has the irreducible factors `X - ∛2` and `X² + ∛2 X + ∛2²` of degrees 1 and 2. -/
theorem equal_degrees :
    (∀ (K L : Type*) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] (f : K[X])
      (r : ℕ) (g : Fin r → L[X]), f.Monic → Irreducible f →
      (∀ i, (g i).Monic ∧ Irreducible (g i)) → f.map (algebraMap K L) = ∏ i, g i →
      IsNormal K L → ∀ i j, (∃ σ : L ≃ₐ[K] L, (g i).map (σ : L →+* L) = g j) ∧
        (g i).natDegree = (g j).natDegree) ∧
    cubic = X ^ 3 - C 2 ∧ cubic.Monic ∧ Irreducible cubic ∧ finrank ℚ ℚ⟮c⟯ = 3 ∧ ¬ IsNormal ℚ ℚ⟮c⟯ ∧
    cubic.map (algebraMap ℚ ℚ⟮c⟯) = (X - C γ) * (X ^ 2 + C γ * X + C (γ ^ 2)) ∧
    ((X - C γ).Monic ∧ Irreducible (X - C γ) ∧ (X - C γ).natDegree = 1) ∧
    ((X ^ 2 + C γ * X + C (γ ^ 2)).Monic ∧ Irreducible (X ^ 2 + C γ * X + C (γ ^ 2)) ∧
      (X ^ 2 + C γ * X + C (γ ^ 2)).natDegree = 2) := by
  refine ⟨fun K L _ _ _ _ f r g _ hf hg hprod hL i j => ?_, rfl,
    monic_X_pow_sub_C _ (by norm_num), cubic_irreducible, (degree c_cube).2, not_normal c_cube,
    factor, ⟨monic_X_sub_C _, irreducible_X_sub_C _, natDegree_X_sub_C _⟩,
    quad_monic, quad_irreducible, quad_natDegree⟩
  have hd (i : Fin r) : g i ∣ f.map (algebraMap K L) :=
    hprod ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  obtain ⟨σ, hσ⟩ := step1 hL hf (hg i).1 (hg i).2 (hg j).1 (hg j).2 (hd i) (hd j)
  exact ⟨⟨σ, hσ⟩, by rw [← hσ, natDegree_map]⟩

end Arche.Lessons.First.W7Symmetry.EqualDegrees
