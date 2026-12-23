import Arche.Lessons.PadicAnalysis.ExtensionValue
import Arche.Lessons.Valuations.Extension
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.FieldTheory.Normal.Closure

open Finset Polynomial IntermediateField Module
namespace Arche.Lessons.PadicAnalysis.Extension
open ExtensionValue

variable (p : ℕ) [hp : Fact p.Prime]

/-- Steps 1 to 3 for the integral closure `S` of `ℤ_p` in `L`, which is a Dedekind domain and a
finitely generated `ℤ_p`-module. -/
lemma existence (L : Type*) [Field L] [Algebra ℚ_[p] L] [FiniteDimensional ℚ_[p] L] :
    ∃ f : AbsoluteValue L ℝ, Extends p f ∧ (∀ g, Extends p g → g = f) ∧
      ∀ x, f x ≤ 1 ↔ ((algebraMap ℚ_[p] L).comp (algebraMap ℤ_[p] ℚ_[p])).IsIntegralElem x := by
  let : Algebra ℤ_[p] L := ((algebraMap ℚ_[p] L).comp (algebraMap ℤ_[p] ℚ_[p])).toAlgebra
  have : IsScalarTower ℤ_[p] ℚ_[p] L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let S := integralClosure ℤ_[p] L
  obtain ⟨⟨fin, ded, frac⟩, -⟩ := Valuations.Extension.extension.{0, 0, _, _, 0} ℤ_[p] ℚ_[p] L S
  obtain ⟨f, hf, uniq, ring⟩ := exists_unique p S L
  refine ⟨f, hf, uniq, fun x => (ring x).trans ?_⟩
  exact ⟨fun ⟨s, hs⟩ => hs ▸ s.2, fun h => ⟨⟨x, h⟩, rfl⟩⟩

variable {p} in
/-- An extension of the absolute value can be restricted along a homomorphism over `ℚ_p`. -/
lemma extends_comp {L L' : Type*} [Field L] [Algebra ℚ_[p] L] [Field L'] [Algebra ℚ_[p] L']
    {g : AbsoluteValue L' ℝ} (hg : Extends p g) (σ : L →ₐ[ℚ_[p]] L') :
    Extends p (g.comp (f := σ.toRingHom) σ.injective) := fun a => by
  change g (σ (algebraMap ℚ_[p] L a)) = _
  rw [σ.commutes, hg]

/-- Step 4. Let `L'` be a normal extension that contains `L`. An automorphism of `L'` preserves the
absolute value, because there is only one, and `N(x)` is a product of `n` conjugates of `x`. -/
lemma formula {L : Type*} (L' : Type*) [Field L] [Algebra ℚ_[p] L] [FiniteDimensional ℚ_[p] L]
    [Field L'] [Algebra ℚ_[p] L'] [FiniteDimensional ℚ_[p] L'] [Normal ℚ_[p] L'] [Algebra L L']
    [IsScalarTower ℚ_[p] L L'] {f : AbsoluteValue L ℝ} (hf : Extends p f) (x : L) :
    ‖Algebra.norm ℚ_[p] x‖ = f x ^ finrank ℚ_[p] L := by
  obtain ⟨f', hf', uniq', -⟩ := existence p L'
  obtain ⟨_, -, uniq, -⟩ := existence p L
  -- the restriction of the absolute value of `L'`
  have restrict (y : L) : f' (algebraMap L L' y) = f y := by
    rw [uniq f hf, ← uniq _ (extends_comp hf' (IsScalarTower.toAlgHom ℚ_[p] L L'))]
    rfl
  have conj (σ : L' ≃ₐ[ℚ_[p]] L') (y : L') : f' (σ y) = f' y :=
    DFunLike.congr_fun (uniq' _ (extends_comp hf' σ.toAlgHom)) y
  have min : minpoly ℚ_[p] (algebraMap L L' x) = minpoly ℚ_[p] x :=
    minpoly.algebraMap_eq (algebraMap L L').injective x
  have splits : ((minpoly ℚ_[p] x).map (algebraMap ℚ_[p] L')).Splits :=
    min ▸ Normal.splits ‹_› (algebraMap L L' x)
  have int : IsIntegral ℚ_[p] x := Algebra.IsIntegral.isIntegral x
  have card : ((minpoly ℚ_[p] x).aroots L').card = finrank ℚ_[p] ℚ_[p]⟮x⟯ := by
    rw [adjoin.finrank int, aroots, ← splits.natDegree_eq_card_roots, natDegree_map]
  have same : ∀ r ∈ ((minpoly ℚ_[p] x).aroots L').map f', r = f x := by
    intro r hr
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hr
    rw [← min, ← isConjRoot_iff_mem_minpoly_aroots (Algebra.IsIntegral.isIntegral _),
      isConjRoot_iff_exists_algEquiv] at hy
    obtain ⟨σ, hσ⟩ := hy
    rw [← restrict, ← hσ, conj]
  have prod : f' ((minpoly ℚ_[p] x).aroots L').prod = f x ^ finrank ℚ_[p] ℚ_[p]⟮x⟯ := by
    rw [map_multiset_prod, Multiset.eq_replicate_of_mem same, Multiset.prod_replicate,
      Multiset.card_map, card]
  have product : algebraMap ℚ_[p] L' (Algebra.norm ℚ_[p] x) =
      ((minpoly ℚ_[p] x).aroots L').prod ^ finrank ℚ_[p]⟮x⟯ L :=
    Algebra.norm_eq_prod_roots L' splits
  have degree : finrank ℚ_[p] ℚ_[p]⟮x⟯ * finrank ℚ_[p]⟮x⟯ L = finrank ℚ_[p] L :=
    Module.finrank_mul_finrank ℚ_[p] ℚ_[p]⟮x⟯ L
  rw [← hf', product, map_pow, prod, ← pow_mul, degree]

/-- nt.padic-analysis.extension.proof. Let `L` be an extension of `ℚ_p` of finite degree `n`. There is
exactly one absolute value on `L` that extends the one of `ℚ_p`. It is the `n`-th root of the size of
the determinant of the multiplication by `x`, and its ring is the integral closure of `ℤ_p` in `L`. -/
theorem extension (p : ℕ) [Fact p.Prime] (L : Type*) [Field L] [Algebra ℚ_[p] L]
    [FiniteDimensional ℚ_[p] L] :
    ∃ f : AbsoluteValue L ℝ, (∀ a : ℚ_[p], f (algebraMap ℚ_[p] L a) = ‖a‖) ∧
      (∀ g : AbsoluteValue L ℝ, (∀ a : ℚ_[p], g (algebraMap ℚ_[p] L a) = ‖a‖) → g = f) ∧
      (∀ x, f x = ‖LinearMap.det (LinearMap.mulLeft ℚ_[p] x)‖ ^ ((1:ℝ) / finrank ℚ_[p] L)) ∧
      ∀ x, f x ≤ 1 ↔ ((algebraMap ℚ_[p] L).comp (algebraMap ℤ_[p] ℚ_[p])).IsIntegralElem x := by
  obtain ⟨f, hf, uniq, ring⟩ := existence p L
  refine ⟨f, hf, uniq, fun x => ?_, ring⟩
  have n0 : finrank ℚ_[p] L ≠ 0 := finrank_pos.ne'
  have := formula p (normalClosure ℚ_[p] L (AlgebraicClosure L)) hf x
  rw [Algebra.norm_apply] at this
  change ‖LinearMap.det (LinearMap.mulLeft ℚ_[p] x)‖ = _ at this
  rw [this, one_div, Real.pow_rpow_inv_natCast (f.nonneg _) n0]

end Arche.Lessons.PadicAnalysis.Extension
