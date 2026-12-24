import Arche.Lessons.MissingAlgebra.Parameters.Specialise
import Arche.Lessons.MissingAlgebra.Parameters.ResidueField
import Mathlib.RingTheory.DedekindDomain.IntegralClosure

/-! # Hilbert's irreducibility theorem (`fld.parameter.hilbert`) -/

namespace Arche.Lessons.MissingAlgebra.Parameters.Hilbert

open Polynomial Module Set ThinSets Specialise

/-! ### Splitting fields and multiplied roots -/

section
variable {k E : Type*} [Field k] [Field E] [Algebra k E]

theorem split_C_mul {p : k[X]} {c : k} (hc : c ≠ 0) (h : IsSplittingField k E p) :
    IsSplittingField k E (C c * p) := by
  rw [isSplittingField_iff_intermediateField] at h ⊢
  refine ⟨by rw [Polynomial.map_mul, map_C]; exact h.1.C_mul _, ?_⟩
  rw [← h.2]; congr 1
  ext x; simp [mem_rootSet', hc]

theorem split_scale {p : k[X]} (hp : p ≠ 0) {c : k} (hc : c ≠ 0) (h : IsSplittingField k E p) :
    IsSplittingField k E (scaleRoots p c) := by
  have hc' : algebraMap k E c ≠ 0 := (_root_.map_ne_zero _).2 hc
  have hl : algebraMap k E p.leadingCoeff ≠ 0 := (_root_.map_ne_zero _).2 (leadingCoeff_ne_zero.2 hp)
  rw [isSplittingField_iff_intermediateField] at h ⊢
  refine ⟨by rw [map_scaleRoots _ _ _ hl]; exact h.1.scaleRoots _, ?_⟩
  rw [eq_top_iff, ← h.2, IntermediateField.adjoin_le_iff]
  intro x hx
  have h1 : algebraMap k E c * x ∈ (scaleRoots p c).rootSet E := by
    rw [mem_rootSet_of_ne (scaleRoots_ne_zero hp c)]
    exact scaleRoots_aeval_eq_zero (aeval_eq_zero_of_mem_rootSet hx)
  have h2 : x = algebraMap k E c⁻¹ * (algebraMap k E c * x) := by
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
  rw [h2]
  exact mul_mem (IntermediateField.algebraMap_mem _ _) (IntermediateField.subset_adjoin _ _ h1)

/-- Replacing `F` by the monic polynomial `c₀^{n-1} F(x / c₀)` does not change the splitting
field. -/
theorem split_normalised (φ : ℤ[X] →+* k) {F : ℤ[X][X]} (h : φ F.leadingCoeff ≠ 0) :
    IsSplittingField k E (F.integralNormalization.map φ) ↔ IsSplittingField k E (F.map φ) := by
  have h1 : C (φ F.leadingCoeff) * F.integralNormalization.map φ =
      scaleRoots (F.map φ) (φ F.leadingCoeff) := by
    rw [← map_scaleRoots _ _ _ h, ← integralNormalization_mul_C_leadingCoeff, Polynomial.map_mul,
      map_C, mul_comm]
  have h0 : F.map φ ≠ 0 := fun h2 => h (by
    have := congrArg (fun p : k[X] => p.coeff F.natDegree) h2
    simpa using this)
  constructor
  · intro h2
    have h3 := split_C_mul h h2
    rw [h1] at h3
    simpa [scale_back _ h] using split_scale (scaleRoots_ne_zero h0 _) (inv_ne_zero h) h3
  · intro h2
    have h3 := split_C_mul (inv_ne_zero h) (split_scale h0 h h2)
    rwa [← h1, ← mul_assoc, ← C_mul, inv_mul_cancel₀ h, C_1, one_mul] at h3

end

/-! ### Step 6. Part (b) -/

/-- Integral elements of `L` as elements of the integral closure. -/
theorem lift_roots {A L : Type*} [CommRing A] [Field L] [Algebra A L] (M : Multiset L)
    (h : ∀ x ∈ M, IsIntegral A x) :
    ∃ Z : Multiset (integralClosure A L), Z.map (algebraMap (integralClosure A L) L) = M := by
  induction M using Multiset.induction_on with
  | empty => exact ⟨0, rfl⟩
  | cons x M ih =>
    obtain ⟨Z, hZ⟩ := ih fun y hy => h y (Multiset.mem_cons_of_mem hy)
    exact ⟨⟨x, h x (Multiset.mem_cons_self x M)⟩ ::ₘ Z, by rw [Multiset.map_cons, hZ]; rfl⟩

/-- Some multiple of an element of `K[R]` lies in `A[R]`. -/
theorem multiple_mem {A K L : Type*} [CommRing A] [IsDomain A] [Field K] [Algebra A K]
    [IsFractionRing A K] [Field L] [Algebra K L] [Algebra A L] [IsScalarTower A K L] (R : Set L)
    {x : L} (hx : x ∈ Algebra.adjoin K R) :
    ∃ b : A, b ≠ 0 ∧ algebraMap A L b * x ∈ Algebra.adjoin A R := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact ⟨1, one_ne_zero, by
      rw [map_one, one_mul]; exact Algebra.subset_adjoin hx⟩
  | algebraMap r =>
    obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective A r
    have hq0 := nonZeroDivisors.ne_zero hq
    refine ⟨q, hq0, ?_⟩
    have h1 : algebraMap A K q ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective A K)).2 hq0
    rw [IsScalarTower.algebraMap_apply A K L q, ← map_mul, mul_div_cancel₀ _ h1,
      ← IsScalarTower.algebraMap_apply]
    exact Subalgebra.algebraMap_mem _ _
  | add x y _ _ hx hy =>
    obtain ⟨b, hb, h⟩ := hx
    obtain ⟨b', hb', h'⟩ := hy
    refine ⟨b * b', mul_ne_zero hb hb', ?_⟩
    have := add_mem (mul_mem (Subalgebra.algebraMap_mem (Algebra.adjoin A R) b') h)
      (mul_mem (Subalgebra.algebraMap_mem (Algebra.adjoin A R) b) h')
    convert this using 1
    rw [map_mul]; ring
  | mul x y _ _ hx hy =>
    obtain ⟨b, hb, h⟩ := hx
    obtain ⟨b', hb', h'⟩ := hy
    refine ⟨b * b', mul_ne_zero hb hb', ?_⟩
    convert mul_mem h h' using 1
    rw [map_mul]; ring

/-- The values of a polynomial whose coefficients are polynomials in `t`. -/
theorem spec_map (h : ℚ[X][X]) (a : ℕ) :
    spec (h.map (algebraMap ℚ[X] (RatFunc ℚ))) a = h.map (evalRingHom (a : ℚ)) := by
  ext k
  rw [spec_coeff, coeff_map, coeff_map, RatFunc.eval_algebraMap]
  simp [eval₂_eq_eval_map]

universe u

/-- For a monic polynomial with coefficients in `ℚ[t]` the group of `g(a, x)` is the group over
`ℚ(t)`, outside of a thinly spread set. -/
theorem monic_group (L : Type u) [Field L] [Algebra (RatFunc ℚ) L] {g : ℚ[X][X]} (hg : g.Monic)
    [hs : IsSplittingField (RatFunc ℚ) L (g.map (algebraMap ℚ[X] (RatFunc ℚ)))] :
    ∃ A : Set ℕ, Thin A ∧ ∀ a ∉ A, ∃ (ℓ : Type u) (_ : Field ℓ) (_ : Algebra ℚ ℓ),
      IsSplittingField ℚ ℓ (g.map (evalRingHom (a : ℚ))) ∧
        Nonempty ((ℓ ≃ₐ[ℚ] ℓ) ≃* (L ≃ₐ[RatFunc ℚ] L)) := by
  classical
  let _ : Algebra ℚ[X] L := ((algebraMap (RatFunc ℚ) L).comp
    (algebraMap ℚ[X] (RatFunc ℚ))).toAlgebra
  have : IsScalarTower ℚ[X] (RatFunc ℚ) L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  set gK := g.map (algebraMap ℚ[X] (RatFunc ℚ))
  have : FiniteDimensional (RatFunc ℚ) L := IsSplittingField.finiteDimensional L gK
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap (RatFunc ℚ) L).injective
  have : Normal (RatFunc ℚ) L := Normal.of_isSplittingField gK
  have hgal : IsGalois (RatFunc ℚ) L := ⟨⟩
  let S := integralClosure ℚ[X] L
  have : IsFractionRing S L := integralClosure.isFractionRing_of_finite_extension (RatFunc ℚ) L
  have : Module.Finite ℚ[X] S := IsIntegralClosure.finite ℚ[X] (RatFunc ℚ) L S
  let _ : MulSemiringAction (L ≃ₐ[RatFunc ℚ] L) S :=
    IsIntegralClosure.MulSemiringAction ℚ[X] (RatFunc ℚ) L S
  have : Algebra.IsInvariant ℚ[X] S (L ≃ₐ[RatFunc ℚ] L) :=
    Algebra.isInvariant_of_isGalois ℚ[X] (RatFunc ℚ) L S
  have : SMulCommClass (L ≃ₐ[RatFunc ℚ] L) ℚ[X] S := ⟨fun σ p s =>
    map_smul (galRestrict ℚ[X] (RatFunc ℚ) L S σ) p s⟩
  have hinj : Function.Injective (algebraMap S L) := Subtype.val_injective
  have : FaithfulSMul ℚ[X] S := (faithfulSMul_iff_algebraMap_injective ℚ[X] S).2 (by
    refine Function.Injective.of_comp (f := algebraMap S L) ?_
    exact (algebraMap (RatFunc ℚ) L).injective.comp (IsFractionRing.injective ℚ[X] (RatFunc ℚ)))
  -- the roots `x_i` as elements of `S`
  have hgL : g.map (algebraMap ℚ[X] L) = gK.map (algebraMap (RatFunc ℚ) L) := by
    rw [Polynomial.map_map]; rfl
  have hgLm : (g.map (algebraMap ℚ[X] L)).Monic := hg.map _
  have hsplit : (g.map (algebraMap ℚ[X] L)).Splits := by rw [hgL]; exact hs.splits
  obtain ⟨Z, hZ⟩ := lift_roots (A := ℚ[X]) (g.map (algebraMap ℚ[X] L)).roots fun x hx =>
    ⟨g, hg, by rw [← eval_map]; exact (mem_roots hgLm.ne_zero).1 hx⟩
  have hprod : g.map (algebraMap ℚ[X] S) = (Z.map fun z => X - C z).prod := by
    refine Polynomial.map_injective _ hinj ?_
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq, Polynomial.map_multiset_prod,
      Multiset.map_map, hsplit.eq_prod_roots_of_monic hgLm, ← hZ, Multiset.map_map]
    congr 1
    exact Multiset.map_congr rfl fun z _ => by simp
  -- a primitive element in `ℚ[t][x₁, …, xₙ]`
  obtain ⟨θ₀, hθ₀⟩ := Field.exists_primitive_element (RatFunc ℚ) L
  obtain ⟨b, hb, hbθ⟩ := multiple_mem (A := ℚ[X]) (K := RatFunc ℚ) (gK.rootSet L)
    (x := θ₀) (by rw [hs.adjoin_rootSet]; trivial)
  have hbK : algebraMap ℚ[X] (RatFunc ℚ) b ≠ 0 := RatFunc.algebraMap_ne_zero hb
  have hroots : gK.rootSet L = (algebraMap S L) '' {z | z ∈ Z} := by
    ext x
    rw [rootSet_def, Finset.mem_coe, Multiset.mem_toFinset, aroots_def, ← hgL, ← hZ,
      Multiset.mem_map]
    rfl
  obtain ⟨θ, hθ, hθe⟩ : ∃ θ ∈ Algebra.adjoin ℚ[X] {z | z ∈ Z},
      algebraMap S L θ = algebraMap ℚ[X] L b * θ₀ := by
    have h1 := AlgHom.map_adjoin (IsScalarTower.toAlgHom ℚ[X] S L) {z | z ∈ Z}
    rw [IsScalarTower.coe_toAlgHom', ← hroots] at h1
    rw [← h1] at hbθ
    exact hbθ
  have hprim : IntermediateField.adjoin (RatFunc ℚ) {algebraMap S L θ} = ⊤ := by
    rw [eq_top_iff, ← hθ₀, IntermediateField.adjoin_simple_le_iff]
    have h1 : θ₀ = algebraMap (RatFunc ℚ) L (algebraMap ℚ[X] (RatFunc ℚ) b)⁻¹ *
        algebraMap S L θ := by
      rw [hθe, IsScalarTower.algebraMap_apply ℚ[X] (RatFunc ℚ) L, ← mul_assoc, ← map_mul,
        inv_mul_cancel₀ hbK, map_one, one_mul]
    rw [h1]
    exact mul_mem (IntermediateField.algebraMap_mem _ _)
      (IntermediateField.mem_adjoin_simple_self _ _)
  -- its minimal polynomial
  have hint : IsIntegral ℚ[X] θ := Algebra.IsIntegral.isIntegral θ
  have hmin : minpoly (RatFunc ℚ) (algebraMap S L θ) =
      (minpoly ℚ[X] θ).map (algebraMap ℚ[X] (RatFunc ℚ)) :=
    minpoly.isIntegrallyClosed_eq_field_fractions (RatFunc ℚ) L hint
  have hintK : IsIntegral (RatFunc ℚ) (algebraMap S L θ) := Algebra.IsIntegral.isIntegral _
  have hdeg : (minpoly ℚ[X] θ).natDegree = Nat.card (L ≃ₐ[RatFunc ℚ] L) := by
    rw [IsGalois.card_aut_eq_finrank, ← IntermediateField.finrank_top', ← hprim,
      IntermediateField.adjoin.finrank hintK, hmin, (minpoly.monic hint).natDegree_map]
  -- it stays irreducible for almost all `a`
  obtain ⟨A, hA, h⟩ := Specialise.irreducible (minpoly.irreducible hintK)
  refine ⟨A, hA, fun a ha => ?_⟩
  have hirr := (h a ha).2.2
  rw [hmin, spec_map] at hirr
  exact ResidueField.same_group (G := L ≃ₐ[RatFunc ℚ] L) (evalRingHom (a : ℚ))
    (fun q => ⟨C q, by simp⟩) hprod hθ (minpoly.aeval _ _) (minpoly.monic hint) hdeg hirr

/-- `fld.parameter.hilbert.proof`, Step 6: part (b) of `fld.parameter.hilbert`. It holds for all
`f ≠ 0`, not only for nonconstant ones. -/
theorem group {f : (RatFunc ℚ)[X]} (hf : f ≠ 0) (L : Type u) [Field L] [Algebra (RatFunc ℚ) L]
    [hs : IsSplittingField (RatFunc ℚ) L f] : ∃ A : Set ℕ, Thin A ∧
      ∀ a ∉ A, Defined f a ∧ (spec f a).natDegree = f.natDegree ∧
        Nonempty ((spec f a).Gal ≃* (L ≃ₐ[RatFunc ℚ] L)) := by
  obtain ⟨m, hm, F, hF⟩ := clear f
  obtain ⟨B, hB, h⟩ := spec_eq hf hm hF
  have hι : ι m ≠ 0 := (map_ne_zero_iff _ ι_injective).2 hm
  have hF0 : F ≠ 0 := by
    rintro rfl
    rw [Polynomial.map_zero] at hF
    exact mul_ne_zero (C_ne_zero.2 hι) hf hF.symm
  have hc : ι F.leadingCoeff ≠ 0 := (map_ne_zero_iff _ ι_injective).2 (leadingCoeff_ne_zero.2 hF0)
  let g : ℚ[X][X] := F.integralNormalization.map (mapRingHom (Int.castRingHom ℚ))
  have hg : g.Monic := (monic_integralNormalization hF0).map _
  have hsg : IsSplittingField (RatFunc ℚ) L (g.map (algebraMap ℚ[X] (RatFunc ℚ))) := by
    rw [Polynomial.map_map]
    refine (split_normalised ι hc).2 ?_
    rw [hF]; exact split_C_mul hι hs
  obtain ⟨A, hA, h'⟩ := monic_group L hg
  refine ⟨_, hA.union (thin_finite hB), fun a ha => ?_⟩
  simp only [mem_union, not_or] at ha
  obtain ⟨h1, h2, h3, h4, h5⟩ := h a ha.2
  obtain ⟨ℓ, _, _, hℓ, ⟨e⟩⟩ := h' a ha.1
  have h6 : (evalRingHom (a : ℚ)).comp (mapRingHom (Int.castRingHom ℚ)) = ev a :=
    RingHom.ext fun p => (ev_eq a p).symm
  rw [Polynomial.map_map, h6, split_normalised (ev a) h3, h4] at hℓ
  have h7 : IsSplittingField ℚ ℓ (spec f a) := by
    have := split_C_mul (inv_ne_zero h2) hℓ
    rwa [← mul_assoc, ← C_mul, inv_mul_cancel₀ h2, C_1, one_mul] at this
  exact ⟨h1, h5, ⟨(AlgEquiv.autCongr (IsSplittingField.algEquiv ℓ (spec f a)).symm).trans e⟩⟩

/-- `fld.parameter.hilbert.proof`: Hilbert's irreducibility theorem with the bound of Dörge. Finite
unions of thinly spread sets are thinly spread, and infinitely many positive integers lie outside of
such a set. For all positive integers `a` outside of a thinly spread set, `f(a, x)` is defined, has
the same degree and (a) is irreducible, if `f` is, (b) has the Galois group of `f`. So each finite
group that is the group of a Galois extension of `ℚ(t)` is the group of one of `ℚ`. -/
theorem hilbert :
    ((∀ (s : Finset ℕ) (A : ℕ → Set ℕ), (∀ i ∈ s, Thin (A i)) → Thin (⋃ i ∈ s, A i)) ∧
      ∀ A, Thin A → {a : ℕ | 0 < a ∧ a ∉ A}.Infinite) ∧
    (∀ f : (RatFunc ℚ)[X], Irreducible f → ∃ A, Thin A ∧ ∀ a, 0 < a → a ∉ A →
      Defined f a ∧ (spec f a).natDegree = f.natDegree ∧ Irreducible (spec f a)) ∧
    (∀ f : (RatFunc ℚ)[X], f.natDegree ≠ 0 → ∀ (L : Type u) [Field L] [Algebra (RatFunc ℚ) L]
      [IsSplittingField (RatFunc ℚ) L f], ∃ A, Thin A ∧ ∀ a, 0 < a → a ∉ A →
        Defined f a ∧ (spec f a).natDegree = f.natDegree ∧
          Nonempty ((spec f a).Gal ≃* (L ≃ₐ[RatFunc ℚ] L))) ∧
    ∀ (G : Type*) [Group G] [Finite G], (∃ (L : Type u) (_ : Field L) (_ : Algebra (RatFunc ℚ) L),
        FiniteDimensional (RatFunc ℚ) L ∧ IsGalois (RatFunc ℚ) L ∧
          Nonempty ((L ≃ₐ[RatFunc ℚ] L) ≃* G)) →
      ∃ (ℓ : Type) (_ : Field ℓ) (_ : Algebra ℚ ℓ), FiniteDimensional ℚ ℓ ∧ IsGalois ℚ ℓ ∧
        Nonempty ((ℓ ≃ₐ[ℚ] ℓ) ≃* G) := by
  refine ⟨⟨fun s A => thin_iUnion s A, fun A hA => hA.infinite_compl⟩, fun f hf => ?_,
    fun f hf L _ _ _ => ?_, ?_⟩
  · obtain ⟨A, hA, h⟩ := Specialise.irreducible hf
    exact ⟨A, hA, fun a _ ha => h a ha⟩
  · obtain ⟨A, hA, h⟩ := group (by rintro rfl; exact hf natDegree_zero) L (f := f)
    exact ⟨A, hA, fun a _ ha => h a ha⟩
  · rintro G _ _ ⟨L, _, _, _, _, ⟨e⟩⟩
    obtain ⟨p, hp, hs⟩ := IsGalois.is_separable_splitting_field (RatFunc ℚ) L
    obtain ⟨A, hA, h⟩ := group hp.ne_zero L
    obtain ⟨a, -, ha⟩ := hA.infinite_compl.nonempty
    obtain ⟨-, -, ⟨e'⟩⟩ := h a ha
    exact ⟨(spec p a).SplittingField, inferInstance, inferInstance, inferInstance,
      IsGalois.mk, ⟨e'.trans e⟩⟩

end Arche.Lessons.MissingAlgebra.Parameters.Hilbert
