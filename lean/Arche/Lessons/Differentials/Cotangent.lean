import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.LinearAlgebra.Dimension.Basic
import Arche.Lessons.Differentials.Regular

/-!
# The cotangent space of a localisation, and quotients of regular local rings

Auxiliary facts for `ring.differentials.jacobian.proof` and
`ring.differentials.smooth-regular.proof`.
-/

namespace Arche.Lessons.Differentials.Cotangent
open IsLocalRing Module

section Localisation
variable {R : Type*} [CommRing R] (M : Ideal R) [hM : M.IsMaximal]

/-- Elements outside `M` act on `M/M²` by invertible maps, so `M/M² ≅ 𝔪/𝔪²` for the maximal ideal
`𝔪` of `R_M`. The isomorphism respects the action of the fields `R/M ≅ R_M/𝔪`. -/
theorem exists_equiv :
    ∃ (i : R ⧸ M ≃+* ResidueField (Localization.AtPrime M))
      (j : M.Cotangent ≃+ CotangentSpace (Localization.AtPrime M)),
      (∀ c m, j (c • m) = i c • j m) ∧
      ∀ (x : M) (y : maximalIdeal (Localization.AtPrime M)),
        algebraMap R (Localization.AtPrime M) x = y →
          j (M.toCotangent x) = (maximalIdeal (Localization.AtPrime M)).toCotangent y := by
  set S := Localization.AtPrime M
  have mem (x : R) : algebraMap R S x ∈ maximalIdeal S ↔ x ∈ M :=
    IsLocalization.AtPrime.to_map_mem_maximal_iff S M x
  have inv (t : R) (ht : t ∉ M) : ∃ u, 1 - u * t ∈ M := by
    obtain ⟨u, a, ha, h⟩ := hM.exists_inv ht
    exact ⟨u, by rw [← h]; simpa using ha⟩
  have hle : M ≤ (maximalIdeal S).comap (Algebra.ofId R S) := fun x hx => (mem x).mpr hx
  let j₀ : M.Cotangent →ₗ[R] CotangentSpace S := Ideal.mapCotangent M _ (Algebra.ofId R S) hle
  have hj₀ (x : M) (y : maximalIdeal S) (h : algebraMap R S x = y) :
      j₀ (M.toCotangent x) = (maximalIdeal S).toCotangent y := by
    rw [Ideal.mapCotangent_toCotangent]
    exact congrArg _ (Subtype.ext h)
  have inj : Function.Injective j₀ := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨x, rfl⟩ := M.toCotangent_surjective z
    rw [hj₀ x ⟨_, (mem x).mpr x.2⟩ rfl, Ideal.toCotangent_eq_zero] at hz
    replace hz : algebraMap R S x ∈ maximalIdeal S ^ 2 := hz
    rw [← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow,
      IsLocalization.mem_map_algebraMap_iff M.primeCompl] at hz
    obtain ⟨⟨y, s⟩, hy⟩ := hz
    dsimp only at hy
    rw [← map_mul, IsLocalization.eq_iff_exists M.primeCompl] at hy
    obtain ⟨c, hc⟩ := hy
    have ht : (c * s : R) ∉ M := (c * s).2
    have htx : (c * s : R) * x ∈ M ^ 2 := by
      have : (c * s : R) * x = c * y := by rw [← hc]; ring
      rw [this]; exact Ideal.mul_mem_left _ _ y.2
    obtain ⟨u, hu⟩ := inv _ ht
    rw [Ideal.toCotangent_eq_zero]
    have : (x : R) = u * ((c * s : R) * x) + (1 - u * (c * s)) * x := by ring
    rw [this]
    refine add_mem (Ideal.mul_mem_left _ _ htx) ?_
    rw [pow_two]; exact Ideal.mul_mem_mul hu x.2
  have sur : Function.Surjective j₀ := by
    intro z
    obtain ⟨⟨z, hz⟩, rfl⟩ := (maximalIdeal S).toCotangent_surjective z
    obtain ⟨x, s, rfl⟩ := IsLocalization.exists_mk'_eq M.primeCompl z
    have hx : x ∈ M := (IsLocalization.AtPrime.mk'_mem_maximal_iff S M x s).mp hz
    obtain ⟨u, hu⟩ := inv _ s.2
    refine ⟨M.toCotangent ⟨u * x, M.mul_mem_left _ hx⟩, ?_⟩
    rw [hj₀ _ ⟨_, (mem _).mpr (M.mul_mem_left u hx)⟩ rfl, Ideal.toCotangent_eq]
    have : algebraMap R S (u * x) - IsLocalization.mk' S x s =
        -(IsLocalization.mk' S x s * algebraMap R S (1 - u * s)) := by
      have h := IsLocalization.mk'_spec S x s
      rw [map_mul, ← h, map_sub, map_one, map_mul]; ring
    change algebraMap R S (u * x) - IsLocalization.mk' S x s ∈ _
    rw [this, pow_two]
    exact neg_mem (Ideal.mul_mem_mul hz ((mem _).mpr hu))
  let i₀ : R ⧸ M →+* ResidueField S := Ideal.Quotient.lift M ((residue S).comp (algebraMap R S))
    fun a ha => (residue_eq_zero_iff _).mpr ((mem a).mpr ha)
  have hi : Function.Bijective i₀ := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro a ha
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
      exact Ideal.Quotient.eq_zero_iff_mem.mpr ((mem a).mp ((residue_eq_zero_iff _).mp ha))
    · intro z
      obtain ⟨z, rfl⟩ := residue_surjective z
      obtain ⟨x, s, rfl⟩ := IsLocalization.exists_mk'_eq M.primeCompl z
      obtain ⟨u, hu⟩ := inv _ s.2
      refine ⟨Ideal.Quotient.mk M (u * x), ?_⟩
      change residue S (algebraMap R S (u * x)) = _
      rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
      have : algebraMap R S (u * x) - IsLocalization.mk' S x s =
          -(IsLocalization.mk' S x s * algebraMap R S (1 - u * s)) := by
        have h := IsLocalization.mk'_spec S x s
        rw [map_mul, ← h, map_sub, map_one, map_mul]; ring
      rw [this]
      exact neg_mem (Ideal.mul_mem_left _ _ ((mem _).mpr hu))
  refine ⟨RingEquiv.ofBijective i₀ hi, AddEquiv.ofBijective j₀.toAddMonoidHom ⟨inj, sur⟩, ?_, hj₀⟩
  intro c m
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
  change j₀ (c • m) = residue S (algebraMap R S c) • j₀ m
  rw [map_smul, ← ResidueField.algebraMap_eq, algebraMap_smul, algebraMap_smul]

/-- The two cotangent spaces have the same dimension. -/
theorem finrank_eq : finrank (R ⧸ M) M.Cotangent =
    finrank (ResidueField (Localization.AtPrime M)) (CotangentSpace (Localization.AtPrime M)) := by
  obtain ⟨i, j, hij, -⟩ := exists_equiv M
  exact congrArg Cardinal.toNat (rank_eq_of_equiv_equiv i j i.bijective hij)

end Localisation

/-- The dimension of a Noetherian local ring is a natural number. -/
theorem exists_dim (R : Type*) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] :
    ∃ d : ℕ, ringKrullDim R = (d : WithBot ℕ∞) := by
  rw [← maximalIdeal_height_eq_ringKrullDim]
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp
    (Ideal.height_ne_top (maximalIdeal.isMaximal R).ne_top)
  exact ⟨d, by rw [← hd]; rfl⟩

/-- Part (b) of `ring.dimension.regular`: a regular local ring modulo the first `c` of `c + e`
generators of the maximal ideal is regular of dimension `e`. -/
theorem quotient_regular {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] {c e : ℕ}
    (y : Fin c → R) (w : Fin e → R)
    (hgen : Ideal.span (Set.range (Sum.elim y w)) = maximalIdeal R)
    (hdim : ringKrullDim R = ((c + e : ℕ) : WithBot ℕ∞)) :
    IsRegularLocalRing (R ⧸ Ideal.span (Set.range y)) ∧
      ringKrullDim (R ⧸ Ideal.span (Set.range y)) = (e : WithBot ℕ∞) := by
  classical
  set I := Ideal.span (Set.range y) with hI
  have hym : Set.range y ⊆ maximalIdeal R := by
    rintro _ ⟨i, rfl⟩
    rw [← hgen]; exact Ideal.subset_span ⟨.inl i, rfl⟩
  have hIm : I ≤ maximalIdeal R := Ideal.span_le.mpr hym
  have : Nontrivial (R ⧸ I) :=
    Ideal.Quotient.nontrivial_iff.mpr fun h => (maximalIdeal.isMaximal R).ne_top (top_le_iff.mp (h ▸ hIm))
  have : IsLocalRing (R ⧸ I) := .of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  -- the other generators generate the maximal ideal of the quotient
  have hmax : Ideal.span (Set.range fun i => Ideal.Quotient.mk I (w i)) = maximalIdeal (R ⧸ I) := by
    have h1 : (maximalIdeal R).map (Ideal.Quotient.mk I) = maximalIdeal (R ⧸ I) := by
      refine ((isMaximal_iff _).mp ?_)
      exact Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective
        (by rwa [Ideal.mk_ker])
    rw [← h1, ← hgen, Ideal.map_span]
    refine le_antisymm (Ideal.span_mono ?_) (Ideal.span_le.mpr ?_)
    · rintro _ ⟨i, rfl⟩; exact ⟨w i, ⟨.inr i, rfl⟩, rfl⟩
    · rintro _ ⟨_, ⟨i | i, rfl⟩, rfl⟩
      · have : Ideal.Quotient.mk I (y i) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, rfl⟩)
        change Ideal.Quotient.mk I (y i) ∈ _
        rw [this]; exact zero_mem _
      · exact Ideal.subset_span ⟨i, rfl⟩
  have hup : ringKrullDim (R ⧸ I) ≤ (e : WithBot ℕ∞) := by
    refine (Regular.dim_le (R := R ⧸ I)).trans ?_
    exact_mod_cast (Regular.least (R := R ⧸ I)).2 ⟨_, hmax⟩
  have hlow : (e : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ I) := by
    have h := ringKrullDim_le_ringKrullDim_quotient_add_card (Finset.univ.image y)
      (by rw [ringJacobson_eq_maximalIdeal]; simpa using hym)
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, ← hI, hdim] at h
    have hc : (Finset.univ.image y).card ≤ c := Finset.card_image_le.trans (by simp)
    obtain ⟨d, hd⟩ := exists_dim (R ⧸ I)
    rw [hd] at h ⊢
    have h' : c + e ≤ d + (Finset.univ.image y).card := by exact_mod_cast h
    exact_mod_cast (by omega : e ≤ d)
  have heq := le_antisymm hup hlow
  exact ⟨Regular.regular_iff.mpr ⟨e, heq.symm, _, hmax⟩, heq⟩

end Arche.Lessons.Differentials.Cotangent
