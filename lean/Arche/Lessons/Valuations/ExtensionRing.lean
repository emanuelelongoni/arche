import Arche.Lessons.Galois.Independence
import Arche.Lessons.CommutativeRings.GoingUp

/-! The integral closure of a Dedekind domain in a finite separable extension. -/

namespace Arche.Lessons.Valuations.Extension
open Module
open scoped nonZeroDivisors

section trace
variable (K L : Type*) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]

/-- A normal closure of `L` over `K`. -/
abbrev Closure : Type _ := IntermediateField.normalClosure K L (AlgebraicClosure L)

/-- Step 1. There are `n` embeddings, because `L` is separable. -/
lemma card_embeddings [Algebra.IsSeparable K L] :
    Fintype.card (L →ₐ[K] Closure K L) = finrank K L := by
  rw [← Nat.card_eq_fintype_card]
  exact AlgHom.natCard_of_splits K L _ fun x => IsNormalClosure.splits x

/-- Step 1. The trace `Tr(x) = ∑ σ_i(x)`, a linear map to `K` different from `0`. -/
lemma exists_trace [Algebra.IsSeparable K L] :
    ∃ T : L →ₗ[K] K, T ≠ 0 ∧
      ∀ x, algebraMap K (Closure K L) (T x) = ∑ σ : L →ₐ[K] Closure K L, σ x := by
  let N := Closure K L
  let S : L →ₗ[K] N := ∑ σ : L →ₐ[K] N, σ.toLinearMap
  have hS (x : L) : S x = ∑ σ : L →ₐ[K] N, σ x := by simp [S, LinearMap.sum_apply]
  -- The automorphisms of the normal closure permute the embeddings.
  have fixed (x : L) : ∃ y : K, algebraMap K N y = S x := by
    refine (IsGalois.mem_range_algebraMap_iff_fixed (F := K) (S x)).mpr fun τ => ?_
    rw [hS, map_sum]
    exact Fintype.sum_equiv (AlgEquiv.refl.arrowCongr τ) _ _ fun σ => by simp
  choose T hT using fixed
  have inj := (algebraMap K N).injective
  let T' : L →ₗ[K] K := ⟨⟨T, fun x y => inj (by simp [hT])⟩, fun a x => inj (by
    rw [hT, map_smul, RingHom.id_apply, smul_eq_mul, map_mul, hT, Algebra.smul_def])⟩
  refine ⟨T', fun h => ?_, fun x => (hT x).trans (hS x)⟩
  -- The embeddings are independent, so their sum is not `0`.
  have := Galois.Independence.characters (fun σ : L →ₐ[K] N => (σ : L →* N))
    (fun σ τ e => AlgHom.ext fun x => DFunLike.congr_fun e x) Finset.univ (fun _ => 1) fun x => by
      have : S x = 0 := by rw [← hT]; exact (congrArg _ (LinearMap.congr_fun h x)).trans (map_zero _)
      rw [hS] at this
      simpa using this
  exact one_ne_zero (this (IsScalarTower.toAlgHom K L N) (Finset.mem_univ _))

end trace

variable (R K L S : Type*) [CommRing R] [Field K] [Algebra R K] [IsFractionRing R K]
  [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L]

/-- Step 1. `Tr(S) ⊆ R`: the `σ_i(x)` are integral over `R`, and `R` is integrally closed. -/
lemma trace_integral [IsDomain R] [IsIntegrallyClosed R] [FiniteDimensional K L] (T : L →ₗ[K] K)
    (hT : ∀ x, algebraMap K (Closure K L) (T x) = ∑ σ : L →ₐ[K] Closure K L, σ x)
    (x : L) (hx : IsIntegral R x) : ∃ r : R, algebraMap R K r = T x := by
  have : IsIntegral R (algebraMap K (Closure K L) (T x)) := by
    rw [hT]
    exact IsIntegral.sum _ fun σ _ => hx.map (σ.restrictScalars R)
  exact IsIntegrallyClosed.isIntegral_iff.mp
    (isIntegral_algebraMap_iff.mp this)

/-- Step 2. A multiple `d x` with `d ≠ 0` in `R` is integral over `R`. -/
lemma integral_multiple [IsDomain R] [FiniteDimensional K L] (x : L) :
    ∃ d : R, d ≠ 0 ∧ IsIntegral R (algebraMap R L d * x) := by
  have : Algebra.IsAlgebraic R K := IsLocalization.isAlgebraic K R⁰
  have : Algebra.IsAlgebraic R L := Algebra.IsAlgebraic.trans R K L
  obtain ⟨d, hd, h⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := R) x).exists_integral_multiple
  exact ⟨d, hd, by rwa [Algebra.smul_def] at h⟩

variable [CommRing S] [Algebra R S] [Algebra S L] [IsScalarTower R S L] [IsIntegralClosure S R L]

/-- Step 2. `L` is the field of fractions of `S`. -/
lemma fraction_ring [IsDomain R] [FiniteDimensional K L] : IsFractionRing S L := by
  have inj := IsIntegralClosure.algebraMap_injective S R L
  have : IsDomain S := inj.isDomain (algebraMap S L)
  have injR : Function.Injective (algebraMap R L) := by
    rw [IsScalarTower.algebraMap_eq R K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective R K)
  refine (isLocalization_iff S⁰ L).mpr ⟨fun y => ?_, fun x => ?_, fun {x y} e => ⟨1, by rw [inj e]⟩⟩
  · exact isUnit_iff_ne_zero.mpr fun h => nonZeroDivisors.ne_zero y.2 (inj (h.trans (map_zero _).symm))
  · obtain ⟨d, d0, hd⟩ := integral_multiple R K L x
    obtain ⟨s, hs⟩ := (IsIntegralClosure.isIntegral_iff (A := S)).mp hd
    have dS : algebraMap R S d ≠ 0 := fun h => d0 (injR (by
      rw [IsScalarTower.algebraMap_apply R S L, h, map_zero, map_zero]))
    exact ⟨(s, ⟨algebraMap R S d, mem_nonZeroDivisors_of_ne_zero dS⟩), by
      rw [hs, ← IsScalarTower.algebraMap_apply, mul_comm]⟩

/-- Step 2. `S` lies in the module `∑ R c_j` of the dual basis, so it is finitely generated. -/
lemma finite [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R] [FiniteDimensional K L]
    [Algebra.IsSeparable K L] : Module.Finite R S := by
  obtain ⟨T, T0, hT⟩ := exists_trace K L
  -- A basis of `L` over `K` in `S`.
  let b₀ := Module.finBasis K L
  choose d d0 hd using fun i => integral_multiple R K L (b₀ i)
  have dK (i) : algebraMap R K (d i) ≠ 0 := by simpa using d0 i
  let b := b₀.unitsSMul fun i => Units.mk0 _ (dK i)
  have hb (i) : IsIntegral R (b i) := by
    have : b i = algebraMap R L (d i) * b₀ i := by
      rw [Basis.unitsSMul_apply, Units.smul_def, Units.val_mk0, Algebra.smul_def,
        ← IsScalarTower.algebraMap_apply]
    rw [this]; exact hd i
  -- The bilinear map `Tr(x y)` is nondegenerate.
  let B : LinearMap.BilinForm K L := (LinearMap.mul K L).compr₂ T
  have hB (x y : L) : B x y = T (x * y) := rfl
  obtain ⟨z, hz⟩ : ∃ z, T z ≠ 0 := by
    by_contra! h; exact T0 (LinearMap.ext h)
  have nondeg : B.Nondegenerate := by
    have left (x : L) (h : ∀ y, B x y = 0) : x = 0 := by
      by_contra x0
      apply hz
      have := h (x⁻¹ * z)
      rwa [hB, mul_inv_cancel_left₀ x0] at this
    exact ⟨left, fun x h => left x fun y => by rw [hB, mul_comm, ← hB]; exact h y⟩
  let c := B.dualBasis nondeg b
  -- The coordinates of `x ∈ S` are `Tr(b_i x) ∈ R`.
  have coord (x : S) : algebraMap S L x ∈ Submodule.span R (Set.range c) := by
    rw [← c.sum_repr (algebraMap S L x)]
    refine Submodule.sum_mem _ fun i _ => ?_
    obtain ⟨r, hr⟩ := trace_integral R K L T hT (algebraMap S L x * b i)
      ((IsIntegralClosure.isIntegral_iff (A := S).mpr ⟨x, rfl⟩).mul (hb i))
    rw [LinearMap.BilinForm.dualBasis_repr_apply, hB, ← hr, algebraMap_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have : Module.Finite R (Submodule.span R (Set.range c)) :=
    Module.Finite.iff_fg.mpr (Submodule.fg_span (Set.finite_range c))
  let f : S →ₗ[R] Submodule.span R (Set.range c) :=
    (IsScalarTower.toAlgHom R S L).toLinearMap.codRestrict _ coord
  exact Module.Finite.of_injective f fun x y e =>
    IsIntegralClosure.algebraMap_injective S R L (congrArg Subtype.val e)

/-- Step 2. The equation of least degree of `x ≠ 0` has `a_0 ≠ 0`, and `a_0 ∈ Q ∩ R`. -/
lemma meets [IsDomain R] [IsDomain S] [Algebra.IsIntegral R S] (Q : Ideal S)
    (hQ : Q ≠ ⊥) : Q.under R ≠ ⊥ := by
  classical
  obtain ⟨x, hx, x0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hQ
  have ex : ∃ n, ∃ p : Polynomial R, p.Monic ∧ p.aeval x = 0 ∧ p.natDegree = n := by
    obtain ⟨p, hp, h⟩ := Algebra.IsIntegral.isIntegral (R := R) x
    exact ⟨_, p, hp, h, rfl⟩
  obtain ⟨p, hp, h, hn⟩ := Nat.find_spec ex
  have eq : x * (p.divX.aeval x) + algebraMap R S (p.coeff 0) = 0 := by
    rw [← p.X_mul_divX_add, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at h
    exact h
  have p0 : p.coeff 0 ≠ 0 := by
    intro h0
    rw [h0, map_zero, add_zero] at eq
    have deg : p.natDegree ≠ 0 := by
      intro h'
      rw [hp.natDegree_eq_zero.mp h'] at h0
      simp at h0
    refine Nat.find_min ex (m := p.divX.natDegree) ?_
      ⟨p.divX, ?_, (mul_eq_zero.mp eq).resolve_left x0, rfl⟩
    · rw [← hn, Polynomial.natDegree_divX_eq_natDegree_tsub_one]; omega
    · rw [Polynomial.Monic, Polynomial.leadingCoeff, Polynomial.natDegree_divX_eq_natDegree_tsub_one,
        Polynomial.coeff_divX, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr deg)]
      exact hp
  refine fun hbot => p0 (Ideal.mem_bot.mp (hbot ▸ ?_))
  change algebraMap R S (p.coeff 0) ∈ Q
  rw [eq_neg_of_add_eq_zero_right eq]
  exact neg_mem (Q.mul_mem_right _ hx)

/-- Step 2. Part (a). -/
lemma partA [IsDedekindDomain R] [FiniteDimensional K L] [Algebra.IsSeparable K L] :
    Module.Finite R S ∧ IsDedekindDomain S ∧ IsFractionRing S L := by
  have inj := IsIntegralClosure.algebraMap_injective S R L
  have dom : IsDomain S := inj.isDomain (algebraMap S L)
  have int : Algebra.IsIntegral R S := IsIntegralClosure.isIntegral_algebra R L
  have fin := finite R K L S
  have frac := fraction_ring R K L S
  have injR : Function.Injective (algebraMap R S) := by
    have h : Function.Injective (algebraMap R L) := by
      rw [IsScalarTower.algebraMap_eq R K L]
      exact (algebraMap K L).injective.comp (IsFractionRing.injective R K)
    rw [IsScalarTower.algebraMap_eq R S L, RingHom.coe_comp] at h
    exact h.of_comp
  refine ⟨fin, (isDedekindDomain_iff S L).mpr ⟨dom, IsNoetherianRing.of_finite R S,
    ⟨fun {Q} hQ prime => ?_⟩, fun {x} hx => ?_⟩, frac⟩
  · have max : (Q.under R).IsMaximal :=
      (inferInstance : (Q.under R).IsPrime).isMaximal (meets R S Q hQ)
    exact ((CommutativeRings.GoingUp.certificate injR).2.1 Q prime).mpr max
  · exact (IsIntegralClosure.isIntegral_iff (R := R)).mp (isIntegral_trans (R := R) x hx)

end Arche.Lessons.Valuations.Extension
