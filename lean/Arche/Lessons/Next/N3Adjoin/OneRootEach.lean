import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.GroupTheory.CosetCover
import Mathlib.RingTheory.IntegralDomain
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic

/-!
# One root of each polynomial is enough, and finite extensions of `ℚ` do not have them

Certifies `fld.adjoin.one-root-each.proof` and `fld.adjoin.never-finite.proof`. Mathlib's theorem of
Isaacs (`Mathlib.FieldTheory.Isaacs`), which contains the first statement, is not used.
-/

namespace Arche.Lessons.Next.N3Adjoin.OneRootEach

open Polynomial IntermediateField Module

section Maps

variable {K E : Type*} [Field K] [Field E] [Algebra K E]

variable (E) in
/-- The field `Ω`: a splitting field of `f` over `E`. -/
abbrev Big (f : K[X]) : Type _ := (f.map (algebraMap K E)).SplittingField

/-- The embedding `σ` of the splitting field `L` maps `θ` into `E ⊆ Ω`. -/
def Lands (f : K[X]) (σ : f.SplittingField →ₐ[K] Big E f) (θ : f.SplittingField) : Prop :=
  ∃ e : E, algebraMap E (Big E f) e = σ θ

/-- There are finitely many embeddings of `L` in `Ω` over `K`: each root of `f` goes to a root of
`f`, and the roots generate `L`. -/
theorem finite_maps {f : K[X]} (hf : f ≠ 0) :
    Finite (f.SplittingField →ₐ[K] Big E f) := by
  have go (σ : f.SplittingField →ₐ[K] Big E f) (x : f.rootSet f.SplittingField) :
      σ x ∈ f.rootSet (Big E f) := by
    rw [mem_rootSet_of_ne hf, aeval_algHom_apply, (mem_rootSet_of_ne hf).mp x.2, map_zero]
  refine Finite.of_injective
    (fun σ (x : f.rootSet f.SplittingField) => (⟨σ x, go σ x⟩ : f.rootSet (Big E f))) ?_
  intro σ τ h
  refine AlgHom.ext_of_adjoin_eq_top (SplittingField.adjoin_rootSet f) fun x hx => ?_
  exact congrArg Subtype.val (congrFun h ⟨x, hx⟩)

/-- Step 1. For each `θ ∈ L` one of the embeddings maps `θ` into `E`. -/
theorem step1 (h : ∀ p : K[X], 0 < p.natDegree → ∃ x : E, aeval x p = 0) (f : K[X])
    (θ : f.SplittingField) : ∃ σ : f.SplittingField →ₐ[K] Big E f, Lands f σ θ := by
  have hθ : IsIntegral K θ := Algebra.IsIntegral.isIntegral θ
  -- the root `θ'` of the minimal polynomial of `θ` in `E`
  obtain ⟨θ', hr⟩ := h (minpoly K θ) (minpoly.natDegree_pos hθ)
  have hr' : aeval (algebraMap E (Big E f) θ') (minpoly K θ) = 0 := by
    rw [aeval_algebraMap_apply, hr, map_zero]
  -- the embedding `K(θ) → E ⊆ Ω`
  let ρ : K⟮θ⟯ →ₐ[K] Big E f := (algHomAdjoinIntegralEquiv K hθ).symm
    ⟨algebraMap E (Big E f) θ', mem_aroots.mpr ⟨minpoly.ne_zero hθ, hr'⟩⟩
  have hρ : ρ (AdjoinSimple.gen K θ) = algebraMap E (Big E f) θ' :=
    algHomAdjoinIntegralEquiv_symm_apply_gen K hθ _
  -- `L` is a splitting field of `f` over `K(θ)`, and `f` splits over `Ω`
  let _ : Algebra K⟮θ⟯ (Big E f) := ρ.toRingHom.toAlgebra
  have hsplit : ((f.map (algebraMap K K⟮θ⟯)).map (algebraMap K⟮θ⟯ (Big E f))).Splits := by
    have h1 := SplittingField.splits (f.map (algebraMap K E))
    have e : (algebraMap K⟮θ⟯ (Big E f)).comp (algebraMap K K⟮θ⟯) = algebraMap K (Big E f) :=
      RingHom.ext fun c => ρ.commutes c
    rw [Polynomial.map_map, e]
    rwa [Polynomial.map_map, ← IsScalarTower.algebraMap_eq] at h1
  let τ : f.SplittingField →ₐ[K⟮θ⟯] Big E f :=
    IsSplittingField.lift f.SplittingField (f.map (algebraMap K K⟮θ⟯)) hsplit
  have hτ (x : K⟮θ⟯) : τ (algebraMap K⟮θ⟯ f.SplittingField x) = ρ x := τ.commutes x
  refine ⟨{ τ.toRingHom with
    commutes' := fun c => ?_ }, θ', ?_⟩
  · exact (hτ (algebraMap K K⟮θ⟯ c)).trans (ρ.commutes c)
  · exact hρ.symm.trans (hτ (AdjoinSimple.gen K θ)).symm

variable (E) in
/-- The set `V_σ` of the elements that `σ` maps into `E` is a subspace of `L` over `K`. -/
noncomputable def V (f : K[X]) (σ : f.SplittingField →ₐ[K] Big E f) : Submodule K f.SplittingField :=
  (LinearMap.range (IsScalarTower.toAlgHom K E (Big E f)).toLinearMap).comap σ.toLinearMap

theorem mem_V {f : K[X]} {σ : f.SplittingField →ₐ[K] Big E f} {θ : f.SplittingField} :
    θ ∈ V E f σ ↔ Lands f σ θ := Iff.rfl

/-- Step 2. If `K` is infinite, one embedding maps all of `L` into `E`, since `L` is not a finite
union of proper subspaces. -/
theorem step2 [Infinite K] (h : ∀ p : K[X], 0 < p.natDegree → ∃ x : E, aeval x p = 0)
    {f : K[X]} (hf : f ≠ 0) :
    ∃ σ : f.SplittingField →ₐ[K] Big E f, ∀ θ, Lands f σ θ := by
  have := finite_maps (E := E) hf
  have := Fintype.ofFinite (f.SplittingField →ₐ[K] Big E f)
  by_contra! hne
  classical
  refine Subspace.biUnion_ne_univ_of_top_notMem (s := Finset.univ.image (V E f)) ?_ ?_
  · intro hm
    obtain ⟨σ, -, hσ⟩ := Finset.mem_image.mp hm
    obtain ⟨θ, hθ⟩ := hne σ
    exact hθ (mem_V.mp (hσ ▸ Submodule.mem_top))
  · refine Set.eq_univ_of_forall fun θ => ?_
    obtain ⟨σ, hσ⟩ := step1 h f θ
    exact Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ σ))) (mem_V.mpr hσ)

/-- Step 3. If `K` is finite, `L` is finite, its nonzero elements are the powers of one `θ`, and the
embedding that maps `θ` into `E` maps all of `L` into `E`. -/
theorem step3 [Finite K] (h : ∀ p : K[X], 0 < p.natDegree → ∃ x : E, aeval x p = 0) (f : K[X]) :
    ∃ σ : f.SplittingField →ₐ[K] Big E f, ∀ θ, Lands f σ θ := by
  have : Finite f.SplittingField := Module.finite_of_finite K
  obtain ⟨θ, hθ⟩ := IsCyclic.exists_generator (α := f.SplittingFieldˣ)
  obtain ⟨σ, e, he⟩ := step1 h f (θ : f.SplittingField)
  refine ⟨σ, fun x => ?_⟩
  by_cases hx : x = 0
  · exact ⟨0, by rw [hx, map_zero, map_zero]⟩
  · obtain ⟨n, hn⟩ := (mem_powers_iff_mem_zpowers.mpr (hθ (Units.mk0 x hx)))
    refine ⟨e ^ n, ?_⟩
    have : x = (θ : f.SplittingField) ^ n := by
      have := congrArg Units.val hn
      simpa using this.symm
    rw [map_pow, he, this, map_pow]

/-- Step 4. Every nonconstant polynomial over `K` is a product of factors of degree 1 over `E`. The
factorisation over `L` is carried by `σ` to `σ(L) ⊆ E`. -/
theorem step4 (h : ∀ p : K[X], 0 < p.natDegree → ∃ x : E, aeval x p = 0) (f : K[X])
    (hf : 0 < f.natDegree) : (f.map (algebraMap K E)).Splits := by
  have hf0 : f ≠ 0 := by rintro rfl; simp at hf
  obtain ⟨σ, hσ⟩ : ∃ σ : f.SplittingField →ₐ[K] Big E f, ∀ θ, Lands f σ θ := by
    rcases finite_or_infinite K with _ | _
    · exact step3 h f
    · exact step2 h hf0
  choose ψ hψ using hσ
  have inj := (algebraMap E (Big E f)).injective
  -- `σ`, read as a map to `E`
  let ψ' : f.SplittingField →+* E :=
    { toFun := ψ
      map_one' := inj (by rw [hψ, map_one, map_one])
      map_zero' := inj (by rw [hψ, map_zero, map_zero])
      map_mul' := fun a b => inj (by rw [hψ, map_mul, map_mul, hψ, hψ])
      map_add' := fun a b => inj (by rw [hψ, map_add, map_add, hψ, hψ]) }
  have e : ψ'.comp (algebraMap K f.SplittingField) = algebraMap K E := RingHom.ext fun c =>
    inj ((hψ _).trans ((σ.commutes c).trans (IsScalarTower.algebraMap_apply K E _ c)))
  have := (SplittingField.splits f).map ψ'
  rwa [Polynomial.map_map, e] at this

/-- Step 5, for an irreducible `g` over `E`: a root `β` in an extension is algebraic over `K`, and
its minimal polynomial over `K` has all its roots in `E`. -/
theorem step5 [Algebra.IsAlgebraic K E]
    (h : ∀ p : K[X], 0 < p.natDegree → ∃ x : E, aeval x p = 0) (g : E[X]) (hg : Irreducible g) :
    ∃ x : E, g.eval x = 0 := by
  have : Fact (Irreducible g) := ⟨hg⟩
  let β : AdjoinRoot g := AdjoinRoot.root g
  have hβ : aeval β g = 0 := by
    rw [aeval_def]; exact AdjoinRoot.eval₂_root g
  have hE : IsIntegral E β := (isAlgebraic_iff_isIntegral).mp ⟨g, hg.ne_zero, hβ⟩
  have hK : IsIntegral K β := isIntegral_trans β hE
  have hs := step4 h (minpoly K β) (minpoly.natDegree_pos hK)
  obtain ⟨x, hx⟩ : β ∈ (algebraMap E (AdjoinRoot g)).range := by
    refine hs.mem_range_of_isRoot (Polynomial.map_ne_zero (minpoly.ne_zero hK)) ?_
    rw [IsRoot, eval_map, eval₂_map, ← IsScalarTower.algebraMap_eq, ← aeval_def, minpoly.aeval]
  refine ⟨x, (algebraMap E (AdjoinRoot g)).injective ?_⟩
  rw [map_zero, ← hβ, ← hx, aeval_algebraMap_apply, coe_aeval_eq_eval]

/-- `fld.adjoin.one-root-each.proof`. If `E/K` is algebraic and every nonconstant polynomial over
`K` has at least one root in `E`, then every nonconstant polynomial over `E` is a product of factors
of degree 1, and `E` is an algebraic closure of `K`. -/
theorem one_root_each [Algebra.IsAlgebraic K E]
    (h : ∀ p : K[X], 0 < p.natDegree → ∃ x : E, aeval x p = 0) :
    (∀ g : E[X], 0 < g.natDegree → g.Splits) ∧ IsAlgClosure K E := by
  have closed : IsAlgClosed E := IsAlgClosed.of_exists_root E fun g _ hg => step5 h g hg
  exact ⟨fun g _ => closed.splits g, ⟨closed, inferInstance⟩⟩

end Maps

/-! ### Finite extensions -/

/-- The argument for any field: an irreducible polynomial of degree larger than `[E : K]` has no
root in `E`, because `K(α)` would be a subspace of too large dimension. -/
theorem too_high {K E : Type*} [Field K] [Field E] [Algebra K E] [FiniteDimensional K E]
    {p : K[X]} (hp : Irreducible p) (hd : finrank K E < p.natDegree) (α : E) :
    aeval α p ≠ 0 := by
  intro h0
  have hα : IsIntegral K α := Algebra.IsIntegral.isIntegral α
  -- the dimension of `K(α)` is the degree of `p`
  have e : finrank K K⟮α⟯ = p.natDegree := by
    rw [adjoin.finrank hα, ← minpoly.eq_of_irreducible hp h0,
      natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.mpr hp.ne_zero))]
  exact absurd ((Submodule.finrank_le K⟮α⟯.toSubmodule).trans_lt hd) (e ▸ lt_irrefl _)

/-- `Xⁿ - 2` is irreducible over `ℚ` by Eisenstein's criterion for the prime number 2. -/
theorem eisenstein {n : ℕ} (hn : 0 < n) : Irreducible (X ^ n - C 2 : ℚ[X]) := by
  have hm : (X ^ n - C 2 : ℤ[X]).Monic := monic_X_pow_sub_C 2 hn.ne'
  have hd : (X ^ n - C 2 : ℤ[X]).natDegree = n := natDegree_X_pow_sub_C _
  have hP : (Ideal.span {(2 : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime two_ne_zero).mpr Int.prime_two
  have hi : Irreducible (X ^ n - C 2 : ℤ[X]) := by
    refine irreducible_of_eisenstein_criterion hP ?_ ?_ ?_ ?_ hm.isPrimitive
    · rw [hm.leadingCoeff, Ideal.mem_span_singleton]; norm_num
    · intro k hk
      rw [degree_X_pow_sub_C hn, Nat.cast_lt] at hk
      rw [coeff_sub, coeff_X_pow, ite_eq_right hk.ne, coeff_C, Ideal.mem_span_singleton]
      split_ifs <;> norm_num
    · rw [degree_X_pow_sub_C hn]; exact_mod_cast hn
    · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, coeff_sub, coeff_X_pow,
        ite_eq_right hn.ne, coeff_C_zero]
      norm_num
  have := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hm.isPrimitive).mp hi
  rwa [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, show Int.castRingHom ℚ 2 = 2 from
    map_ofNat _ 2] at this

/-- `fld.adjoin.never-finite.proof`. A finite extension `E` of `ℚ` has no root of `Xⁿ - 2` for
`n > [E : ℚ]`. So some nonconstant polynomial over `ℚ` has no root in `E`, and `E` is not
algebraically closed. -/
theorem never_finite (E : Type*) [Field E] [Algebra ℚ E] [FiniteDimensional ℚ E] :
    (∀ n, finrank ℚ E < n → ∀ α : E, aeval α (X ^ n - C 2 : ℚ[X]) ≠ 0) ∧
    (∃ f : ℚ[X], 0 < f.natDegree ∧ ∀ α : E, aeval α f ≠ 0) ∧ ¬ IsAlgClosed E := by
  have key : ∀ n, finrank ℚ E < n → ∀ α : E, aeval α (X ^ n - C 2 : ℚ[X]) ≠ 0 := fun n hn α =>
    too_high (eisenstein (Nat.zero_lt_of_lt hn)) (by rwa [natDegree_X_pow_sub_C]) α
  have hf : ∃ f : ℚ[X], 0 < f.natDegree ∧ ∀ α : E, aeval α f ≠ 0 :=
    ⟨X ^ (finrank ℚ E + 1) - C 2, by rw [natDegree_X_pow_sub_C]; omega,
      key _ (Nat.lt_succ_self _)⟩
  refine ⟨key, hf, fun hc => ?_⟩
  obtain ⟨f, hd, hr⟩ := hf
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_aeval_eq_zero E f (natDegree_pos_iff_degree_pos.mp hd).ne'
  exact hr x hx

end Arche.Lessons.Next.N3Adjoin.OneRootEach
