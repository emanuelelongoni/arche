import Arche.Lessons.Schemes.Functor
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
The plane without its origin, for the atom `x.geo.schemes.punctured-plane.solution`.
-/

namespace Arche.Lessons.Schemes.PuncturedPlane

open AlgebraicGeometry CategoryTheory TopologicalSpace MvPolynomial Defs

universe u

section Restriction

variable {R : CommRingCat.{u}}

/-- The restriction `R → 𝒪(V)` for an open subset `V` of `Spec R`. -/
noncomputable def rest (V : (Spec R).Opens) : R →+* Γ(Spec R, V) := algebraMap R Γ(Spec R, V)

theorem res_rest {V W : (Spec R).Opens} (h : W ≤ V) (p : R) : res h (rest V p) = rest W p := by
  unfold rest
  rw [IsAffineOpen.algebraMap_Spec_obj, IsAffineOpen.algebraMap_Spec_obj]
  exact res_res le_top h _

/-- The sections over `V` as an algebra over `R`, by the restriction. -/
@[reducible] noncomputable def sectionsAlgebra (V : (Spec R).Opens) : Algebra R Γ(Spec R, V) :=
  inferInstance

/-- The open set `D(f)`. -/
def basic (f : R) : (Spec R).Opens := PrimeSpectrum.basicOpen f

set_option backward.isDefEq.respectTransparency.types false in
/-- The sections over `D(f)` are the ring of fractions `R_f`. -/
theorem sections_basic (f : R) :
    let _ := sectionsAlgebra (basic f)
    IsLocalization.Away f Γ(Spec R, basic f) :=
  (inferInstance : IsLocalization.Away f Γ(Spec R, PrimeSpectrum.basicOpen f))

/-- If `R` is a domain, an element is determined by its restriction to `D(f)`. -/
theorem rest_injective [IsDomain R] (f : R) (hf : f ≠ 0) : Function.Injective (rest (basic f)) := by
  let _ := sectionsAlgebra (basic f)
  have := sections_basic f
  exact IsLocalization.injective (M := Submonoid.powers f) Γ(Spec R, basic f)
    (powers_le_nonZeroDivisors_of_noZeroDivisors hf)

/-- A section over `D(f)` is a fraction `p / f ^ m`. -/
theorem fraction (f : R) (s : Γ(Spec R, basic f)) :
    ∃ (p : R) (m : ℕ), s * rest (basic f) f ^ m = rest (basic f) p := by
  let _ := sectionsAlgebra (basic f)
  have := sections_basic f
  obtain ⟨⟨p, _, m, rfl⟩, h⟩ := IsLocalization.surj (Submonoid.powers f) s
  exact ⟨p, m, by rw [← map_pow]; exact h⟩

/-- `f` is invertible on `D(f)`. -/
theorem rest_unit (f : R) : IsUnit (rest (basic f) f) := by
  let _ := sectionsAlgebra (basic f)
  have := sections_basic f
  exact IsLocalization.map_units Γ(Spec R, basic f) (⟨f, 1, pow_one f⟩ : Submonoid.powers f)

/-- Step 1. A section over `D(f) ∪ D(g)` consists of a fraction `p / fᵐ` and a fraction `q / gⁿ`
that are equal on `D(fg)`, so `p gⁿ = q fᵐ`. If both are equal to `r ∈ R`, the section is the
restriction of `r`. -/
theorem two_fractions [IsDomain R] (f g : R) (hf : f ≠ 0) (hg : g ≠ 0)
    (s : Γ(Spec R, basic f ⊔ basic g)) :
    ∃ (p q : R) (m n : ℕ), p * g ^ n = q * f ^ m ∧
      ∀ r : R, p = f ^ m * r → q = r * g ^ n → rest (basic f ⊔ basic g) r = s := by
  have lf : basic f ≤ basic f ⊔ basic g := le_sup_left
  have lg : basic g ≤ basic f ⊔ basic g := le_sup_right
  obtain ⟨p, m, hp⟩ := fraction f (res lf s)
  obtain ⟨q, n, hq⟩ := fraction g (res lg s)
  refine ⟨p, q, m, n, ?_, fun r pr qr => ?_⟩
  · have W0 : basic (f * g) ≤ basic f := PrimeSpectrum.basicOpen_mul_le_left _ _
    have W1 : basic (f * g) ≤ basic g := PrimeSpectrum.basicOpen_mul_le_right _ _
    apply rest_injective (f * g) (mul_ne_zero hf hg)
    have hp := congrArg (res W0) hp
    have hq := congrArg (res W1) hq
    rw [map_mul, map_pow, res_res, res_rest, res_rest] at hp hq
    rw [map_mul, map_mul, map_pow, map_pow, ← hp, ← hq]
    ring
  · have on0 : res lf s = rest (basic f) r := by
      apply ((rest_unit f).pow m).mul_right_cancel
      rw [hp, pr, map_mul, map_pow, mul_comm]
    have on1 : res lg s = rest (basic g) r := by
      apply ((rest_unit g).pow n).mul_right_cancel
      rw [hq, qr, map_mul, map_pow]
    apply section_ext (fun b : Bool => if b then basic f else basic g) _ (fun b => by
      cases b
      · exact lg
      · exact lf)
    · exact sup_le (le_iSup_of_le true le_rfl) (le_iSup_of_le false le_rfl)
    · intro b
      rw [res_rest]
      cases b
      · exact on1.symm
      · exact on0.symm

end Restriction

variable (K : Type u) [Field K]

/-- The ring `K[x,y]`. -/
noncomputable abbrev A : CommRingCat.{u} := .of (MvPolynomial (Fin 2) K)

/-- The open sets `D(x)` for `i = 0` and `D(y)` for `i = 1`. -/
noncomputable def D (i : Fin 2) : (Spec (A K)).Opens := basic (R := A K) (X i)

/-- The open subset `D(x) ∪ D(y)`. -/
noncomputable def U : (Spec (A K)).Opens := D K 0 ⊔ D K 1

/-- The origin, which is the point `(x, y)`: the kernel of the evaluation at `(0,0)`. -/
noncomputable def origin : Spec (A K) :=
  (⟨RingHom.ker (constantCoeff (R := K) (σ := Fin 2)), RingHom.ker_isPrime _⟩ :
    PrimeSpectrum (MvPolynomial (Fin 2) K))

/-- A polynomial without constant term lies in `(x, y)`. -/
theorem mem_span (p : MvPolynomial (Fin 2) K) (h : constantCoeff p = 0) :
    p ∈ Ideal.span {(X 0 : MvPolynomial (Fin 2) K), X 1} := by
  have all (p : MvPolynomial (Fin 2) K) :
      p - C (constantCoeff p) ∈ Ideal.span {(X 0 : MvPolynomial (Fin 2) K), X 1} := by
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq =>
      have : p + q - C (constantCoeff (p + q)) =
          (p - C (constantCoeff p)) + (q - C (constantCoeff q)) := by
        rw [map_add, C_add]; ring
      rw [this]; exact add_mem hp hq
    | mul_X p i _ =>
      rw [map_mul, constantCoeff_X, mul_zero, C_0, sub_zero]
      refine Ideal.mul_mem_left _ _ (Ideal.subset_span ?_)
      fin_cases i <;> simp
  simpa [h] using all p

theorem origin_ideal : (origin K).asIdeal = Ideal.span {(X 0 : MvPolynomial (Fin 2) K), X 1} := by
  apply le_antisymm (fun p hp => mem_span K p hp)
  rw [Ideal.span_le]
  rintro _ (rfl | rfl)
  · exact constantCoeff_X K 0
  · exact constantCoeff_X K 1

/-- `D(x) ∪ D(y)` is the plane without the point `(x, y)`. -/
theorem mem_U (p : Spec (A K)) : p ∈ U K ↔ p ≠ origin K := by
  constructor
  · rintro (h | h) rfl
    · exact h (constantCoeff_X K 0)
    · exact h (constantCoeff_X K 1)
  · intro ne
    by_contra no
    have h0 : (X 0 : MvPolynomial (Fin 2) K) ∈ p.asIdeal := by
      by_contra n; exact no (Or.inl n)
    have h1 : (X 1 : MvPolynomial (Fin 2) K) ∈ p.asIdeal := by
      by_contra n; exact no (Or.inr n)
    apply ne
    have max : (origin K).asIdeal.IsMaximal :=
      RingHom.ker_isMaximal_of_surjective (constantCoeff (R := K) (σ := Fin 2))
        fun a => ⟨C a, constantCoeff_C _ a⟩
    refine PrimeSpectrum.ext (max.eq_of_le p.isPrime.ne_top ?_).symm
    rw [origin_ideal, Ideal.span_le]
    rintro _ (rfl | rfl)
    · exact h0
    · exact h1

variable {K}

/-- Comparison of coefficients: if `p yⁿ = q xᵐ`, every monomial of `p` is divisible by `xᵐ`. -/
theorem dvd_of_eq (p q : MvPolynomial (Fin 2) K) (m n : ℕ)
    (h : p * X 1 ^ n = q * X 0 ^ m) : X 0 ^ m ∣ p := by
  rw [X_pow_eq_monomial, X_pow_eq_monomial] at h
  rw [X_pow_eq_monomial, monomial_one_dvd_iff_modMonomial_eq_zero]
  ext d
  change _ = (0 : K)
  by_cases le : Finsupp.single 0 m ≤ d
  · exact coeff_modMonomial_of_le p le
  · rw [coeff_modMonomial_of_not_le p le]
    -- the monomial `d · yⁿ` of `p yⁿ` is a monomial of `q xᵐ`, so it is divisible by `xᵐ`
    have e : (p * monomial (Finsupp.single 1 n) 1).coeff (d + Finsupp.single 1 n) =
        (q * monomial (Finsupp.single 0 m) 1).coeff (d + Finsupp.single 1 n) := by rw [h]
    rw [coeff_mul_monomial, mul_one, coeff_mul_monomial', ite_eq_right] at e
    · exact e
    · intro le'
      apply le
      rw [Finsupp.single_le_iff] at le' ⊢
      simpa using le'

variable (K)

/-- Step 1. The restriction `K[x,y] → Γ(X)` is an isomorphism. -/
theorem global_functions : Function.Bijective (rest (U K)) := by
  have dom : IsDomain (A K) := inferInstanceAs (IsDomain (MvPolynomial (Fin 2) K))
  have x0 : (X 0 : MvPolynomial (Fin 2) K) ≠ 0 := X_ne_zero 0
  have y0 : (X 1 : MvPolynomial (Fin 2) K) ≠ 0 := X_ne_zero 1
  constructor
  · intro p q h
    have le : D K 0 ≤ U K := le_sup_left
    apply rest_injective (R := A K) (X 0) x0
    exact (res_rest le p).symm.trans ((congrArg (res le) h).trans (res_rest le q))
  · intro s
    obtain ⟨p, q, m, n, cross, glue⟩ := two_fractions (R := A K) (X 0) (X 1) x0 y0 s
    -- `p / xᵐ` is a polynomial `r`, and it is equal to `q / yⁿ`
    obtain ⟨r, hr⟩ := dvd_of_eq p q m n cross
    refine ⟨r, glue r hr ?_⟩
    apply mul_right_cancel₀ (pow_ne_zero m x0)
    refine cross.symm.trans ?_
    rw [hr]
    exact (by ring : (X 0 ^ m * r * X 1 ^ n : MvPolynomial (Fin 2) K) = r * X 1 ^ n * X 0 ^ m)

/-- The map of global sections of the inclusion `j : X ⟶ Spec K[x,y]` is the restriction. -/
theorem sharp_inclusion :
    Functor.sharp (U K).ι ≫ (U K).topIso.hom = CommRingCat.ofHom (rest (U K)) := by
  have e : (Spec (A K)).presheaf.map (homOfLE (x := (U K).ι ''ᵁ ⊤) le_top).op ≫ (U K).topIso.hom =
      (Spec (A K)).presheaf.map (homOfLE (le_top : U K ≤ ⊤)).op := by
    exact ((Spec (A K)).presheaf.map_comp _ _).symm
  exact (Category.assoc _ _ _).trans (congrArg ((Scheme.ΓSpecIso (A K)).inv ≫ ·) e)

/-- Step 2. The scheme `X` is not affine. -/
theorem not_affine : ¬ ∃ B : CommRingCat.{u}, Nonempty ((U K).toScheme ≅ Spec B) := by
  intro affine
  -- the map of global sections of the inclusion is an isomorphism
  have iso : IsIso (Functor.sharp (U K).ι) := by
    have : IsIso (CommRingCat.ofHom (rest (U K))) :=
      (ConcreteCategory.isIso_iff_bijective _).mpr (global_functions K)
    rw [← sharp_inclusion] at this
    exact IsIso.of_isIso_comp_right _ (U K).topIso.hom
  -- so the inclusion is an isomorphism if `X` is affine
  have c := (Functor.isAffine_iff _).mp affine
  have fac : (U K).ι =
      Functor.ofRingHom (𝟙 Γ((U K).toScheme, ⊤)) ≫ Spec.map (Functor.sharp (U K).ι) := by
    apply Functor.sharp_injective
    rw [Functor.sharp_comp_specMap, Functor.sharp_ofRingHom, Category.comp_id]
  have isoι : IsIso (U K).ι := by rw [fac]; infer_instance
  -- but the origin is not in the image
  obtain ⟨p, hp⟩ := (U K).ι.homeomorph.surjective (origin K)
  have mem : origin K ∈ U K := by
    rw [← hp]; exact p.2
  exact (mem_U K _).mp mem rfl

/-- x.geo.schemes.punctured-plane.solution. For every field `K` the open subset `D(x) ∪ D(y)` of
`Spec K[x,y]` is the complement of the point `(x,y)`, the restriction from `K[x,y]` to its ring of
sections is an isomorphism, and it is not an affine scheme. -/
theorem punctured_plane (K : Type u) [Field K] :
    ((origin K).asIdeal = Ideal.span {(X 0 : MvPolynomial (Fin 2) K), X 1} ∧
      ∀ p : Spec (A K), p ∈ U K ↔ p ≠ origin K) ∧
    (Function.Bijective (rest (U K)) ∧
      Functor.sharp (U K).ι ≫ (U K).topIso.hom = CommRingCat.ofHom (rest (U K))) ∧
    ¬ ∃ B : CommRingCat.{u}, Nonempty ((U K).toScheme ≅ Spec B) :=
  ⟨⟨origin_ideal K, mem_U K⟩, ⟨global_functions K, sharp_inclusion K⟩, not_affine K⟩

end Arche.Lessons.Schemes.PuncturedPlane
