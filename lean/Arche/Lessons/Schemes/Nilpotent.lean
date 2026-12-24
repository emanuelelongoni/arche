import Arche.Lessons.Schemes.SharedB
import Arche.Lessons.Schemes.Functor
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
Morphisms from the spectrum of a local ring and tangent vectors, for the atom
`geo.schemes.nilpotent.proof`.
-/

namespace Arche.Lessons.Schemes.Nilpotent

open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing SharedB DualNumber TrivSqZeroExt

universe u

section Local

variable {X : Scheme.{u}} {R : CommRingCat.{u}} [IsLocalRing R]

/-- The map of stalks of `F : Spec R ⟶ X` at the point `s` of the maximal ideal, where `F(s) = x`
and the stalk of `Spec R` at `s` is identified with `R`. -/
noncomputable def stalkTo {x : X} (F : Spec R ⟶ X) (h : F (closedPoint R) = x) :
    X.presheaf.stalk x ⟶ R :=
  X.presheaf.stalkSpecializes (specializes_of_eq h) ≫
    F.stalkMap (closedPoint R) ≫ (stalkClosedPointIso R).hom

set_option backward.isDefEq.respectTransparency.types false in
/-- It is a local ring map. -/
theorem stalkTo_local {x : X} (F : Spec R ⟶ X) (h : F (closedPoint R) = x) :
    IsLocalHom (stalkTo F h).hom := by
  subst h
  have : stalkTo F rfl = F.stalkMap (closedPoint R) ≫ (stalkClosedPointIso R).hom := by
    rw [stalkTo, TopCat.Presheaf.stalkSpecializes_refl, Category.id_comp]
  rw [this]
  exact inferInstanceAs (IsLocalHom (F.stalkMap (closedPoint R) ≫ (stalkClosedPointIso R).hom).hom)

/-- Step 1. The only open set that contains `s` is the whole space: an ideal that is not contained
in the maximal ideal is `R`. -/
theorem open_eq_top (W : (Spec R).Opens) (h : closedPoint R ∈ W) : W = ⊤ := by
  obtain ⟨_, ⟨a, rfl⟩, ha, le⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open h W.isOpen
  have unit : IsUnit a := by
    by_contra n
    exact ha ((mem_maximalIdeal a).mpr n)
  refine top_unique fun p _ => le ?_
  exact fun hp => p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hp unit)

set_option backward.isDefEq.respectTransparency.types false in
/-- The map of stalks on the germ of a section over a neighbourhood `U` of `x`: all of `Spec R`
is mapped to `U`. -/
theorem stalkTo_germ {x : X} (F : Spec R ⟶ X) (h : F (closedPoint R) = x) (U : X.Opens)
    (xU : x ∈ U) (le : ⊤ ≤ F ⁻¹ᵁ U) :
    X.presheaf.germ U x xU ≫ stalkTo F h = F.appLE U ⊤ le ≫ (Scheme.ΓSpecIso R).hom := by
  subst h
  rw [stalkTo, TopCat.Presheaf.germ_stalkSpecializes_assoc, Scheme.Hom.germ_stalkMap_assoc,
    ← germ_stalkClosedPointIso_hom, Scheme.Hom.appLE, Category.assoc,
    TopCat.Presheaf.germ_res_assoc]

set_option backward.isDefEq.respectTransparency.types false in
/-- Step 1. The morphism `Spec R ⟶ Spec A ⟶ X` for a ring map `φ : A → R`, where `Spec A` is the
affine open set `U`, gives `φ` back. -/
theorem stalkTo_affine {x : X} {U : X.Opens} (hU : IsAffineOpen U) (xU : x ∈ U)
    (φ : Γ(X, U) ⟶ R) (h : (Spec.map φ ≫ hU.fromSpec) (closedPoint R) = x) :
    X.presheaf.germ U x xU ≫ stalkTo (Spec.map φ ≫ hU.fromSpec) h = φ := by
  have pre : ⊤ ≤ hU.fromSpec ⁻¹ᵁ U := hU.fromSpec_preimage_self.ge
  rw [stalkTo_germ _ h U xU (fun p _ => pre (trivial : Spec.map φ p ∈ ⊤)),
    ← Scheme.Hom.appLE_comp_appLE (Spec.map φ) hU.fromSpec U ⊤ ⊤ pre le_top]
  have one : hU.fromSpec.appLE U ⊤ pre = (Scheme.ΓSpecIso Γ(X, U)).inv := by
    rw [Scheme.Hom.appLE, hU.fromSpec_app_self, Category.assoc, ← Functor.map_comp]
    exact (congrArg _ ((Spec Γ(X, U)).presheaf.map_id _)).trans (Category.comp_id _)
  have two : (Spec.map φ).appLE ⊤ ⊤ le_top = (Spec.map φ).appTop :=
    (Spec.map φ).appLE_eq_app
  rw [one, two, Category.assoc, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]

/-- Step 1. A morphism with `F(s) = x ∈ U` maps `Spec R` to `U` and belongs to a ring map. -/
theorem through_affine {x : X} {U : X.Opens} (hU : IsAffineOpen U) (xU : x ∈ U)
    (F : Spec R ⟶ X) (h : F (closedPoint R) = x) :
    F = Spec.map (X.presheaf.germ U x xU ≫ stalkTo F h) ≫ hU.fromSpec := by
  have top : F ⁻¹ᵁ U = ⊤ := open_eq_top _ (show F (closedPoint R) ∈ U from h ▸ xU)
  have range : Set.range F ⊆ Set.range hU.fromSpec := by
    rintro _ ⟨p, rfl⟩
    rw [hU.range_fromSpec]
    exact top.ge (trivial : p ∈ ⊤)
  -- the morphism to `Spec A`, and its ring map by `geo.schemes.functor`
  let F' := IsOpenImmersion.lift hU.fromSpec F range
  have fac : F' ≫ hU.fromSpec = F := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨φ, hφ⟩ : ∃ φ : Γ(X, U) ⟶ R, F' = Spec.map φ := by
    refine ⟨Functor.sharp F' ≫ (Scheme.ΓSpecIso R).hom, Functor.sharp_injective ?_⟩
    rw [Functor.sharp_specMap, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [hφ] at fac
  subst fac
  rw [stalkTo_affine hU xU φ h]

set_option backward.isDefEq.respectTransparency.types false in
/-- Part (a). The morphisms `F : Spec R ⟶ X` with `F(s) = x` correspond to the local ring maps
from the stalk at `x` to `R`, by the map of stalks. -/
theorem partA (x : X) : Function.Bijective
    (fun F : {F : Spec R ⟶ X // F (closedPoint R) = x} =>
      (⟨stalkTo F.1 F.2, stalkTo_local F.1 F.2⟩ :
        {ψ : X.presheaf.stalk x ⟶ R // IsLocalHom ψ.hom})) := by
  obtain ⟨U, hU, xU, -⟩ := exists_isAffineOpen_mem_and_subset (X := X) (U := ⊤) (x := x) trivial
  constructor
  · rintro ⟨F, hF⟩ ⟨G, hG⟩ e
    have e : stalkTo F hF = stalkTo G hG := congrArg Subtype.val e
    apply Subtype.ext
    change F = G
    rw [through_affine hU xU F hF, through_affine hU xU G hG, e]
  · rintro ⟨ψ, loc⟩
    let φ : Γ(X, U) ⟶ R := X.presheaf.germ U x xU ≫ ψ
    -- the inverse image of the maximal ideal under `φ` is the prime ideal of `x`
    have pt : (Spec.map φ ≫ hU.fromSpec) (closedPoint R) = x := by
      have e : Spec.map φ (closedPoint R) = hU.primeIdealOf ⟨x, xU⟩ := by
        refine PrimeSpectrum.ext (Ideal.ext fun a => ?_)
        have h1 : a ∈ (Spec.map φ (closedPoint R)).asIdeal ↔
            ¬ IsUnit (ψ (X.presheaf.germ U x xU a)) := mem_maximalIdeal _
        have h2 : IsUnit (ψ (X.presheaf.germ U x xU a)) ↔ IsUnit (X.presheaf.germ U x xU a) :=
          isUnit_map_iff ψ.hom _
        rw [h1, h2, ← X.mem_basicOpen a x xU,
          hU.mem_basicOpen_iff_notMem_primeIdealOf ⟨x, xU⟩ a, not_not]
      rw [Scheme.Hom.comp_apply, e, hU.fromSpec_primeIdealOf]
    refine ⟨⟨Spec.map φ ≫ hU.fromSpec, pt⟩, Subtype.ext ?_⟩
    -- a map from `A_P` is determined by its values on `A`
    have same := stalkTo_affine hU xU φ pt
    let _ : Algebra Γ(X, U) (X.presheaf.stalk x) := (X.presheaf.germ U x xU).hom.toAlgebra
    have := hU.isLocalization_stalk ⟨x, xU⟩
    apply CommRingCat.hom_ext
    apply IsLocalization.ringHom_ext (hU.primeIdealOf ⟨x, xU⟩).asIdeal.primeCompl
    exact congrArg CommRingCat.Hom.hom same

end Local

instance dualLocal (K : Type u) [Field K] : IsLocalRing K[ε] := dual_isLocalRing

section Algebra

variable {K O : Type u} [Field K] [CommRing O] [IsLocalRing O] [Algebra K O]
  (rat : Function.Bijective (algebraMap K (ResidueField O)))

/-- The value `f(x)`: the element of `K` with the same image in the residue field. -/
noncomputable def value : O →+* K :=
  (RingEquiv.ofBijective _ rat).symm.toRingHom.comp (residue O)

theorem value_spec (f : O) : algebraMap K (ResidueField O) (value rat f) = residue O f :=
  (RingEquiv.ofBijective _ rat).apply_symm_apply (residue O f)

theorem value_algebraMap (a : K) : value rat (algebraMap K O a) = a :=
  rat.1 (value_spec rat _)

theorem value_eq_zero {f : O} (hf : f ∈ maximalIdeal O) : value rat f = 0 := by
  apply rat.1
  rw [value_spec, map_zero]
  exact (residue_eq_zero_iff f).mpr hf

/-- `f - f(x)` as an element of the maximal ideal. -/
noncomputable def diff (f : O) : maximalIdeal O :=
  ⟨f - algebraMap K O (value rat f), by
    rw [← residue_eq_zero_iff, map_sub, ← value_spec rat f]
    exact sub_self _⟩

/-- The class of `f - f(x)` in `𝔪/𝔪²`. -/
noncomputable def cls (f : O) : (maximalIdeal O).Cotangent :=
  (maximalIdeal O).toCotangent (diff rat f)

theorem cls_add (f g : O) : cls rat (f + g) = cls rat f + cls rat g := by
  rw [cls, cls, cls, ← map_add]
  congr 1
  apply Subtype.ext
  change f + g - algebraMap K O (value rat (f + g)) = _ + _
  rw [map_add, map_add]
  change _ = (f - _) + (g - _)
  ring

/-- With `f = a + u` and `g = b + v` the class of `f g` is that of `a v + b u`, since
`u v ∈ 𝔪²`. -/
theorem cls_mul (f g : O) :
    cls rat (f * g) = value rat f • cls rat g + value rat g • cls rat f := by
  rw [cls, cls, cls, ← algebraMap_smul O, ← algebraMap_smul O (value rat g), ← map_smul,
    ← map_smul, ← map_add, Ideal.toCotangent_eq, pow_two]
  have : ((diff rat (f * g) : maximalIdeal O) : O) -
      ((algebraMap K O (value rat f) • diff rat g + algebraMap K O (value rat g) • diff rat f :
        maximalIdeal O) : O) = (diff rat f : O) * (diff rat g : O) := by
    change f * g - algebraMap K O (value rat (f * g)) -
      (algebraMap K O (value rat f) * (g - algebraMap K O (value rat g)) +
        algebraMap K O (value rat g) * (f - algebraMap K O (value rat f))) =
      (f - algebraMap K O (value rat f)) * (g - algebraMap K O (value rat g))
    rw [map_mul, map_mul]; ring
  rw [this]
  exact Ideal.mul_mem_mul (diff rat f).2 (diff rat g).2

theorem cls_algebraMap (a : K) : cls rat (algebraMap K O a) = 0 := by
  rw [cls, Ideal.toCotangent_eq_zero]
  change algebraMap K O a - algebraMap K O (value rat (algebraMap K O a)) ∈ _
  rw [value_algebraMap, sub_self]; exact zero_mem _

theorem cls_mem (f : maximalIdeal O) : cls rat (f : O) = (maximalIdeal O).toCotangent f := by
  rw [cls]
  congr 1
  apply Subtype.ext
  change (f : O) - algebraMap K O (value rat f) = f
  rw [value_eq_zero rat f.2, map_zero, sub_zero]

/-- Step 2, the converse direction: the ring map `f ↦ f(x) + ℓ(f - f(x)) ε` of a linear map `ℓ`. -/
noncomputable def ofTangent (l : (maximalIdeal O).Cotangent →ₗ[K] K) : O →ₐ[K] K[ε] where
  toFun f := inl (value rat f) + inr (l (cls rat f))
  map_one' := by
    have := cls_algebraMap rat 1
    rw [map_one] at this
    rw [map_one, this, map_zero]; simp
  map_zero' := by
    have := cls_algebraMap rat 0
    rw [map_zero] at this
    rw [map_zero, this, map_zero]; simp
  map_add' f g := by
    rw [map_add, cls_add, map_add]
    ext <;> simp
  map_mul' f g := by
    rw [map_mul, cls_mul, map_add, map_smul, map_smul]
    ext <;> simp [mul_comm]
  commutes' a := by
    rw [value_algebraMap, cls_algebraMap, map_zero]
    ext <;> simp [algebraMap_eq_inl]

/-- It is local, because it sends `𝔪` to `K ε`. -/
theorem ofTangent_local (l : (maximalIdeal O).Cotangent →ₗ[K] K) :
    IsLocalHom (ofTangent rat l).toRingHom := by
  refine ⟨fun f hf => ?_⟩
  by_contra n
  have : (ofTangent rat l f).fst = 0 := by
    change (inl (value rat f) + inr (l (cls rat f)) : K[ε]).fst = 0
    rw [value_eq_zero rat ((mem_maximalIdeal f).mpr n)]; simp
  exact (dual_isUnit_iff _).mp hf this

/-- Step 2. A local ring map that is the identity on `K` maps `𝔪` to `K ε`. -/
theorem fst_eq_zero (ψ : O →ₐ[K] K[ε]) (loc : IsLocalHom ψ.toRingHom) (g : maximalIdeal O) :
    (ψ g).fst = 0 := by
  by_contra n
  exact (mem_maximalIdeal (g : O)).mp g.2 (loc.map_nonunit _ ((dual_isUnit_iff _).mpr n))

/-- Step 2. The linear map `ℓ` with `ψ(g) = ℓ(g) ε` on `𝔪`. It vanishes on `𝔪²`. -/
noncomputable def toTangent (ψ : O →ₐ[K] K[ε]) (loc : IsLocalHom ψ.toRingHom) :
    (maximalIdeal O).Cotangent →ₗ[K] K :=
  Ideal.Cotangent.lift
    { toFun := fun g : maximalIdeal O => (ψ g).snd
      map_add' := fun g h => by
        change (ψ ((g : O) + h)).snd = _
        rw [map_add, snd_add]
      map_smul' := fun a g => by
        change (ψ (a • (g : O))).snd = _
        rw [map_smul, snd_smul]; rfl }
    fun g h => by
      change (ψ ((g : O) * h)).snd = 0
      rw [map_mul, DualNumber.snd_mul, fst_eq_zero ψ loc g, fst_eq_zero ψ loc h]; simp

/-- Step 2. `ψ` is given by the formula. -/
theorem formula (ψ : O →ₐ[K] K[ε]) (loc : IsLocalHom ψ.toRingHom) (f : O) :
    ψ f = inl (value rat f) + inr (toTangent ψ loc (cls rat f)) := by
  have split : f = algebraMap K O (value rat f) + diff rat f := by
    change f = _ + (f - _); ring
  have h : ψ f = inl (value rat f) + ψ (diff rat f) := by
    conv_lhs => rw [split]
    rw [map_add, AlgHom.commutes, algebraMap_eq_inl]
  rw [h]
  congr 1
  ext
  · rw [fst_eq_zero ψ loc, fst_inr]
  · rw [snd_inr]; rfl

/-- Step 2. The local ring maps to `K[ε]` that are the identity on `K` correspond to the linear
maps `ℓ`. -/
noncomputable def algebraic :
    {ψ : O →ₐ[K] K[ε] // IsLocalHom ψ.toRingHom} ≃ ((maximalIdeal O).Cotangent →ₗ[K] K) where
  toFun ψ := toTangent ψ.1 ψ.2
  invFun l := ⟨ofTangent rat l, ofTangent_local rat l⟩
  left_inv ψ := Subtype.ext (AlgHom.ext fun f => (formula rat ψ.1 ψ.2 f).symm)
  right_inv l := by
    -- different `ℓ` give different `ψ`
    ext c
    obtain ⟨g, rfl⟩ := (maximalIdeal O).toCotangent_surjective c
    change (inl (value rat (g : O)) + inr (l (cls rat (g : O))) : K[ε]).snd = _
    rw [cls_mem]; simp

end Algebra

section Tangent

variable {K : Type u} [Field K] {X : Scheme.{u}} (p : X ⟶ Spec (.of K)) (x : X)

/-- For a scheme over `K` the stalk at `x` is a `K`-algebra. -/
@[reducible] noncomputable def stalkAlgebra : Algebra K (X.presheaf.stalk x) :=
  (Functor.sharp p ≫ X.presheaf.germ ⊤ x trivial).hom.toAlgebra

/-- The point `x` is rational over `K`: the map `K → κ(x)` is an isomorphism. -/
def Rational : Prop :=
  let _ := stalkAlgebra p x
  Function.Bijective (algebraMap K (ResidueField (X.presheaf.stalk x)))

/-- The tangent space of `X` at `x`: all linear maps `𝔪/𝔪² → K`. -/
abbrev TangentSpace : Type u :=
  let _ := stalkAlgebra p x
  (maximalIdeal (X.presheaf.stalk x)).Cotangent →ₗ[K] K

/-- The morphism `Spec K[ε] ⟶ Spec K` of the inclusion `K → K[ε]`. -/
noncomputable abbrev dualStructure (K : Type u) [Field K] : Spec (.of K[ε]) ⟶ Spec (.of K) :=
  Spec.map (CommRingCat.ofHom (algebraMap K K[ε]))

/-- The morphisms `Spec K[ε] ⟶ X` over `K` with the image `x`. -/
def TangentVector : Type u :=
  {F : Spec (.of K[ε]) ⟶ X // F ≫ p = dualStructure K ∧ F (closedPoint K[ε]) = x}

set_option backward.isDefEq.respectTransparency.types false in
/-- `F` is a morphism over `K` if and only if its map of stalks is the identity on `K`. -/
theorem over_iff (F : Spec (.of K[ε]) ⟶ X) (h : F (closedPoint K[ε]) = x) :
    F ≫ p = dualStructure K ↔ ∀ a : K, stalkTo F h
      ((Functor.sharp p ≫ X.presheaf.germ ⊤ x trivial).hom a) = algebraMap K K[ε] a := by
  have e : (Functor.sharp p ≫ X.presheaf.germ ⊤ x trivial) ≫ stalkTo F h =
      Functor.sharp (F ≫ p) ≫ (Scheme.ΓSpecIso (.of K[ε])).hom := by
    rw [Category.assoc, stalkTo_germ F h ⊤ trivial le_top, Functor.sharp_comp, Category.assoc]
    congr 2
  constructor
  · intro o a
    have one : Functor.sharp (F ≫ p) ≫ (Scheme.ΓSpecIso (.of K[ε])).hom =
        CommRingCat.ofHom (algebraMap K K[ε]) := by
      rw [o, Functor.sharp_specMap]
      exact (Category.assoc _ _ _).trans (by rw [Iso.inv_hom_id, Category.comp_id])
    exact congr($(e.trans one) a)
  · intro o
    apply Functor.sharp_injective
    rw [Functor.sharp_specMap, Iso.eq_comp_inv, ← e]
    exact CommRingCat.hom_ext (RingHom.ext o)

/-- The map of stalks of a morphism over `K`, as a map of `K`-algebras. -/
noncomputable def stalkAlgHom (F : TangentVector p x) :
    let _ := stalkAlgebra p x
    {ψ : X.presheaf.stalk x →ₐ[K] K[ε] // IsLocalHom ψ.toRingHom} :=
  let _ := stalkAlgebra p x
  ⟨{ (stalkTo F.1 F.2.2).hom with commutes' := (over_iff p x F.1 F.2.2).mp F.2.1 },
    stalkTo_local F.1 F.2.2⟩

/-- By part (a) the morphisms over `K` correspond to the local maps of `K`-algebras. -/
theorem stalkAlgHom_bijective : Function.Bijective (stalkAlgHom p x) := by
  let _ := stalkAlgebra p x
  have h := partA (R := .of K[ε]) x
  constructor
  · intro F G e
    have : stalkTo F.1 F.2.2 = stalkTo G.1 G.2.2 :=
      CommRingCat.hom_ext (RingHom.ext fun f => congr(($e).1 f))
    have same := h.1 (a₁ := ⟨F.1, F.2.2⟩) (a₂ := ⟨G.1, G.2.2⟩) (Subtype.ext this)
    have same : F.1 = G.1 := congrArg (fun z => z.1) same
    exact Subtype.ext same
  · rintro ⟨ψ, loc⟩
    obtain ⟨⟨F, hF⟩, e⟩ := h.2 ⟨CommRingCat.ofHom ψ.toRingHom, loc⟩
    have e : stalkTo F hF = CommRingCat.ofHom ψ.toRingHom := congrArg Subtype.val e
    refine ⟨⟨F, (over_iff p x F hF).mpr fun a => ?_, hF⟩, Subtype.ext (AlgHom.ext fun f => ?_)⟩
    · rw [e]; exact ψ.commutes a
    · exact congr($e f)

/-- The correspondence of part (b). -/
noncomputable def tangent (rat : Rational p x) : TangentVector p x ≃ TangentSpace p x :=
  let _ := stalkAlgebra p x
  (Equiv.ofBijective _ (stalkAlgHom_bijective p x)).trans (algebraic rat)

/-- Part (b). The formula for the map of stalks that belongs to `ℓ`. -/
theorem tangent_formula (rat : Rational p x) (F : TangentVector p x) (f : X.presheaf.stalk x) :
    let _ := stalkAlgebra p x
    stalkTo F.1 F.2.2 f = inl (value rat f) + inr (tangent p x rat F (cls rat f)) := by
  let _ := stalkAlgebra p x
  exact formula rat (stalkAlgHom p x F).1 (stalkAlgHom p x F).2 f

end Tangent

/-- geo.schemes.nilpotent.proof, parts (a) and (b). In (b) `value rat f` is `f(x)`, the element of
`K` with the same image as `f` in the residue field, and the linear map is applied to the class of
`f - f(x)`. The one point of `Spec K[ε]` is `closedPoint K[ε]`. -/
theorem nilpotent :
    (∀ (R : CommRingCat.{u}) [IsLocalRing R] (X : Scheme.{u}) (x : X), Function.Bijective
      (fun F : {F : Spec R ⟶ X // F (closedPoint R) = x} =>
        (⟨stalkTo F.1 F.2, stalkTo_local F.1 F.2⟩ :
          {ψ : X.presheaf.stalk x ⟶ R // IsLocalHom ψ.hom}))) ∧
    ∀ (K : Type u) [Field K], IsLocalRing K[ε] ∧ (∀ s : Spec (.of K[ε]), s = closedPoint K[ε]) ∧
      ∀ (X : Scheme.{u}) (p : X ⟶ Spec (.of K)) (x : X) (_ : Rational p x),
        let _ := stalkAlgebra p x
        ∃ Φ : TangentVector p x ≃ ((maximalIdeal (X.presheaf.stalk x)).Cotangent →ₗ[K] K),
          ∀ (F : TangentVector p x) (f : X.presheaf.stalk x) (v : K),
            algebraMap K (ResidueField (X.presheaf.stalk x)) v = residue _ f →
            ∃ m : f - algebraMap K (X.presheaf.stalk x) v ∈ maximalIdeal (X.presheaf.stalk x),
              stalkTo F.1 F.2.2 f =
                (inl v : K[ε]) +
                  (inr (Φ F ((maximalIdeal (X.presheaf.stalk x)).toCotangent ⟨_, m⟩)) : K[ε]) := by
  refine ⟨fun R _ X x => partA x, fun K _ => ⟨dual_isLocalRing, fun s => ?_, fun X p x rat => ?_⟩⟩
  · exact PrimeSpectrum.ext
      ((dual_prime _ s.isPrime).1.trans (dual_prime _ (closedPoint K[ε]).isPrime).1.symm)
  · let _ := stalkAlgebra p x
    refine ⟨tangent p x rat, fun F f v hv => ?_⟩
    obtain rfl : v = value rat f := rat.1 (hv.trans (value_spec rat f).symm)
    exact ⟨(diff rat f).2, tangent_formula p x rat F f⟩

end Arche.Lessons.Schemes.Nilpotent
