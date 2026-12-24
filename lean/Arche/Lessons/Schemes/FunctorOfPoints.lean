import Arche.Lessons.Schemes.Functor
import Mathlib.Algebra.Polynomial.Laurent

/-!
# A scheme is known by its points in rings

Certificate for `geo.schemes.functor-of-points.proof`. A point of `X` with values in `R` is a
morphism `Spec R ⟶ X`. The rings `ℤ[t]`, `ℤ[t, t⁻¹]` and `ℤ[x₁, …, xₙ]/(f₁, …, fₘ)` are lifted to the
universe of the schemes with `ULift`.
-/

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Arche.Lessons.Schemes.Defs
  Arche.Lessons.Schemes.Functor

namespace Arche.Lessons.Schemes.FunctorOfPoints

variable {X Y : Scheme.{u}}

/-- A family of maps `X(R) → Y(R)` that commutes with the maps given by ring maps `R → R'`. -/
def Natural (α : ∀ R : CommRingCat.{u}, (Spec R ⟶ X) → (Spec R ⟶ Y)) : Prop :=
  ∀ (R R' : CommRingCat.{u}) (φ : R ⟶ R') (u : Spec R ⟶ X),
    α R' (Spec.map φ ≫ u) = Spec.map φ ≫ α R u

/-- The inclusions of the affine open sets decide: there is at most one candidate. -/
theorem hom_ext_fromSpec {F G : X ⟶ Y}
    (h : ∀ (U : X.Opens) (hU : IsAffineOpen U), hU.fromSpec ≫ F = hU.fromSpec ≫ G) : F = G := by
  refine hom_ext_opens (fun V : {V : X.Opens // IsAffineOpen V ∧ V ≤ ⊤} => V.1)
    (iSup_affine_le ⊤) fun V => ?_
  rw [← V.2.1.isoSpec_hom_fromSpec, Category.assoc, Category.assoc, h]

/-- Step 1. The morphisms `α(j_U)` on the affine open sets `U` can be glued, where
`j_U : Spec O(U) ⟶ X` is the inclusion. -/
theorem existsUnique_on_affine {α : ∀ R : CommRingCat.{u}, (Spec R ⟶ X) → (Spec R ⟶ Y)}
    (hα : Natural α) :
    ∃! F : X ⟶ Y, ∀ (U : X.Opens) (hU : IsAffineOpen U), hU.fromSpec ≫ F = α _ hU.fromSpec := by
  let U : {V : X.Opens // IsAffineOpen V ∧ V ≤ ⊤} → X.Opens := fun V => V.1
  -- the restriction of `α(j_V)` to a smaller affine set `W`
  have hres : ∀ (V W : X.Opens) (hV : IsAffineOpen V) (hW : IsAffineOpen W) (h : W ≤ V),
      X.homOfLE h ≫ hV.isoSpec.hom ≫ α _ hV.fromSpec = hW.isoSpec.hom ≫ α _ hW.fromSpec := by
    intro V W hV hW h
    have h1 : X.homOfLE h ≫ hV.isoSpec.hom =
        hW.isoSpec.hom ≫ Spec.map (X.presheaf.map (homOfLE h).op) := by
      rw [← cancel_mono hV.fromSpec, Category.assoc, Category.assoc, hV.isoSpec_hom_fromSpec,
        Scheme.homOfLE_ι, hV.map_fromSpec hW, hW.isoSpec_hom_fromSpec]
    rw [reassoc_of% h1, ← hα, hV.map_fromSpec hW]
  obtain ⟨F, hF, -⟩ := existsUnique_glue U (iSup_affine_le ⊤)
    (fun V => V.2.1.isoSpec.hom ≫ α _ V.2.1.fromSpec) fun V V' => by
      refine hom_ext_affine _ fun W hW hle => ?_
      rw [Scheme.homOfLE_homOfLE_assoc, Scheme.homOfLE_homOfLE_assoc, hres _ _ _ hW, hres _ _ _ hW]
  have hF' : ∀ (V : X.Opens) (hV : IsAffineOpen V), hV.fromSpec ≫ F = α _ hV.fromSpec := by
    intro V hV
    have := hF ⟨V, hV, le_top⟩
    rw [← cancel_epi hV.isoSpec.hom, hV.isoSpec_hom_fromSpec_assoc]
    exact this
  exact ⟨F, hF', fun G hG => hom_ext_fromSpec fun V hV => (hG V hV).trans (hF' V hV).symm⟩

/-- The localisation `Spec R_r ⟶ Spec R` has the image `D(r)`. -/
theorem range_away {R : CommRingCat.{u}} (r : R) :
    Set.range (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r)))) =
      {q : Spec R | r ∉ q.asIdeal} :=
  PrimeSpectrum.localization_away_comap_range _ r

/-- Step 2, part (a). -/
theorem existsUnique_hom {α : ∀ R : CommRingCat.{u}, (Spec R ⟶ X) → (Spec R ⟶ Y)}
    (hα : Natural α) : ∃! F : X ⟶ Y, ∀ (R : CommRingCat.{u}) (u : Spec R ⟶ X), α R u = u ≫ F := by
  obtain ⟨F, hF, hu⟩ := existsUnique_on_affine hα
  refine ⟨F, fun R u => ?_, fun G hG => hu G fun U hU => (hG _ _).symm⟩
  -- every point of `Spec R` has a neighbourhood `D(r)` that goes to an affine open set
  have h1 : ∀ p : Spec R, ∃ (r : R) (U : X.Opens), IsAffineOpen U ∧ r ∉ p.asIdeal ∧
      Set.range (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r))) ≫ u) ⊆ U := by
    intro p
    obtain ⟨U, hU⟩ := Opens.mem_iSup.1 ((iSup_affine_le (⊤ : X.Opens)).ge (trivial : u p ∈ ⊤))
    obtain ⟨_, ⟨r, rfl⟩, hpr, hle⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
        (show p ∈ u ⁻¹' U.1 from hU) (u ⁻¹ᵁ U.1).2
    refine ⟨r, U.1, U.2.1, hpr, ?_⟩
    rintro _ ⟨q, rfl⟩
    rw [Scheme.Hom.comp_apply]
    refine hle ?_
    exact (range_away r).le ⟨q, rfl⟩
  choose r U hU hr hle using h1
  refine hom_ext_family
    (fun p => Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (r p))))) (fun p => ?_)
    fun p => ?_
  · exact ⟨p, (range_away (r p)).ge (hr p)⟩
  · -- the restriction of `u` is `j_U ∘ v`, and `v` belongs to a ring map
    have hr : Set.range (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (r p)))) ≫
        u) ⊆ Set.range (hU p).fromSpec := by rw [(hU p).range_fromSpec]; exact hle p
    obtain ⟨ψ, hψ⟩ := ((main X (Γ(X, U p))).2.2.2.2.1 (.of (Localization.Away (r p)))).2
      (IsOpenImmersion.lift (hU p).fromSpec _ hr)
    have hv := IsOpenImmersion.lift_fac (hU p).fromSpec _ hr
    rw [← hψ] at hv
    refine (hα R _ (CommRingCat.ofHom (algebraMap R (Localization.Away (r p)))) u).symm.trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _)
    rw [← hv, hα, ← hF, ← Category.assoc]

/-- Step 3, part (b). -/
theorem isIso_of_bijective {α : ∀ R : CommRingCat.{u}, (Spec R ⟶ X) → (Spec R ⟶ Y)}
    (hα : Natural α) (hb : ∀ R, Function.Bijective (α R)) {F : X ⟶ Y}
    (hF : ∀ (R : CommRingCat.{u}) (u : Spec R ⟶ X), α R u = u ≫ F) : IsIso F := by
  let β : ∀ R : CommRingCat.{u}, (Spec R ⟶ Y) → (Spec R ⟶ X) := fun R =>
    (Equiv.ofBijective _ (hb R)).symm
  have hαβ : ∀ R v, α R (β R v) = v := fun R v => (Equiv.ofBijective _ (hb R)).apply_symm_apply v
  have hβα : ∀ R u, β R (α R u) = u := fun R u => (Equiv.ofBijective _ (hb R)).symm_apply_apply u
  have hβ : Natural β := fun R R' φ v => (hb R').1 (by rw [hαβ, hα, hαβ])
  obtain ⟨G, hG, -⟩ := existsUnique_hom hβ
  -- uniqueness for the family of all identity maps
  have hX := existsUnique_hom (α := fun R (u : Spec R ⟶ X) => u) fun _ _ _ _ => rfl
  have hY := existsUnique_hom (α := fun R (u : Spec R ⟶ Y) => u) fun _ _ _ _ => rfl
  refine ⟨G, hX.unique (fun R u => ?_) (fun R u => (Category.comp_id u).symm),
    hY.unique (fun R u => ?_) (fun R u => (Category.comp_id u).symm)⟩
  · rw [← Category.assoc, ← hF, ← hG, hβα]
  · rw [← Category.assoc, ← hG, ← hF, hαβ]

/-- The ring map `A → R` of a point of `Spec A` with values in `R`. -/
noncomputable def ptHom {A R : CommRingCat.{u}} (u : Spec R ⟶ Spec A) : A →+* R :=
  (sharp u ≫ (Scheme.ΓSpecIso R).hom).hom

theorem ptHom_specMap {A R : CommRingCat.{u}} (φ : A ⟶ R) : ptHom (Spec.map φ) = φ.hom := by
  rw [ptHom, sharp_specMap, Category.assoc, Iso.inv_hom_id, Category.comp_id]

theorem ptHom_bijective (A R : CommRingCat.{u}) :
    Function.Bijective (ptHom : (Spec R ⟶ Spec A) → (A →+* R)) := by
  have h := (main (∅ : Scheme.{u}) A).2.2.2.2.1 R
  constructor
  · intro u v huv
    obtain ⟨φ, rfl⟩ := h.2 u
    obtain ⟨ψ, rfl⟩ := h.2 v
    rw [ptHom_specMap, ptHom_specMap] at huv
    rw [CommRingCat.hom_ext huv]
  · exact fun φ => ⟨Spec.map (CommRingCat.ofHom φ), ptHom_specMap _⟩

/-- Certifies `geo.schemes.functor-of-points.proof`. -/
theorem main_theorem :
    (∀ (X Y : Scheme.{u}) (α : ∀ R : CommRingCat.{u}, (Spec R ⟶ X) → (Spec R ⟶ Y)), Natural α →
      (∃! F : X ⟶ Y, ∀ (R : CommRingCat.{u}) (u : Spec R ⟶ X), α R u = u ≫ F) ∧
      ((∀ R, Function.Bijective (α R)) → ∀ F : X ⟶ Y,
        (∀ (R : CommRingCat.{u}) (u : Spec R ⟶ X), α R u = u ≫ F) → IsIso F)) ∧
    ∀ R : CommRingCat.{u},
      (∀ A : CommRingCat.{u}, Function.Bijective (ptHom : (Spec R ⟶ Spec A) → (A →+* R))) ∧
      Function.Bijective (fun u : Spec R ⟶ Spec (.of (ULift.{u} (Polynomial ℤ))) =>
        ptHom u ⟨Polynomial.X⟩) ∧
      Set.BijOn (fun u : Spec R ⟶ Spec (.of (ULift.{u} (LaurentPolynomial ℤ))) =>
        ptHom u ⟨LaurentPolynomial.T 1⟩) Set.univ {r | IsUnit r} ∧
      ∀ (n m : ℕ) (f : Fin m → MvPolynomial (Fin n) ℤ),
        Set.BijOn (fun (u : Spec R ⟶
            Spec (.of (ULift.{u} (MvPolynomial (Fin n) ℤ ⧸ Ideal.span (Set.range f)))))
            (i : Fin n) => ptHom u ⟨Ideal.Quotient.mk _ (MvPolynomial.X i)⟩)
          Set.univ {x : Fin n → R | ∀ j, MvPolynomial.aeval x (f j) = 0} := by
  refine ⟨fun X Y α hα => ⟨existsUnique_hom hα, fun hb F hF => isIso_of_bijective hα hb hF⟩,
    fun R => ⟨fun A => ptHom_bijective A R, ?_, ?_, fun n m f => ?_⟩⟩
  · -- a ring map from `ℤ[t]` is given by the value of `t`
    refine (?_ : Function.Bijective fun g : ULift.{u} (Polynomial ℤ) →+* R =>
      g ⟨Polynomial.X⟩).comp (ptHom_bijective _ R)
    constructor
    · intro g h hgh
      have : g.comp ULift.ringEquiv.symm.toRingHom = h.comp ULift.ringEquiv.symm.toRingHom :=
        Polynomial.ringHom_ext' (Subsingleton.elim _ _) hgh
      ext ⟨x⟩
      exact congrArg (fun t => t x) this
    · intro r
      refine ⟨(Polynomial.eval₂RingHom (Int.castRingHom R) r).comp
        (ULift.ringEquiv : ULift.{u} (Polynomial ℤ) ≃+* _).toRingHom, ?_⟩
      exact Polynomial.eval₂_X (Int.castRingHom R) r
  · -- a ring map from `ℤ[t, t⁻¹]` is given by the value of `t`, which may be any unit
    have hT : IsUnit (ULift.up (LaurentPolynomial.T 1) : ULift.{u} (LaurentPolynomial ℤ)) :=
      .of_mul_eq_one ⟨LaurentPolynomial.T (-1)⟩ (ULift.down_injective (by
        change LaurentPolynomial.T 1 * LaurentPolynomial.T (-1) = (1 : LaurentPolynomial ℤ)
        rw [← LaurentPolynomial.T_add]; simp))
    refine ⟨fun u _ => hT.map (ptHom u), fun u _ v _ huv => (ptHom_bijective _ R).1 ?_, ?_⟩
    · have : (ptHom u).comp ULift.ringEquiv.symm.toRingHom =
          (ptHom v).comp ULift.ringEquiv.symm.toRingHom := by
        refine IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : Polynomial ℤ)) ?_
        refine Polynomial.ringHom_ext' (Subsingleton.elim _ _) ?_
        change ptHom u ⟨algebraMap _ (LaurentPolynomial ℤ) Polynomial.X⟩ =
          ptHom v ⟨algebraMap _ (LaurentPolynomial ℤ) Polynomial.X⟩
        rw [show algebraMap _ (LaurentPolynomial ℤ) Polynomial.X = LaurentPolynomial.T 1 from
          Polynomial.toLaurent_X]
        exact huv
      ext ⟨x⟩
      exact congrArg (fun t => t x) this
    · rintro r ⟨r, rfl⟩
      obtain ⟨u, hu⟩ := (ptHom_bijective (.of (ULift.{u} (LaurentPolynomial ℤ))) R).2
        ((LaurentPolynomial.eval₂ (Int.castRingHom R) r).comp ULift.ringEquiv.toRingHom)
      refine ⟨u, trivial, ?_⟩
      change ptHom u _ = _
      rw [hu]
      exact (LaurentPolynomial.eval₂_T _ _ 1).trans (by simp)
  · -- the values of the variables may be any solution
    let Q := MvPolynomial (Fin n) ℤ ⧸ Ideal.span (Set.range f)
    have hev : ∀ (g : ULift.{u} Q →+* R) (p : MvPolynomial (Fin n) ℤ),
        MvPolynomial.aeval (fun i => g ⟨Ideal.Quotient.mk _ (MvPolynomial.X i)⟩) p =
          g ⟨Ideal.Quotient.mk _ p⟩ := by
      intro g p
      let x : Fin n → R := fun i =>
        g (ULift.up (Ideal.Quotient.mk (Ideal.span (Set.range f)) (MvPolynomial.X i)))
      have : (MvPolynomial.aeval x : MvPolynomial (Fin n) ℤ →ₐ[ℤ] R).toRingHom =
          (g.comp (ULift.ringEquiv.symm : Q ≃+* ULift.{u} Q).toRingHom).comp
            (Ideal.Quotient.mk (Ideal.span (Set.range f))) :=
        MvPolynomial.ringHom_ext' (Subsingleton.elim _ _) fun i => MvPolynomial.aeval_X x i
      exact congrArg (fun t => t p) this
    refine ⟨fun u _ j => ?_, fun u _ v _ huv => (ptHom_bijective _ R).1 ?_, fun x hx => ?_⟩
    · refine (hev (ptHom u) (f j)).trans ?_
      rw [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_range_self j))]
      exact map_zero _
    · ext ⟨y⟩
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
      refine (hev (ptHom u) p).symm.trans (Eq.trans ?_ (hev (ptHom v) p))
      exact congrArg (fun z => MvPolynomial.aeval z p) huv
    · have hle : ∀ p ∈ Ideal.span (Set.range f), (MvPolynomial.aeval x).toRingHom p = 0 := by
        intro p hp
        refine (RingHom.mem_ker).1 ((Ideal.span_le.2 ?_) hp)
        rintro _ ⟨j, rfl⟩
        exact hx j
      obtain ⟨u, hu⟩ := (ptHom_bijective (.of (ULift.{u} Q)) R).2
        ((Ideal.Quotient.lift _ _ hle).comp ULift.ringEquiv.toRingHom)
      refine ⟨u, trivial, funext fun i => ?_⟩
      change ptHom u _ = _
      rw [hu]
      exact MvPolynomial.aeval_X x i

end Arche.Lessons.Schemes.FunctorOfPoints
