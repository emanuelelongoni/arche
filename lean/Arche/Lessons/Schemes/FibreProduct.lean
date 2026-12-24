import Arche.Lessons.Schemes.ProductAffine

/-!
# Fibre products exist

Certificate for `geo.schemes.fibre-product.proof`. A fibre product is a pullback square
(`Defs.isPullback_iff`). Mathlib's construction of pullbacks of schemes is not used; Mathlib's
gluing of schemes `Scheme.GlueData` is, and with it the intersections of open subschemes.
-/

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace TensorProduct Arche.Lessons.Schemes.Defs
  Arche.Lessons.Schemes.Functor

namespace Arche.Lessons.Schemes.FibreProduct

variable {X Y S : Scheme.{u}}

/-- There is a fibre product of `p` and `q`. -/
def HasFP (p : X ⟶ S) (q : Y ⟶ S) : Prop :=
  ∃ (P : Scheme.{u}) (fst : P ⟶ X) (snd : P ⟶ Y), IsPullback fst snd p q

/-- Step 1. The part of a fibre product over open sets `U`, `V`, `W` is a fibre product of `U` and
`V` over `W`. -/
theorem isPullback_open {P : Scheme.{u}} {fst : P ⟶ X} {snd : P ⟶ Y} {p : X ⟶ S} {q : Y ⟶ S}
    (h : IsPullback fst snd p q) {U : X.Opens} {V : Y.Opens} {W : S.Opens} (hU : U ≤ p ⁻¹ᵁ W)
    (hV : V ≤ q ⁻¹ᵁ W) :
    IsPullback (fst.resLE U (fst ⁻¹ᵁ U ⊓ snd ⁻¹ᵁ V) inf_le_left)
      (snd.resLE V (fst ⁻¹ᵁ U ⊓ snd ⁻¹ᵁ V) inf_le_right) (p.resLE W U hU) (q.resLE W V hV) := by
  refine isPullback_iff.2 ⟨?_, fun T a b hab => ?_⟩
  · rw [← cancel_mono W.ι]
    simp [h.w]
  · have hab' : (a ≫ U.ι) ≫ p = (b ≫ V.ι) ≫ q := by
      have := congrArg (· ≫ W.ι) hab
      simpa using this
    have h1 := h.lift_fst _ _ hab'
    have h2 := h.lift_snd _ _ hab'
    have hr : Set.range (h.lift _ _ hab') ⊆ Set.range (fst ⁻¹ᵁ U ⊓ snd ⁻¹ᵁ V).ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨t, rfl⟩
      constructor
      · change fst (h.lift _ _ hab' t) ∈ U
        rw [← Scheme.Hom.comp_apply, h1]
        exact (a t).2
      · change snd (h.lift _ _ hab' t) ∈ V
        rw [← Scheme.Hom.comp_apply, h2]
        exact (b t).2
    refine ⟨IsOpenImmersion.lift _ _ hr, ⟨?_, ?_⟩, ?_⟩
    · rw [← cancel_mono U.ι, Category.assoc, Scheme.Hom.resLE_comp_ι,
        IsOpenImmersion.lift_fac_assoc, h1]
    · rw [← cancel_mono V.ι, Category.assoc, Scheme.Hom.resLE_comp_ι,
        IsOpenImmersion.lift_fac_assoc, h2]
    · rintro c ⟨rfl, rfl⟩
      rw [← cancel_mono (Scheme.Opens.ι _), IsOpenImmersion.lift_fac]
      exact h.hom_ext (by rw [h1]; simp) (by rw [h2]; simp)

/-! ### Step 2: a cover of one factor -/

/-- Fibre products `P i` of the sets `U i` of an open cover of `X` with `Y` over `S`. -/
structure Pieces (p : X ⟶ S) (q : Y ⟶ S) where
  /-- the index set -/
  ι : Type u
  /-- the open sets -/
  U : ι → X.Opens
  cover : ⨆ i, U i = ⊤
  /-- the fibre products -/
  P : ι → Scheme.{u}
  /-- the morphism to `X` -/
  fst : ∀ i, P i ⟶ X
  /-- the morphism to `Y` -/
  snd : ∀ i, P i ⟶ Y
  w : ∀ i, fst i ≫ p = snd i ≫ q
  mem : ∀ i x, fst i x ∈ U i
  exists_lift : ∀ (i : ι) (T : Scheme.{u}) (a : T ⟶ X) (b : T ⟶ Y), a ≫ p = b ≫ q →
    (∀ t, a t ∈ U i) → ∃ c : T ⟶ P i, c ≫ fst i = a ∧ c ≫ snd i = b
  hom_ext : ∀ (i : ι) (T : Scheme.{u}) (c d : T ⟶ P i), c ≫ fst i = d ≫ fst i →
    c ≫ snd i = d ≫ snd i → c = d

namespace Pieces

variable {p : X ⟶ S} {q : Y ⟶ S} (D : Pieces p q)

/-- `P_ij`, the inverse image of `X_i ∩ X_j` in `P_i`. -/
def V (i j : D.ι) : (D.P i).Opens := D.fst i ⁻¹ᵁ D.U j

/-- A morphism to `P_ij` is a pair of morphisms to `X` and `Y`. -/
theorem exists_lift_V (i j : D.ι) {T : Scheme.{u}} (a : T ⟶ X) (b : T ⟶ Y) (h : a ≫ p = b ≫ q)
    (hi : ∀ t, a t ∈ D.U i) (hj : ∀ t, a t ∈ D.U j) :
    ∃ c : T ⟶ D.V i j, c ≫ (D.V i j).ι ≫ D.fst i = a ∧ c ≫ (D.V i j).ι ≫ D.snd i = b := by
  obtain ⟨c, h1, h2⟩ := D.exists_lift i T a b h hi
  have hr : Set.range c ⊆ Set.range (D.V i j).ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨t, rfl⟩
    change D.fst i (c t) ∈ D.U j
    rw [← Scheme.Hom.comp_apply, h1]
    exact hj t
  refine ⟨IsOpenImmersion.lift _ c hr, ?_, ?_⟩
  · rw [IsOpenImmersion.lift_fac_assoc, h1]
  · rw [IsOpenImmersion.lift_fac_assoc, h2]

theorem hom_ext_V (i j : D.ι) {T : Scheme.{u}} {c d : T ⟶ D.V i j}
    (h1 : c ≫ (D.V i j).ι ≫ D.fst i = d ≫ (D.V i j).ι ≫ D.fst i)
    (h2 : c ≫ (D.V i j).ι ≫ D.snd i = d ≫ (D.V i j).ι ≫ D.snd i) : c = d := by
  rw [← cancel_mono (D.V i j).ι]
  exact D.hom_ext i T _ _ (by simpa using h1) (by simpa using h2)

theorem exists_t (i j : D.ι) : ∃ t : (D.V i j).toScheme ⟶ D.V j i,
    t ≫ (D.V j i).ι ≫ D.fst j = (D.V i j).ι ≫ D.fst i ∧
      t ≫ (D.V j i).ι ≫ D.snd j = (D.V i j).ι ≫ D.snd i :=
  D.exists_lift_V j i _ _ (by simp [D.w]) (fun t => t.2) (fun t => D.mem i _)

/-- `θ_ij`, the one isomorphism `P_ij ⟶ P_ji` that commutes with the morphisms to `X` and `Y`. -/
noncomputable def t (i j : D.ι) : (D.V i j).toScheme ⟶ D.V j i := (D.exists_t i j).choose

@[reassoc] theorem t_fst (i j : D.ι) :
    D.t i j ≫ (D.V j i).ι ≫ D.fst j = (D.V i j).ι ≫ D.fst i := (D.exists_t i j).choose_spec.1

@[reassoc] theorem t_snd (i j : D.ι) :
    D.t i j ≫ (D.V j i).ι ≫ D.snd j = (D.V i j).ι ≫ D.snd i := (D.exists_t i j).choose_spec.2

/-- The intersection `P_ij ∩ P_ik`. -/
noncomputable abbrev VV (i j k : D.ι) : Scheme.{u} := Limits.pullback (D.V i j).ι (D.V i k).ι

theorem VV_mem (i j k : D.ι) (x : D.VV i j k) :
    (Limits.pullback.fst (D.V i j).ι (D.V i k).ι ≫ (D.V i j).ι ≫ D.fst i) x ∈ D.U k := by
  rw [Limits.pullback.condition_assoc]
  exact (Limits.pullback.snd (D.V i j).ι (D.V i k).ι x).2

theorem exists_t' (i j k : D.ι) : ∃ s : D.VV i j k ⟶ D.VV j k i,
    s ≫ Limits.pullback.snd _ _ = Limits.pullback.fst _ _ ≫ D.t i j := by
  obtain ⟨c, h1, h2⟩ := D.exists_lift_V j k
    (Limits.pullback.fst (D.V i j).ι (D.V i k).ι ≫ (D.V i j).ι ≫ D.fst i)
    (Limits.pullback.fst (D.V i j).ι (D.V i k).ι ≫ (D.V i j).ι ≫ D.snd i)
    (by simp [D.w]) (fun x => (Limits.pullback.fst (D.V i j).ι (D.V i k).ι x).2) (D.VV_mem i j k)
  refine ⟨Limits.pullback.lift c (Limits.pullback.fst _ _ ≫ D.t i j) ?_,
    Limits.pullback.lift_snd _ _ _⟩
  refine D.hom_ext j _ _ _ ?_ ?_
  · simp only [Category.assoc, h1, t_fst]
  · simp only [Category.assoc, h2, t_snd]

/-- `θ_ij` maps `P_ij ∩ P_ik` to `P_ji ∩ P_jk`. -/
noncomputable def t' (i j k : D.ι) : D.VV i j k ⟶ D.VV j k i := (D.exists_t' i j k).choose

@[reassoc] theorem t'_snd (i j k : D.ι) :
    D.t' i j k ≫ Limits.pullback.snd _ _ = Limits.pullback.fst _ _ ≫ D.t i j :=
  (D.exists_t' i j k).choose_spec

@[reassoc] theorem t'_fst (i j k : D.ι) :
    D.t' i j k ≫ Limits.pullback.fst _ _ ≫ (D.V j k).ι ≫ D.fst j =
      Limits.pullback.fst _ _ ≫ (D.V i j).ι ≫ D.fst i := by
  rw [Limits.pullback.condition_assoc, t'_snd_assoc, t_fst]

@[reassoc] theorem t'_fst' (i j k : D.ι) :
    D.t' i j k ≫ Limits.pullback.fst _ _ ≫ (D.V j k).ι ≫ D.snd j =
      Limits.pullback.fst _ _ ≫ (D.V i j).ι ≫ D.snd i := by
  rw [Limits.pullback.condition_assoc, t'_snd_assoc, t_snd]

/-- The conditions for gluing hold, because both sides commute with the morphisms to `X` and
`Y`. -/
noncomputable def glueData : Scheme.GlueData.{u} where
  J := D.ι
  U := D.P
  V ij := D.V ij.1 ij.2
  f i j := (D.V i j).ι
  f_id i := by
    have : (D.V i i).ι.opensRange = ⊤ := by
      rw [Scheme.Opens.opensRange_ι]
      exact top_le_iff.1 fun x _ => D.mem i x
    exact isIso_of_isOpenImmersion_of_opensRange_eq_top _ this
  t i j := D.t i j
  t_id i := D.hom_ext_V i i (by rw [t_fst, Category.id_comp]) (by rw [t_snd, Category.id_comp])
  t' i j k := D.t' i j k
  t_fac i j k := D.t'_snd i j k
  cocycle i j k := by
    rw [← cancel_mono (Limits.pullback.fst (D.V i j).ι (D.V i k).ι)]
    refine D.hom_ext_V i j ?_ ?_
    · simp only [Category.assoc, Category.id_comp, t'_fst]
    · simp only [Category.assoc, Category.id_comp, t'_fst']
  f_open i j := inferInstance

/-- The glued scheme. -/
noncomputable abbrev glued : Scheme.{u} := D.glueData.glued

/-- The inclusion of `P_i`. -/
noncomputable abbrev incl (i : D.ι) : D.P i ⟶ D.glued := D.glueData.ι i

instance (i : D.ι) : IsOpenImmersion (D.incl i) := D.glueData.ι_isOpenImmersion i

theorem glue_condition (i j : D.ι) : D.t i j ≫ (D.V j i).ι ≫ D.incl j = (D.V i j).ι ≫ D.incl i :=
  D.glueData.glue_condition i j

/-- The projections of the glued scheme. -/
theorem exists_proj {Z : Scheme.{u}} (g : ∀ i, D.P i ⟶ Z)
    (hg : ∀ i j, D.t i j ≫ (D.V j i).ι ≫ g j = (D.V i j).ι ≫ g i) :
    ∃ π : D.glued ⟶ Z, ∀ i, D.incl i ≫ π = g i :=
  ⟨Limits.Multicoequalizer.desc D.glueData.diagram Z g fun ij => by
    refine (hg ij.1 ij.2).symm.trans (Category.assoc _ _ _).symm,
    fun i => Limits.Multicoequalizer.π_desc D.glueData.diagram Z g _ i⟩

/-- Step 2. The glued scheme is a fibre product of `X` and `Y`. -/
theorem hasFP (D : Pieces p q) : HasFP p q := by
  obtain ⟨πX, hX⟩ := D.exists_proj D.fst fun i j => D.t_fst i j
  obtain ⟨πY, hY⟩ := D.exists_proj D.snd fun i j => D.t_snd i j
  have hjoint : ∀ x : D.glued, ∃ (i : D.ι) (y : D.P i), D.incl i y = x :=
    D.glueData.ι_jointly_surjective
  -- `πX⁻¹(X_i)` is `P_i`
  have hpre : ∀ (i : D.ι) (x : D.glued), πX x ∈ D.U i → x ∈ Set.range (D.incl i) := by
    intro i x hx
    obtain ⟨j, y, rfl⟩ := hjoint x
    rw [← Scheme.Hom.comp_apply, hX] at hx
    refine ⟨(D.V i j).ι (D.t j i ⟨y, hx⟩), ?_⟩
    have := congrArg (fun f => f (⟨y, hx⟩ : D.V j i)) (D.glue_condition j i)
    exact this
  refine ⟨D.glued, πX, πY, isPullback_iff.2 ⟨?_, fun T a b hab => ?_⟩⟩
  · refine hom_ext_family D.incl hjoint fun i => ?_
    rw [← Category.assoc, ← Category.assoc, hX, hY, D.w]
  -- the sets `T_i`
  have hT : ⨆ i, a ⁻¹ᵁ D.U i = ⊤ := by
    rw [← Scheme.Hom.preimage_iSup, D.cover]; rfl
  refine existsUnique_of_exists_of_unique ?_ ?_
  · have h1 : ∀ i, ∃ c : (a ⁻¹ᵁ D.U i).toScheme ⟶ D.P i,
        c ≫ D.fst i = (a ⁻¹ᵁ D.U i).ι ≫ a ∧ c ≫ D.snd i = (a ⁻¹ᵁ D.U i).ι ≫ b := fun i =>
      D.exists_lift i _ _ _ (by rw [Category.assoc, hab, Category.assoc]) fun t => t.2
    choose c hc1 hc2 using h1
    obtain ⟨d, hd, -⟩ := existsUnique_glue _ hT (fun i => c i ≫ D.incl i) fun i j => by
      -- both are the morphism to `P_ij` that belongs to the same pair
      obtain ⟨m, hm1, hm2⟩ := D.exists_lift_V i j ((a ⁻¹ᵁ D.U i ⊓ a ⁻¹ᵁ D.U j).ι ≫ a)
        ((a ⁻¹ᵁ D.U i ⊓ a ⁻¹ᵁ D.U j).ι ≫ b) (by rw [Category.assoc, hab, Category.assoc])
        (fun t => t.2.1) (fun t => t.2.2)
      have e1 : T.homOfLE (inf_le_left : a ⁻¹ᵁ D.U i ⊓ a ⁻¹ᵁ D.U j ≤ _) ≫ c i =
          m ≫ (D.V i j).ι := D.hom_ext i _ _ _
        (by rw [Category.assoc, hc1, Category.assoc, hm1, Scheme.homOfLE_ι_assoc])
        (by rw [Category.assoc, hc2, Category.assoc, hm2, Scheme.homOfLE_ι_assoc])
      have e2 : T.homOfLE (inf_le_right : a ⁻¹ᵁ D.U i ⊓ a ⁻¹ᵁ D.U j ≤ _) ≫ c j =
          m ≫ D.t i j ≫ (D.V j i).ι := D.hom_ext j _ _ _
        (by rw [Category.assoc, hc1, Category.assoc, Category.assoc, t_fst, hm1,
          Scheme.homOfLE_ι_assoc])
        (by rw [Category.assoc, hc2, Category.assoc, Category.assoc, t_snd, hm2,
          Scheme.homOfLE_ι_assoc])
      rw [← Category.assoc, ← Category.assoc, e1, e2, Category.assoc, Category.assoc,
        Category.assoc, glue_condition]
    refine ⟨d, hom_ext_opens _ hT fun i => ?_, hom_ext_opens _ hT fun i => ?_⟩
    · rw [← Category.assoc, hd, Category.assoc, hX, hc1]
    · rw [← Category.assoc, hd, Category.assoc, hY, hc2]
  · rintro c d ⟨hc1, hc2⟩ ⟨hd1, hd2⟩
    refine hom_ext_opens _ hT fun i => ?_
    have hr : ∀ e : T ⟶ D.glued, e ≫ πX = a →
        Set.range ((a ⁻¹ᵁ D.U i).ι ≫ e) ⊆ Set.range (D.incl i) := by
      rintro e he _ ⟨t, rfl⟩
      refine hpre i _ ?_
      rw [Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply e, he]
      exact t.2
    rw [← IsOpenImmersion.lift_fac (D.incl i) _ (hr c hc1),
      ← IsOpenImmersion.lift_fac (D.incl i) _ (hr d hd1)]
    congr 1
    refine D.hom_ext i _ _ _ ?_ ?_
    · rw [← hX, ← Category.assoc, IsOpenImmersion.lift_fac, ← Category.assoc,
        IsOpenImmersion.lift_fac, Category.assoc, Category.assoc, hc1, hd1]
    · rw [← hY, ← Category.assoc, IsOpenImmersion.lift_fac, ← Category.assoc,
        IsOpenImmersion.lift_fac, Category.assoc, Category.assoc, hc2, hd2]

end Pieces

/-- Step 2. If the sets `U i` cover `X` and have fibre products with `Y`, so has `X`. -/
theorem hasFP_of_cover (p : X ⟶ S) (q : Y ⟶ S) {ι : Type u} (U : ι → X.Opens)
    (hU : ⨆ i, U i = ⊤) (h : ∀ i, HasFP ((U i).ι ≫ p) q) : HasFP p q := by
  choose P fst snd hP using h
  exact Pieces.hasFP
    { ι := ι, U := U, cover := hU, P := P, fst := fun i => fst i ≫ (U i).ι, snd := snd
      w := fun i => by rw [Category.assoc, (hP i).w]
      mem := fun i x => by rw [Scheme.Hom.comp_apply]; exact (fst i x).2
      exists_lift := fun i T a b hab ha => by
        have hr : Set.range a ⊆ Set.range (U i).ι := by
          rw [Scheme.Opens.range_ι]; rintro _ ⟨t, rfl⟩; exact ha t
        have hf := IsOpenImmersion.lift_fac (U i).ι a hr
        have hw : IsOpenImmersion.lift (U i).ι a hr ≫ (U i).ι ≫ p = b ≫ q := by
          rw [← Category.assoc, hf, hab]
        exact ⟨(hP i).lift _ _ hw, by rw [← Category.assoc, (hP i).lift_fst, hf],
          (hP i).lift_snd _ _ hw⟩
      hom_ext := fun i T c d h1 h2 => (hP i).hom_ext
        (by rw [← cancel_mono (U i).ι]; simpa using h1) h2 }

/-! ### Step 3: the three cases -/

theorem HasFP.symm {p : X ⟶ S} {q : Y ⟶ S} (h : HasFP p q) : HasFP q p := by
  obtain ⟨P, f, g, h⟩ := h
  exact ⟨P, g, f, h.flip⟩

/-- Fibre products of affine schemes, from `geo.schemes.product-affine`. -/
theorem hasFP_affine [IsAffine X] [IsAffine Y] [IsAffine S] (p : X ⟶ S) (q : Y ⟶ S) :
    HasFP p q := by
  obtain ⟨φ, hφ⟩ := ((main X Γ(S, ⊤)).2.2.2.2.1 Γ(X, ⊤)).2 (X.isoSpec.inv ≫ p ≫ S.isoSpec.hom)
  obtain ⟨ψ, hψ⟩ := ((main X Γ(S, ⊤)).2.2.2.2.1 Γ(Y, ⊤)).2 (Y.isoSpec.inv ≫ q ≫ S.isoSpec.hom)
  let _ := φ.hom.toAlgebra
  let _ := ψ.hom.toAlgebra
  have h := ProductAffine.isPullback (A := Γ(S, ⊤)) (B := Γ(X, ⊤)) (C := Γ(Y, ⊤))
  refine ⟨_, _, _, h.of_iso (Iso.refl _) X.isoSpec.symm Y.isoSpec.symm S.isoSpec.symm
    (fst' := _ ≫ X.isoSpec.inv) (snd' := _ ≫ Y.isoSpec.inv) (Category.id_comp _).symm
    (Category.id_comp _).symm ?_ ?_⟩
  · change Spec.map φ ≫ _ = _
    rw [hφ]; simp
  · change Spec.map ψ ≫ _ = _
    rw [hψ]; simp

/-- The affine open sets, as an index set. -/
abbrev Aff (X : Scheme.{u}) : Type u := {V : X.Opens // IsAffineOpen V ∧ V ≤ ⊤}

/-- A fibre product over an open set `W ⊆ S` of the inverse images of `W` in `X` and `Y` is also
a fibre product of the inverse image in `X` with `Y` over `S`. -/
theorem hasFP_of_base (p : X ⟶ S) (q : Y ⟶ S) (W : S.Opens)
    (h : HasFP (p.resLE W (p ⁻¹ᵁ W) le_rfl) (q.resLE W (q ⁻¹ᵁ W) le_rfl)) :
    HasFP ((p ⁻¹ᵁ W).ι ≫ p) q := by
  obtain ⟨P, f, g, h⟩ := h
  refine ⟨P, f, g ≫ (q ⁻¹ᵁ W).ι, isPullback_iff.2 ⟨?_, fun T a b hab => ?_⟩⟩
  · have := congrArg (· ≫ W.ι) h.w
    simpa using this
  · have hr : Set.range b ⊆ Set.range (q ⁻¹ᵁ W).ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨t, rfl⟩
      change q (b t) ∈ W
      rw [← Scheme.Hom.comp_apply, ← hab]
      simp only [Scheme.Hom.comp_apply]
      exact (a t).2
    have hf := IsOpenImmersion.lift_fac (q ⁻¹ᵁ W).ι b hr
    have hw : a ≫ p.resLE W (p ⁻¹ᵁ W) le_rfl =
        IsOpenImmersion.lift (q ⁻¹ᵁ W).ι b hr ≫ q.resLE W (q ⁻¹ᵁ W) le_rfl := by
      rw [← cancel_mono W.ι, Category.assoc, Category.assoc, Scheme.Hom.resLE_comp_ι,
        Scheme.Hom.resLE_comp_ι, ← Category.assoc _ _ q, hf, hab]
    refine ⟨h.lift _ _ hw, ⟨h.lift_fst _ _ hw, by rw [← Category.assoc, h.lift_snd, hf]⟩, ?_⟩
    rintro c ⟨h1, h2⟩
    refine h.hom_ext (by rw [h1, h.lift_fst]) ?_
    rw [h.lift_snd, ← cancel_mono (q ⁻¹ᵁ W).ι, hf, Category.assoc, h2]

/-- Step 3. Fibre products exist: first for `S` and `Y` affine, then for `S` affine, then in
general. -/
theorem hasFP (p : X ⟶ S) (q : Y ⟶ S) : HasFP p q := by
  have h1 : ∀ {X Y S : Scheme.{u}} [IsAffine Y] [IsAffine S] (p : X ⟶ S) (q : Y ⟶ S),
      HasFP p q := fun {X Y S} _ _ p q =>
    hasFP_of_cover p q (fun V : Aff X => V.1) (iSup_affine_le ⊤) fun V =>
      haveI : IsAffine V.1 := V.2.1
      hasFP_affine _ _
  have h2 : ∀ {X Y S : Scheme.{u}} [IsAffine S] (p : X ⟶ S) (q : Y ⟶ S),
      HasFP p q := fun {X Y S} _ p q =>
    (hasFP_of_cover q p (fun V : Aff Y => V.1) (iSup_affine_le ⊤) fun V =>
      haveI : IsAffine V.1 := V.2.1
      (h1 p (V.1.ι ≫ q)).symm).symm
  refine hasFP_of_cover p q (fun W : Aff S => p ⁻¹ᵁ W.1) ?_ fun W =>
    haveI : IsAffine W.1 := W.2.1
    hasFP_of_base p q W.1 (h2 _ _)
  rw [← Scheme.Hom.preimage_iSup, iSup_affine_le ⊤]; rfl

/-- The ring `O(U) ⊗ O(V)` over `O(W)`, for open sets with `p(U) ⊆ W` and `q(V) ⊆ W`. -/
abbrev Tens (p : X ⟶ S) (q : Y ⟶ S) {U : X.Opens} {V : Y.Opens} {W : S.Opens}
    (hU : U ≤ p ⁻¹ᵁ W) (hV : V ≤ q ⁻¹ᵁ W) : CommRingCat.{u} :=
  letI := (p.appLE W U hU).hom.toAlgebra
  letI := (q.appLE W V hV).hom.toAlgebra
  .of (Γ(X, U) ⊗[Γ(S, W)] Γ(Y, V))

/-- The ring map `s ↦ s ⊗ 1`. -/
noncomputable abbrev tl (p : X ⟶ S) (q : Y ⟶ S) {U : X.Opens} {V : Y.Opens} {W : S.Opens}
    (hU : U ≤ p ⁻¹ᵁ W) (hV : V ≤ q ⁻¹ᵁ W) : Γ(X, U) ⟶ Tens p q hU hV :=
  letI := (p.appLE W U hU).hom.toAlgebra
  letI := (q.appLE W V hV).hom.toAlgebra
  CommRingCat.ofHom (ProductAffine.inl Γ(S, W) Γ(X, U) Γ(Y, V))

/-- The ring map `t ↦ 1 ⊗ t`. -/
noncomputable abbrev tr (p : X ⟶ S) (q : Y ⟶ S) {U : X.Opens} {V : Y.Opens} {W : S.Opens}
    (hU : U ≤ p ⁻¹ᵁ W) (hV : V ≤ q ⁻¹ᵁ W) : Γ(Y, V) ⟶ Tens p q hU hV :=
  letI := (p.appLE W U hU).hom.toAlgebra
  letI := (q.appLE W V hV).hom.toAlgebra
  CommRingCat.ofHom (ProductAffine.inr Γ(S, W) Γ(X, U) Γ(Y, V))

/-- Over affine open sets the fibre product is the spectrum of the tensor product. -/
theorem exists_iso_tensor {P : Scheme.{u}} {fst : P ⟶ X} {snd : P ⟶ Y} {p : X ⟶ S} {q : Y ⟶ S}
    (h : IsPullback fst snd p q) {U : X.Opens} {V : Y.Opens} {W : S.Opens} (hU : U ≤ p ⁻¹ᵁ W)
    (hV : V ≤ q ⁻¹ᵁ W) (aU : IsAffineOpen U) (aV : IsAffineOpen V) (aW : IsAffineOpen W) :
    ∃ e : (fst ⁻¹ᵁ U ⊓ snd ⁻¹ᵁ V).toScheme ≅ Spec (Tens p q hU hV),
      e.hom ≫ Spec.map (tl p q hU hV) ≫ aU.fromSpec = (fst ⁻¹ᵁ U ⊓ snd ⁻¹ᵁ V).ι ≫ fst ∧
      e.hom ≫ Spec.map (tr p q hU hV) ≫ aV.fromSpec = (fst ⁻¹ᵁ U ⊓ snd ⁻¹ᵁ V).ι ≫ snd := by
  have h1 := isPullback_open h hU hV
  let _ := (p.appLE W U hU).hom.toAlgebra
  let _ := (q.appLE W V hV).hom.toAlgebra
  have h2 := ProductAffine.isPullback (A := Γ(S, W)) (B := Γ(X, U)) (C := Γ(Y, V))
  have h3 := h2.of_iso (Iso.refl _) aU.isoSpec.symm aV.isoSpec.symm aW.isoSpec.symm
    (fst' := Spec.map (tl p q hU hV) ≫ aU.isoSpec.inv)
    (snd' := Spec.map (tr p q hU hV) ≫ aV.isoSpec.inv)
    (f' := p.resLE W U hU) (g' := q.resLE W V hV)
    (Category.id_comp _).symm (Category.id_comp _).symm (by
      change Spec.map (p.appLE W U hU) ≫ _ = _
      rw [← cancel_mono W.ι]
      simp only [Iso.symm_hom, Category.assoc, Scheme.Hom.resLE_comp_ι, IsAffineOpen.isoSpec_inv_ι,
        IsAffineOpen.isoSpec_inv_ι_assoc]
      exact aW.SpecMap_appLE_fromSpec p aU hU) (by
      change Spec.map (q.appLE W V hV) ≫ _ = _
      rw [← cancel_mono W.ι]
      simp only [Iso.symm_hom, Category.assoc, Scheme.Hom.resLE_comp_ι, IsAffineOpen.isoSpec_inv_ι,
        IsAffineOpen.isoSpec_inv_ι_assoc]
      exact aW.SpecMap_appLE_fromSpec q aV hV)
  refine ⟨h1.isoIsPullback _ _ h3, ?_, ?_⟩
  · rw [← aU.isoSpec_inv_ι, ← Category.assoc (Spec.map _), ← Category.assoc,
      h1.isoIsPullback_hom_fst _ _ h3, Scheme.Hom.resLE_comp_ι]
  · rw [← aV.isoSpec_inv_ι, ← Category.assoc (Spec.map _), ← Category.assoc,
      h1.isoIsPullback_hom_snd _ _ h3, Scheme.Hom.resLE_comp_ι]

/-- Certifies `geo.schemes.fibre-product.proof`. -/
theorem main_theorem (p : X ⟶ S) (q : Y ⟶ S) :
    -- existence
    (∃ (P : Scheme.{u}) (fst : P ⟶ X) (snd : P ⟶ Y), IsPullback fst snd p q) ∧
    ∀ (P : Scheme.{u}) (fst : P ⟶ X) (snd : P ⟶ Y), IsPullback fst snd p q →
      -- open subsets
      (∀ (U : X.Opens) (V : Y.Opens) (W : S.Opens) (hU : U ≤ p ⁻¹ᵁ W) (hV : V ≤ q ⁻¹ᵁ W),
        IsPullback (fst.resLE U (fst ⁻¹ᵁ U ⊓ snd ⁻¹ᵁ V) inf_le_left)
          (snd.resLE V (fst ⁻¹ᵁ U ⊓ snd ⁻¹ᵁ V) inf_le_right)
          (p.resLE W U hU) (q.resLE W V hV)) ∧
      -- the cover by spectra of tensor products
      ∀ z : P, ∃ (U : X.Opens) (V : Y.Opens) (W : S.Opens) (hU : U ≤ p ⁻¹ᵁ W)
        (hV : V ≤ q ⁻¹ᵁ W), IsAffineOpen U ∧ IsAffineOpen V ∧ IsAffineOpen W ∧
          z ∈ fst ⁻¹ᵁ U ⊓ snd ⁻¹ᵁ V ∧
          Nonempty ((fst ⁻¹ᵁ U ⊓ snd ⁻¹ᵁ V).toScheme ≅ Spec (Tens p q hU hV)) := by
  refine ⟨hasFP p q, fun P fst snd h => ⟨fun U V W hU hV => isPullback_open h hU hV, fun z => ?_⟩⟩
  obtain ⟨W, hW⟩ := Opens.mem_iSup.1
    ((iSup_affine_le (⊤ : S.Opens)).ge (trivial : p (fst z) ∈ ⊤))
  have hW' : q (snd z) ∈ W.1 := by
    rw [← Scheme.Hom.comp_apply, ← h.w]; exact hW
  obtain ⟨U, hU⟩ := Opens.mem_iSup.1 ((iSup_affine_le (p ⁻¹ᵁ W.1)).ge hW)
  obtain ⟨V, hV⟩ := Opens.mem_iSup.1 ((iSup_affine_le (q ⁻¹ᵁ W.1)).ge hW')
  obtain ⟨e, -⟩ := exists_iso_tensor h U.2.2 V.2.2 U.2.1 V.2.1 W.2.1
  exact ⟨U.1, V.1, W.1, U.2.2, V.2.2, U.2.1, V.2.1, W.2.1, ⟨hU, hV⟩, ⟨e⟩⟩

end Arche.Lessons.Schemes.FibreProduct
