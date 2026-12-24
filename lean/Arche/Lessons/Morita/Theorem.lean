import Arche.Lessons.Morita.Shared

/-! Morita's theorem: two natural maps are isomorphisms for one module, and every module is a
cokernel between sums of copies of that module. -/

namespace Arche.Lessons.Morita.Theorem

open CategoryTheory CategoryTheory.Limits MulOpposite DirectSum
open Arche.Lessons.Modules.TensorHom Arche.Lessons.Morita.Shared

universe u

noncomputable section

attribute [local instance] Classical.propDecidable

/-! ### The idea -/

section Idea
variable {A : Type u} [Ring A]

/-- The sum `X^(I)` of copies of `X`. -/
abbrev copies (X : ModuleCat.{u} A) (I : Type u) : ModuleCat.{u} A :=
  (ModuleCat.coproductCocone fun _ : I => X).pt

/-- `X` generates: every module is the image of a sum of copies of `X`. -/
def Covers (X : ModuleCat.{u} A) : Prop :=
  ∀ M : ModuleCat.{u} A, ∃ (I : Type u) (f : copies X I ⟶ M), Function.Surjective f

/-- A natural map between functors that preserve cokernels and direct sums is an isomorphism for
every module as soon as it is one for a module from which all others arise. -/
theorem everywhere {L L' : ModuleCat.{u} A ⥤ ModuleCat.{u} A} [L.Additive] [L'.Additive]
    [PreservesFiniteColimits L] [PreservesFiniteColimits L']
    [∀ I : Type u, PreservesColimitsOfShape (Discrete I) L]
    [∀ I : Type u, PreservesColimitsOfShape (Discrete I) L']
    (a : L ⟶ L') (X : ModuleCat.{u} A) (hX : Covers X) (h : IsIso (a.app X))
    (M : ModuleCat.{u} A) : IsIso (a.app M) := by
  -- sums of copies
  have hs (I : Type u) : IsIso (a.app (copies X I)) := by
    have : IsIso (Functor.whiskerLeft (Discrete.functor fun _ : I => X) a) :=
      (NatTrans.isIso_iff_isIso_app _).2 fun _ => h
    exact isIso_app_coconePt_of_preservesColimit _ a _ (ModuleCat.coproductCoconeIsColimit _)
  -- the exact sequence `X^(J) → X^(I) → M → 0`
  obtain ⟨I, g, hg⟩ := hX M
  obtain ⟨J, f, hf⟩ := hX (ModuleCat.of A (LinearMap.ker g.hom))
  let k : copies X J ⟶ copies X I := f ≫ ModuleCat.ofHom (LinearMap.ker g.hom).subtype
  have hk : k ≫ g = 0 := by
    ext x : 2
    exact (f.hom x).2
  let T : ShortComplex (ModuleCat.{u} A) := ShortComplex.mk k g hk
  have hT : T.Exact := T.moduleCat_exact_iff.2 fun x hx => by
    obtain ⟨y, hy⟩ := hf ⟨x, hx⟩
    exact ⟨y, congrArg Subtype.val hy⟩
  have hge : Epi g := (ModuleCat.epi_iff_surjective g).2 hg
  have h1 : (T.map L).Exact := hT.map_of_epi_of_preservesCokernel L hge inferInstance
  have h2 : (T.map L').Exact := hT.map_of_epi_of_preservesCokernel L' hge inferInstance
  have bij {Y : ModuleCat.{u} A} (hY : IsIso (a.app Y)) : Function.Bijective (a.app Y) :=
    (ConcreteCategory.isIso_iff_bijective _).1 hY
  have nat {Y Z : ModuleCat.{u} A} (q : Y ⟶ Z) :
      (L'.map q).hom.toAddMonoidHom.comp (a.app Y).hom.toAddMonoidHom =
        (a.app Z).hom.toAddMonoidHom.comp (L.map q).hom.toAddMonoidHom :=
    AddMonoidHom.ext fun x => (congrArg (fun r => r.hom x) (a.naturality q)).symm
  -- the five lemma
  refine (ConcreteCategory.isIso_iff_bijective _).2 ?_
  exact AddMonoidHom.bijective_of_surjective_of_bijective_of_right_exact
    (L.map k).hom.toAddMonoidHom (L.map g).hom.toAddMonoidHom
    (L'.map k).hom.toAddMonoidHom (L'.map g).hom.toAddMonoidHom
    (a.app _).hom.toAddMonoidHom (a.app _).hom.toAddMonoidHom (a.app _).hom.toAddMonoidHom
    (nat k) (nat g) ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 h1)
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 h2)
    (bij (hs J)).2 (bij (hs I))
    ((ModuleCat.epi_iff_surjective (L.map g)).1 inferInstance)
    ((ModuleCat.epi_iff_surjective (L'.map g)).1 inferInstance)

end Idea

variable (R : Type u) (P : Type u) [Ring R] [AddCommGroup P] [Module Rᵐᵒᵖ P]

/-! ### Step 2 -/

instance : (F R P).Additive where
  map_add := rfl

instance : PreservesFiniteLimits (F R P) := have := (adj R P).rightAdjoint_preservesLimits; inferInstance

instance : PreservesColimitsOfSize.{u, u} (G R P) := (adj R P).leftAdjoint_preservesColimits

instance : PreservesFiniteColimits (G R P) := inferInstance

instance : (G R P).Additive := (adj R P).left_adjoint_additive

/-- As `P` is projective, `F` takes surjective maps to surjective maps. -/
lemma F_epi [Module.Projective Rᵐᵒᵖ P] : (F R P).PreservesEpimorphisms where
  preserves {M N} f hf := (ModuleCat.epi_iff_surjective _).2 fun v => by
    obtain ⟨w, hw⟩ := Module.projective_lifting_property f.hom (val v)
      ((ModuleCat.epi_iff_surjective f).1 hf)
    exact ⟨w, hw⟩

/-- `F` takes exact sequences to exact sequences, so it preserves cokernels. -/
lemma F_cokernels [Module.Projective Rᵐᵒᵖ P] : PreservesFiniteColimits (F R P) := by
  have := F_epi R P
  have := (F R P).preservesHomology_of_preservesEpis_and_kernels
  exact (F R P).preservesFiniteColimits_of_preservesHomology

section Sums
variable {I : Type u} (Z : I → RightMod R)

/-- The map `⨁ F(M_i) → F(⨁ M_i)`. -/
def sumMap : (⨁ i, RightHom R P (Z i)) →ₗ[(S R P)ᵐᵒᵖ] RightHom R P (⨁ i, Z i) :=
  DirectSum.toModule _ _ _ fun i => postcomp (DirectSum.lof Rᵐᵒᵖ I (fun i => Z i) i)

lemma sumMap_apply (x : ⨁ i, RightHom R P (Z i)) (p : P) (i : I) :
    (val (sumMap R P Z x) p : ⨁ i, Z i) i = val (x i) p := by
  induction x using DirectSum.induction_on with
  | zero => rw [map_zero]; rfl
  | of j v =>
    have h : sumMap R P Z (DirectSum.of _ j v) =
        postcomp (DirectSum.lof Rᵐᵒᵖ I (fun i => Z i) j) v := DirectSum.toModule_lof _ _ _
    rw [h]
    change (DirectSum.of (fun i => Z i) j (val v p)) i = _
    by_cases hij : j = i
    · subst hij; rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hij), DirectSum.of_eq_of_ne _ _ _ (Ne.symm hij)]; rfl
  | add x y hx hy =>
    rw [map_add, DirectSum.add_apply]
    change ((val (sumMap R P Z x) p : ⨁ i, Z i) + (val (sumMap R P Z y) p)) i =
      val (x i) p + val (y i) p
    rw [DirectSum.add_apply, hx, hy]

/-- A linear map from `P` to a direct sum takes the finitely many generators of `P` into finitely
many summands, so it is a finite sum of maps `P → M_i`. -/
lemma sumMap_bijective [Module.Finite Rᵐᵒᵖ P] : Function.Bijective (sumMap R P Z) := by
  refine ⟨fun x y h => ?_, fun v => ?_⟩
  · refine DFinsupp.ext fun i => right_ext fun p => ?_
    exact (sumMap_apply R P Z x p i).symm.trans ((congrArg
      (fun y : RightHom R P (⨁ i, Z i) => (val y p : ⨁ i, Z i) i) h).trans (sumMap_apply R P Z y p i))
  · obtain ⟨t, ht⟩ := Module.Finite.fg_top (R := Rᵐᵒᵖ) (M := P)
    let s : Finset I := t.biUnion fun p => DFinsupp.support (val v p)
    let c (i : I) : RightHom R P (Z i) := (DirectSum.component Rᵐᵒᵖ I (fun i => Z i) i).comp (val v)
    refine ⟨∑ i ∈ s, DirectSum.of (fun i => RightHom R P (Z i)) i (c i), ?_⟩
    have key : val (sumMap R P Z (∑ i ∈ s, DirectSum.of (fun i => RightHom R P (Z i)) i (c i))) =
        val v := by
      refine LinearMap.ext_on ht fun p hp => DFinsupp.ext fun i => ?_
      refine (sumMap_apply R P Z _ p i).trans ?_
      by_cases hi : i ∈ s
      · rw [DirectSum.sum_apply, Finset.sum_eq_single i, DirectSum.of_eq_same]
        · rfl
        · intro j _ hj; exact DirectSum.of_eq_of_ne _ _ _ (Ne.symm hj)
        · exact fun h => absurd hi h
      · rw [DirectSum.sum_apply, Finset.sum_eq_zero]
        · have : i ∉ DFinsupp.support (val v p) := fun h =>
            hi (Finset.mem_biUnion.2 ⟨p, hp, h⟩)
          exact (DFinsupp.notMem_support_iff.1 this).symm
        · intro j hj
          exact DirectSum.of_eq_of_ne _ _ _ (fun h => hi (h ▸ hj))
    exact key

end Sums

/-- As `P` is finitely generated, `F` preserves direct sums. -/
lemma F_sums [Module.Finite Rᵐᵒᵖ P] (I : Type u) :
    PreservesColimitsOfShape (Discrete I) (F R P) := by
  have key (Z : I → RightMod R) : PreservesColimit (Discrete.functor Z) (F R P) := by
    refine preservesColimit_of_preserves_colimit_cocone (ModuleCat.coproductCoconeIsColimit Z) ?_
    refine (isColimitMapCoconeCofanMkEquiv (F R P) Z _).symm ?_
    refine IsColimit.ofIsoColimit
      (ModuleCat.coproductCoconeIsColimit fun i => (F R P).obj (Z i)) ?_
    refine Cofan.ext (LinearEquiv.ofBijective _ (sumMap_bijective R P Z)).toModuleIso fun i => ?_
    refine ModuleCat.hom_ext (LinearMap.ext fun v => ?_)
    exact DirectSum.toModule_lof (R := (S R P)ᵐᵒᵖ)
      (φ := fun i => postcomp (DirectSum.lof Rᵐᵒᵖ I (fun i => Z i) i)) i v
  exact ⟨fun {K} => by
    have := key fun i => K.obj ⟨i⟩
    exact preservesColimit_of_iso_diagram _ (Discrete.natIsoFunctor (F := K)).symm⟩

/-! ### Step 3 -/

/-- For `M = P` the map `ε` is `S ⊗ P → P`, `s ⊗ p ↦ s p`, with the inverse `p ↦ 1 ⊗ p`. -/
lemma eps_P : Function.Bijective (epsMap R P P) := by
  let one : RightHom R P P := (LinearMap.id : P →ₗ[Rᵐᵒᵖ] P)
  refine Function.bijective_iff_has_inverse.2
    ⟨fun p => pure _ one p, fun x => ?_, fun p => epsMap_pure R P P one p⟩
  have h : (val (etaMap R P (RightHom R P P) one)).comp (epsMap R P P) = LinearMap.id :=
    tensor_ext fun s p => (congrArg (fun y => pure (S R P) one y) (epsMap_pure R P P s p)).trans
      ((pure_rules (S R P)).2.2 one (val s) p).symm
  exact LinearMap.congr_fun h x

/-- As `P` is a generator, every module is the image of a sum of copies of `P`: a sum of copies of
`P` maps onto a sum of copies of `R`, and this onto `M`. -/
lemma covers_P (h : IsGenerator R P) : Covers (ModuleCat.of Rᵐᵒᵖ P) := by
  obtain ⟨n, -, f, hf⟩ := h
  intro M
  let q (m : M) : R →ₗ[Rᵐᵒᵖ] M :=
    { toFun := fun r => op r • m
      map_add' := fun a b => add_smul (op a) (op b) m
      map_smul' := fun r a => by
        rw [RingHom.id_apply, ← mul_smul]; rfl }
  let g : (⨁ _ : M × Fin n, P) →ₗ[Rᵐᵒᵖ] M := DirectSum.toModule Rᵐᵒᵖ (M × Fin n) M fun j =>
    ((q j.1).comp f).comp (LinearMap.single Rᵐᵒᵖ (fun _ : Fin n => P) j.2)
  refine ⟨M × Fin n, ModuleCat.ofHom g, fun m => ?_⟩
  obtain ⟨v, hv⟩ := hf 1
  let x (i : Fin n) : ⨁ _ : M × Fin n, P := DirectSum.lof Rᵐᵒᵖ (M × Fin n) (fun _ => P) (m, i) (v i)
  suffices hx : g (∑ i, x i) = m from ⟨∑ i, x i, hx⟩
  have hg (i : Fin n) : g (x i) = q m (f (Pi.single i (v i))) := DirectSum.toModule_lof _ _ _
  rw [map_sum, Finset.sum_congr rfl fun i _ => hg i, ← map_sum, ← map_sum,
    Finset.univ_sum_single, hv]
  exact one_smul _ m

/-- `ε_M` is an isomorphism for every `M`. -/
theorem eps_iso (h : IsProgenerator R P) (M : RightMod R) : IsIso ((eps R P).app M) := by
  have := h.finite
  have := h.projective
  have := F_cokernels R P
  have := F_sums R P
  exact everywhere (eps R P) (ModuleCat.of Rᵐᵒᵖ P) (covers_P R P h.generator)
    ((ConcreteCategory.isIso_iff_bijective _).2 (eps_P R P)) M

/-! ### Step 4 -/

/-- Every right `S`-module is the image of a free one; here `S` is `Hom_R(P, P)`. -/
lemma covers_S : Covers ((F R P).obj (ModuleCat.of Rᵐᵒᵖ P)) := by
  intro N
  let q (n : N) : RightHom R P P →ₗ[(S R P)ᵐᵒᵖ] N :=
    { toFun := fun s => op (val s : S R P) • n
      map_add' := fun a b => add_smul (op (val a : S R P)) (op (val b : S R P)) n
      map_smul' := fun s a => mul_smul s (op (val a : S R P)) n }
  let g : (⨁ _ : N, RightHom R P P) →ₗ[(S R P)ᵐᵒᵖ] N := DirectSum.toModule _ N N q
  refine ⟨N, ModuleCat.ofHom g, fun n =>
    ⟨DirectSum.lof (S R P)ᵐᵒᵖ N (fun _ => RightHom R P P) n (LinearMap.id : P →ₗ[Rᵐᵒᵖ] P), ?_⟩⟩
  exact (DirectSum.toModule_lof (φ := q) _ n _).trans (one_smul _ n)

/-- For `N = S` the map `η` followed by `Hom(P, S ⊗ P) = Hom(P, P) = S` is the identity. -/
lemma eta_S : Function.Bijective (etaMap R P (RightHom R P P)) := by
  have h1 : Function.Bijective (postcomp (P := P) (epsMap R P P)) := by
    let e := LinearEquiv.ofBijective _ (eps_P R P)
    refine Function.bijective_iff_has_inverse.2 ⟨postcomp (e.symm : P →ₗ[Rᵐᵒᵖ] _),
      fun v => right_ext fun p => e.symm_apply_apply _,
      fun v => right_ext fun p => e.apply_symm_apply _⟩
  have h2 : Function.Bijective (postcomp (epsMap R P P) ∘ etaMap R P (RightHom R P P)) := by
    have : ⇑(postcomp (epsMap R P P)) ∘ ⇑(etaMap R P (RightHom R P P)) = id :=
      funext fun v => LinearMap.congr_fun (right_triangle R P P) v
    rw [this]; exact Function.bijective_id
  exact (Function.Bijective.of_comp_iff' h1 _).1 h2

/-- `η_N` is an isomorphism for every `N`. -/
theorem eta_iso (h : IsProgenerator R P) (N : RightMod (S R P)) : IsIso ((eta R P).app N) := by
  have := h.finite
  have := h.projective
  have := F_cokernels R P
  have := F_sums R P
  exact everywhere (eta R P) _ (covers_S R P)
    ((ConcreteCategory.isIso_iff_bijective _).2 (eta_S R P)) N

/-- `F` and `G` are inverse equivalences. -/
def equivalence (h : IsProgenerator R P) : RightMod R ≌ RightMod (S R P) :=
  have (M : RightMod R) : IsIso ((adj R P).counit.app M) := eps_iso R P h M
  have (N : RightMod (S R P)) : IsIso ((adj R P).unit.app N) := eta_iso R P h N
  (adj R P).toEquivalence.symm

/-- (b) implies (a). -/
theorem of_progenerator {R S' : Type u} [Ring R] [Ring S'] (P : RightMod R)
    (h : IsProgenerator R P) (e : S R P ≃+* S') : Nonempty (RightMod R ≌ RightMod S') :=
  ⟨(equivalence R P h).trans
    (ModuleCat.restrictScalarsEquivalenceOfRingEquiv (RingEquiv.op e.symm))⟩

/-! ### Step 5 -/

section Step5

/-- A module is finitely generated if and only if each family of submodules with the sum `X`
contains a finite subfamily with the sum `X`. -/
lemma finite_iff {A : Type u} [Ring A] (X : ModuleCat.{u} A) : Module.Finite A X ↔
    ∀ (ι : Type u) (U : ι → Submodule A X), ⨆ i, U i = ⊤ → ∃ s : Finset ι, ⨆ i ∈ s, U i = ⊤ := by
  refine ⟨fun h ι U hU => ?_, fun h => ?_⟩
  · have hc := (Submodule.fg_iff_compact _).1 h.fg_top
    obtain ⟨s, hs⟩ := hc.exists_finset_of_le_iSup U hU.ge
    exact ⟨s, top_le_iff.1 hs⟩
  · obtain ⟨s, hs⟩ := h X (fun x => Submodule.span A {x})
      (top_unique fun x _ => Submodule.mem_iSup_of_mem x (Submodule.mem_span_singleton_self x))
    exact ⟨⟨s, by rw [← hs]; exact Submodule.span_eq_iSup_of_singleton_spans _⟩⟩

variable {R S' : Type u} [Ring R] [Ring S'] (T : RightMod S' ≌ RightMod R)

/-- The ring as a right module over itself. -/
abbrev self (A : Type u) [Ring A] : RightMod A := ModuleCat.of Aᵐᵒᵖ A

/-- An equivalence respects the ordered set of submodules. -/
def submodules (X : RightMod S') : Submodule S'ᵐᵒᵖ X ≃o Submodule Rᵐᵒᵖ (T.functor.obj X) :=
  X.subobjectModule.symm.trans
    ((Subobject.lowerEquivalence (MonoOver.congr X T)).toOrderIso.trans
      (T.functor.obj X).subobjectModule)

/-- An equivalence respects finite generation. -/
lemma finite_T (X : RightMod S') (h : Module.Finite S'ᵐᵒᵖ X) :
    Module.Finite Rᵐᵒᵖ (T.functor.obj X) := by
  rw [finite_iff] at h ⊢
  intro ι U hU
  let e := submodules T X
  obtain ⟨s, hs⟩ := h ι (fun i => e.symm (U i)) (by rw [← e.symm.map_iSup, hU, map_top])
  refine ⟨s, e.symm.injective ?_⟩
  rw [map_top, ← hs]
  simp only [e.symm.map_iSup]

/-- An equivalence respects sums of maps. -/
instance : T.functor.Additive := T.functor.additive_of_preserves_binary_products

/-- `End_S(S) ≅ End_R(T(S))` as rings, and `S ≅ End_S(S)` by multiplication from the left. -/
def endIso : S' ≃+* S R (T.functor.obj (self S')) :=
  (RingEquiv.moduleEndSelfOp S').trans
    { toFun := fun f => (T.functor.map (ModuleCat.ofHom f : self S' ⟶ self S')).hom
      invFun := fun g => (T.functor.preimage (ModuleCat.ofHom g)).hom
      left_inv := fun _ => congrArg ModuleCat.Hom.hom (T.functor.preimage_map _)
      right_inv := fun g => congrArg ModuleCat.Hom.hom (T.functor.map_preimage (ModuleCat.ofHom g))
      map_mul' := fun f g => congrArg ModuleCat.Hom.hom
        (T.functor.map_comp (ModuleCat.ofHom g : self S' ⟶ self S') (ModuleCat.ofHom f))
      map_add' := fun f g => congrArg ModuleCat.Hom.hom
        (T.functor.map_add (f := (ModuleCat.ofHom f : self S' ⟶ self S'))
          (g := ModuleCat.ofHom g)) }

/-- For each linear map `f ≠ 0` there is `g : S → M` with `f g ≠ 0`. -/
lemma detects_S {M N : RightMod S'} (f : M ⟶ N) (h : ∀ g : self S' ⟶ M, g ≫ f = 0) :
    f = 0 := by
  refine ModuleCat.hom_ext (LinearMap.ext fun m => ?_)
  let q : S' →ₗ[S'ᵐᵒᵖ] M :=
    { toFun := fun r => op r • m
      map_add' := fun a b => add_smul (op a) (op b) m
      map_smul' := fun r a => mul_smul r (op a) m }
  have h1 : f.hom (op (1 : S') • m) = 0 :=
    congrArg (fun k : self S' ⟶ N => k.hom (1 : S')) (h (ModuleCat.ofHom q))
  rwa [op_one, one_smul] at h1

/-- So `T(S)` has the same property. -/
lemma detects_P {M N : RightMod R} (f : M ⟶ N)
    (h : ∀ g : T.functor.obj (self S') ⟶ M, g ≫ f = 0) : f = 0 := by
  refine T.inverse.map_injective ?_
  rw [T.inverse.map_zero]
  refine detects_S _ fun g => T.functor.map_injective ?_
  have h1 := h (T.functor.map g ≫ T.counit.app M)
  rw [Category.assoc, ← T.counit_naturality f, ← Category.assoc, ← T.functor.map_comp] at h1
  rw [T.functor.map_zero]
  refine ((T.counitIso.app N).cancel_iso_hom_right _ _).1 (h1.trans ?_)
  exact (ModuleCat.hom_ext (LinearMap.ext fun _ => map_zero (T.counit.app N).hom)).symm

/-- `T(S)` is a generator: the sum of the images of all maps `P → R` is `R`. -/
lemma generator_T : IsGenerator R (T.functor.obj (self S')) := by
  let P := T.functor.obj (self S')
  let T₀ : Submodule Rᵐᵒᵖ R := ⨆ g : P →ₗ[Rᵐᵒᵖ] R, LinearMap.range g
  have h0 : (ModuleCat.ofHom T₀.mkQ : self R ⟶ ModuleCat.of Rᵐᵒᵖ (R ⧸ T₀)) = 0 :=
    detects_P T _ fun g => ModuleCat.hom_ext (LinearMap.ext fun p =>
      (Submodule.Quotient.mk_eq_zero T₀).2 (Submodule.mem_iSup_of_mem g.hom ⟨p, rfl⟩))
  have h1 : (1 : R) ∈ T₀ := (Submodule.Quotient.mk_eq_zero T₀).1
    (congrArg (fun k : self R ⟶ ModuleCat.of Rᵐᵒᵖ (R ⧸ T₀) => k.hom (1 : R)) h0)
  obtain ⟨s, hs⟩ := (Submodule.mem_iSup_iff_exists_finset).1 h1
  obtain ⟨y, hy⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ _).1 hs
  choose p hp using fun g => (y g).2
  let e := s.equivFin.symm
  -- `1 = g_1(p_1) + ⋯ + g_n(p_n)`; one more summand is added so that `n ≥ 1`
  let f : (Fin (s.card + 1) → P) →ₗ[Rᵐᵒᵖ] R :=
    ∑ i : Fin s.card, (e i : P →ₗ[Rᵐᵒᵖ] R).comp (LinearMap.proj i.succ)
  refine ⟨s.card + 1, Nat.le_add_left _ _, f, fun r => ?_⟩
  have hf : f (Fin.cons 0 fun i => p (e i)) = 1 := by
    rw [LinearMap.sum_apply, ← hy, ← Finset.sum_coe_sort s, ← e.sum_comp]
    exact Finset.sum_congr rfl fun i _ => hp (e i)
  refine ⟨op r • (Fin.cons 0 fun i => p (e i)), ?_⟩
  rw [map_smul, hf]
  exact one_mul r

/-- `T(S)` is a progenerator. -/
theorem progenerator_T : IsProgenerator R (T.functor.obj (self S')) where
  finite := finite_T T _ (by
    refine ⟨⟨{(1 : S')}, top_unique fun x _ => ?_⟩⟩
    rw [Finset.coe_singleton]
    exact Submodule.mem_span_singleton.2 ⟨op x, one_mul x⟩)
  projective := by
    have hS : Module.Projective S'ᵐᵒᵖ S' := Module.Projective.of_equiv
      ({ (opAddEquiv (α := S')).symm with
          map_smul' := fun _ _ => rfl } : S'ᵐᵒᵖ ≃ₗ[S'ᵐᵒᵖ] S')
    exact (IsProjective.iff_projective _).2
      ((T.map_projective_iff _).2 ((IsProjective.iff_projective _).1 hS))
  generator := generator_T T

end Step5

/-- `ring.morita.theorem.proof`. (a) and (b) are equivalent. For a progenerator `P` with
`S = End_R(P)` the functors `F = Hom_R(P, -)` and `G = - ⊗_S P` are equivalences, inverse to each
other by the natural maps `u ⊗ p ↦ u(p)` and `n ↦ (p ↦ n ⊗ p)`. -/
theorem morita :
    (∀ (R S' : Type u) [Ring R] [Ring S'],
      Nonempty (RightMod R ≌ RightMod S') ↔
        ∃ P : RightMod R, IsProgenerator R P ∧ Nonempty (S R P ≃+* S')) ∧
    ∀ (R P : Type u) [Ring R] [AddCommGroup P] [Module Rᵐᵒᵖ P], IsProgenerator R P →
      (F R P).IsEquivalence ∧ (G R P).IsEquivalence ∧
      (∀ M, IsIso ((eps R P).app M)) ∧ (∀ N, IsIso ((eta R P).app N)) ∧
      (∀ (M : RightMod R) (v : RightHom R P M) (p : P),
        (eps R P).app M (pure (S R P) v p) = val v p) ∧
      ∀ (N : RightMod (S R P)) (n : N) (p : P),
        val (show RightHom R P (Tensor (S R P) N P) from (eta R P).app N n) p =
          pure (S R P) n p := by
  refine ⟨fun R S' _ _ => ⟨fun ⟨T⟩ => ⟨_, progenerator_T T.symm, ⟨(endIso T.symm).symm⟩⟩,
    fun ⟨P, hP, ⟨e⟩⟩ => of_progenerator P hP e⟩, fun R P _ _ _ h => ⟨?_, ?_, eps_iso R P h,
    eta_iso R P h, fun M v p => epsMap_pure R P M v p, fun _ _ _ => rfl⟩⟩
  · exact (equivalence R P h).isEquivalence_functor
  · exact (equivalence R P h).isEquivalence_inverse

end

end Arche.Lessons.Morita.Theorem
