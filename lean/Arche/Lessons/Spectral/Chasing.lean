import Mathlib.CategoryTheory.Abelian.FreydMitchell
import Mathlib.CategoryTheory.Abelian.Transfer
import Mathlib.CategoryTheory.ObjectProperty.Small
import Mathlib.CategoryTheory.Preadditive.LeftExact
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

/-!
# Diagram lemmas pass from modules to abelian categories

Part (a) builds a small abelian full subcategory by countably many rounds, as in the prose.
Part (b) needs a language for the statements about a finite diagram. A diagram is a prefunctor from
a quiver. A condition asks that pairs of parallel paths have equal compositions and that pairs of
composable paths give exact sequences. That an object is zero is the exactness of its two
identities, so monomorphisms and epimorphisms are covered as well.
-/

namespace Arche.Lessons.Spectral.Chasing
open CategoryTheory CategoryTheory.Limits

universe w v u
variable {C : Type u} [Category.{v} C] [Abelian C]

/-! ### Step 1 -/

/-- `S_{k+1}`: add one kernel and one cokernel for each morphism and one sum for each pair. -/
def round (P : ObjectProperty C) : ObjectProperty C :=
  P ⊔ .ofObj (fun f : Σ X Y : Subtype P, (X.1 ⟶ Y.1) => kernel f.2.2) ⊔
    .ofObj (fun f : Σ X Y : Subtype P, (X.1 ⟶ Y.1) => cokernel f.2.2) ⊔
    .ofObj (fun p : Subtype P × Subtype P => p.1.1 ⊞ p.2.1)

open ZeroObject in
/-- `S_k`, with `S_0 = S ∪ {0}`. -/
def stage (S : ObjectProperty C) : ℕ → ObjectProperty C
  | 0 => S ⊔ .ofObj (fun _ : PUnit.{v + 1} => (0 : C))
  | k + 1 => round (stage S k)

/-- The union of all `S_k`: the objects of `𝒜₀`. -/
def hull (S : ObjectProperty C) : ObjectProperty C := ⨆ k, stage S k

variable (S : ObjectProperty C)

instance small_stage [ObjectProperty.Small.{v} S] (k : ℕ) :
    ObjectProperty.Small.{v} (stage S k) := by
  induction k with
  | zero => rw [stage]; infer_instance
  | succ k ih => rw [stage, round]; infer_instance

instance small_hull [ObjectProperty.Small.{v} S] : ObjectProperty.Small.{v} (hull S) := by
  rw [hull]; infer_instance

lemma mem_hull {X : C} : hull S X ↔ ∃ k, stage S k X := by simp [hull]

lemma stage_mono : Monotone (stage S) :=
  monotone_nat_of_le_succ fun _ _ h => Or.inl (Or.inl (Or.inl h))

lemma le_hull : S ≤ hull S := fun _ h => (mem_hull S).2 ⟨0, Or.inl h⟩

/-- Two objects of the union lie in one stage. -/
lemma both {X Y : C} (hX : hull S X) (hY : hull S Y) : ∃ k, stage S k X ∧ stage S k Y := by
  obtain ⟨k, hk⟩ := (mem_hull S).1 hX
  obtain ⟨l, hl⟩ := (mem_hull S).1 hY
  exact ⟨max k l, stage_mono S (le_max_left _ _) _ hk, stage_mono S (le_max_right _ _) _ hl⟩

lemma hull_kernel {X Y : C} (hX : hull S X) (hY : hull S Y) (f : X ⟶ Y) : hull S (kernel f) := by
  obtain ⟨k, hx, hy⟩ := both S hX hY
  exact (mem_hull S).2 ⟨k + 1, Or.inl (Or.inl (Or.inr
    (ObjectProperty.ofObj_apply (fun f : Σ X Y : Subtype (stage S k), (X.1 ⟶ Y.1) => kernel f.2.2)
      ⟨⟨X, hx⟩, ⟨Y, hy⟩, f⟩)))⟩

lemma hull_cokernel {X Y : C} (hX : hull S X) (hY : hull S Y) (f : X ⟶ Y) :
    hull S (cokernel f) := by
  obtain ⟨k, hx, hy⟩ := both S hX hY
  exact (mem_hull S).2 ⟨k + 1, Or.inl (Or.inr
    (ObjectProperty.ofObj_apply (fun f : Σ X Y : Subtype (stage S k), (X.1 ⟶ Y.1) => cokernel f.2.2)
      ⟨⟨X, hx⟩, ⟨Y, hy⟩, f⟩))⟩

lemma hull_sum {X Y : C} (hX : hull S X) (hY : hull S Y) : hull S (X ⊞ Y) := by
  obtain ⟨k, hx, hy⟩ := both S hX hY
  exact (mem_hull S).2 ⟨k + 1, Or.inr
    (ObjectProperty.ofObj_apply (fun p : Subtype (stage S k) × Subtype (stage S k) => p.1.1 ⊞ p.2.1)
      ⟨⟨X, hx⟩, ⟨Y, hy⟩⟩)⟩

open ZeroObject in
lemma hull_zero : hull S (0 : C) :=
  (mem_hull S).2 ⟨0, Or.inr (ObjectProperty.ofObj_apply (fun _ : PUnit.{v + 1} => (0 : C)) ⟨⟩)⟩

/-- The full subcategory `𝒜₀`. -/
abbrev Hull := (hull S).FullSubcategory

variable {S}

/-- The kernel in `𝒞` of a morphism of `𝒜₀`, as a fork in `𝒜₀`. -/
noncomputable def ker {X Y : Hull S} (f : X ⟶ Y) : KernelFork f :=
  KernelFork.ofι (Z := ⟨kernel f.hom, hull_kernel S X.2 Y.2 _⟩)
    (ObjectProperty.homMk (kernel.ι f.hom)) (by ext; exact kernel.condition _)

noncomputable def kerMap {X Y : Hull S} (f : X ⟶ Y) : IsLimit ((hull S).ι.mapCone (ker f)) :=
  (KernelFork.isLimitMapConeEquiv _ _).symm (kernelIsKernel f.hom)

noncomputable def kerLim {X Y : Hull S} (f : X ⟶ Y) : IsLimit (ker f) :=
  isLimitOfReflects (hull S).ι (kerMap f)

/-- The cokernel in `𝒞` of a morphism of `𝒜₀`, as a cofork in `𝒜₀`. -/
noncomputable def cok {X Y : Hull S} (f : X ⟶ Y) : CokernelCofork f :=
  CokernelCofork.ofπ (Z := ⟨cokernel f.hom, hull_cokernel S X.2 Y.2 _⟩)
    (ObjectProperty.homMk (cokernel.π f.hom)) (by ext; exact cokernel.condition _)

noncomputable def cokMap {X Y : Hull S} (f : X ⟶ Y) : IsColimit ((hull S).ι.mapCocone (cok f)) :=
  (CokernelCofork.isColimitMapCoconeEquiv _ _).symm (cokernelIsCokernel f.hom)

noncomputable def cokLim {X Y : Hull S} (f : X ⟶ Y) : IsColimit (cok f) :=
  isColimitOfReflects (hull S).ι (cokMap f)

instance : HasKernels (Hull S) := ⟨fun f => ⟨⟨⟨ker f, kerLim f⟩⟩⟩⟩
instance : HasCokernels (Hull S) := ⟨fun f => ⟨⟨⟨cok f, cokLim f⟩⟩⟩⟩

open ZeroObject in
instance : HasZeroObject (Hull S) :=
  ⟨⟨⟨0, hull_zero S⟩, (IsZero.iff_id_eq_zero _).2 (ObjectProperty.hom_ext _ ((isZero_zero C).eq_of_src _ _))⟩⟩

/-- The sum in `𝒞` of two objects of `𝒜₀`. -/
instance : HasBinaryBiproducts (Hull S) := ⟨fun X Y => hasBinaryBiproduct_of_total
  { pt := ⟨X.1 ⊞ Y.1, hull_sum S X.2 Y.2⟩
    fst := ObjectProperty.homMk biprod.fst
    snd := ObjectProperty.homMk biprod.snd
    inl := ObjectProperty.homMk biprod.inl
    inr := ObjectProperty.homMk biprod.inr
    inl_fst := ObjectProperty.hom_ext _ biprod.inl_fst
    inl_snd := ObjectProperty.hom_ext _ biprod.inl_snd
    inr_fst := ObjectProperty.hom_ext _ biprod.inr_fst
    inr_snd := ObjectProperty.hom_ext _ biprod.inr_snd }
  (ObjectProperty.hom_ext _ biprod.total)⟩

instance : HasFiniteProducts (Hull S) :=
  have : HasTerminal (Hull S) := HasZeroObject.hasTerminal
  hasFiniteProducts_of_has_binary_and_terminal

/-- A monomorphism of `𝒜₀` has the kernel zero, so it is one in `𝒞`. -/
lemma mono_hom {X Y : Hull S} (f : X ⟶ Y) [Mono f] : Mono f.hom := by
  have h : (ker f).ι = 0 := by rw [← cancel_mono f, (ker f).condition, zero_comp]
  exact Preadditive.mono_of_kernel_zero (congrArg (·.hom) h)

lemma epi_hom {X Y : Hull S} (f : X ⟶ Y) [Epi f] : Epi f.hom := by
  have h : (cok f).π = 0 := by rw [← cancel_epi f, (cok f).condition, comp_zero]
  exact Preadditive.epi_of_cokernel_zero (congrArg (·.hom) h)

/-- It is the kernel of its cokernel. -/
instance : IsNormalMonoCategory (Hull S) where
  normalMonoOfMono f _ := by
    have : Mono f.hom := mono_hom f
    exact ⟨{ Z := _, g := (cok f).π, w := (cok f).condition
             isLimit := isLimitOfReflects (hull S).ι ((KernelFork.isLimitMapConeEquiv _ _).symm
              (Abelian.monoIsKernelOfCokernel
                (CokernelCofork.ofπ (cokernel.π f.hom) (cokernel.condition _))
                (cokernelIsCokernel f.hom) :)) }⟩

instance : IsNormalEpiCategory (Hull S) where
  normalEpiOfEpi f _ := by
    have : Epi f.hom := epi_hom f
    exact ⟨{ W := _, g := (ker f).ι, w := (ker f).condition
             isColimit := isColimitOfReflects (hull S).ι
              ((CokernelCofork.isColimitMapCoconeEquiv _ _).symm
                (Abelian.epiIsCokernelOfKernel
                  (KernelFork.ofι (kernel.ι f.hom) (kernel.condition _)) (kernelIsKernel f.hom) :)) }⟩

noncomputable instance : Abelian (Hull S) where

instance {X Y : Hull S} (f : X ⟶ Y) : PreservesLimit (parallelPair f 0) (hull S).ι :=
  preservesLimit_of_preserves_limit_cone (kerLim f) (kerMap f)

instance {X Y : Hull S} (f : X ⟶ Y) : PreservesColimit (parallelPair f 0) (hull S).ι :=
  preservesColimit_of_preserves_colimit_cocone (cokLim f) (cokMap f)

instance : PreservesFiniteLimits (hull S).ι := (hull S).ι.preservesFiniteLimits_of_preservesKernels

instance : PreservesFiniteColimits (hull S).ι :=
  (hull S).ι.preservesFiniteColimits_of_preservesCokernels

/-! ### Diagrams and statements about them -/

section Language
variable {V : Type w} [Quiver.{w} V] {A : Type*} [Category* A] {A' : Type*} [Category* A']

/-- The composition along a path of the diagram. -/
def ev (D : V ⥤q A) {a : V} : ∀ {b : V}, Quiver.Path a b → (D.obj a ⟶ D.obj b)
  | _, .nil => 𝟙 _
  | _, .cons p e => ev D p ≫ D.map e

/-- The sequence `X → Y → Z` is exact. -/
def IsExact [HasZeroMorphisms A] {X Y Z : A} (f : X ⟶ Y) (g : Y ⟶ Z) : Prop :=
  ∃ w : f ≫ g = 0, (ShortComplex.mk f g w).Exact

variable (V) in
/-- Parallel paths that shall commute and composable paths that shall be exact. -/
structure Conds where
  comm : ∀ a b : V, Set (Quiver.Path a b × Quiver.Path a b)
  exact : ∀ a b c : V, Set (Quiver.Path a b × Quiver.Path b c)

/-- The diagram satisfies the conditions. -/
def Conds.Holds [HasZeroMorphisms A] (K : Conds V) (D : V ⥤q A) : Prop :=
  (∀ a b, ∀ p ∈ K.comm a b, ev D p.1 = ev D p.2) ∧
    ∀ a b c, ∀ p ∈ K.exact a b c, IsExact (ev D p.1) (ev D p.2)

variable (V) in
/-- The quiver `V` with one more arrow from `x` to `y`. -/
def Ext (_ _ : V) := V

/-- The arrows of the larger quiver. -/
inductive ExtHom (x y : V) : V → V → Type w
  | old {a b : V} (e : a ⟶ b) : ExtHom x y a b
  | new : ExtHom x y x y

instance (x y : V) : Quiver.{w} (Ext V x y) := ⟨fun a b => ExtHom x y a b⟩

/-- The value of an arrow of the larger quiver. -/
def extMap (D : V ⥤q A) {x y : V} (u : D.obj x ⟶ D.obj y) :
    ∀ {a b : V}, ExtHom x y a b → (D.obj a ⟶ D.obj b)
  | _, _, .old e => D.map e
  | _, _, .new => u

/-- The diagram `D` with a morphism `u` on the new arrow. -/
def ext (D : V ⥤q A) {x y : V} (u : D.obj x ⟶ D.obj y) : Ext V x y ⥤q A where
  obj a := D.obj a
  map e := extMap D u e

variable (V) in
/-- The statements of part (b): the hypotheses imply further conditions, or they imply that a
morphism between two given objects exists with which some conditions hold. -/
inductive Stmt
  | further (H K : Conds V)
  | exists (H : Conds V) (x y : V) (K : Conds (Ext V x y))

/-- The statement holds in the category `A`. -/
def Stmt.HoldsIn (A : Type*) [Category* A] [HasZeroMorphisms A] : Stmt V → Prop
  | .further H K => ∀ D : V ⥤q A, H.Holds D → K.Holds D
  | .exists H x y K => ∀ D : V ⥤q A, H.Holds D → ∃ u : D.obj x ⟶ D.obj y, K.Holds (ext D u)

/-! ### Step 2 -/

lemma ev_comp (D : V ⥤q A) (F : A ⥤ A') {a b : V} (p : Quiver.Path a b) :
    ev (D ⋙q F.toPrefunctor) p = F.map (ev D p) := by
  induction p with
  | nil => exact (F.map_id _).symm
  | cons p e ih => rw [ev, ev, F.map_comp, ih]; rfl

lemma ext_comp (D : V ⥤q A) (F : A ⥤ A') {x y : V} (u : D.obj x ⟶ D.obj y) :
    ext D u ⋙q F.toPrefunctor = ext (D ⋙q F.toPrefunctor) (F.map u) :=
  congrArg (Prefunctor.mk _) (by funext a b e; cases e <;> rfl)

end Language

section Exact
variable {A : Type*} [Category* A] [Abelian A] {A' : Type*} [Category* A'] [Abelian A']
  (F : A ⥤ A') [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- An exact functor keeps exact sequences. -/
lemma isExact_map {X Y Z : A} {f : X ⟶ Y} {g : Y ⟶ Z} (h : IsExact f g) :
    IsExact (F.map f) (F.map g) := by
  have : F.Additive := F.additive_of_preserves_binary_products
  obtain ⟨w, h⟩ := h
  exact ⟨by rw [← F.map_comp, w, F.map_zero], h.map F⟩

/-- A faithful exact functor reflects them: `F(K/I) = 0` gives `K/I = 0`. -/
lemma isExact_of_map [F.Faithful] {X Y Z : A} {f : X ⟶ Y} {g : Y ⟶ Z}
    (h : IsExact (F.map f) (F.map g)) : IsExact f g := by
  have : F.Additive := F.additive_of_preserves_binary_products
  obtain ⟨w, h⟩ := h
  have w' : f ≫ g = 0 := F.map_injective (by rw [F.map_comp, w, F.map_zero])
  let T := ShortComplex.mk f g w'
  have z : IsZero (F.obj T.homology) :=
    ((T.map F).exact_iff_isZero_homology.1 h).of_iso (T.mapHomologyIso F).symm
  refine ⟨w', T.exact_iff_isZero_homology.2 ((IsZero.iff_id_eq_zero _).2 (F.map_injective ?_))⟩
  exact z.eq_of_src _ _

variable {V : Type w} [Quiver.{w} V]

lemma holds_map {K : Conds V} {D : V ⥤q A} (h : K.Holds D) : K.Holds (D ⋙q F.toPrefunctor) :=
  ⟨fun a b p hp => by rw [ev_comp, ev_comp, h.1 a b p hp],
    fun a b c p hp => by rw [ev_comp, ev_comp]; exact isExact_map F (h.2 a b c p hp)⟩

lemma holds_of_map [F.Faithful] {K : Conds V} {D : V ⥤q A} (h : K.Holds (D ⋙q F.toPrefunctor)) :
    K.Holds D :=
  ⟨fun a b p hp => F.map_injective (by rw [← ev_comp, ← ev_comp, h.1 a b p hp]),
    fun a b c p hp => isExact_of_map F (by rw [← ev_comp, ← ev_comp]; exact h.2 a b c p hp)⟩

/-- A statement for the image of the diagram gives the statement for the diagram. -/
lemma pull [F.Faithful] [F.Full] (T : Stmt V) (h : T.HoldsIn A') : T.HoldsIn A := by
  cases T with
  | further H K => exact fun D hD => holds_of_map F (h _ (holds_map F hD))
  | «exists» H x y K =>
    intro D hD
    obtain ⟨u', hu⟩ := h _ (holds_map F hD)
    obtain ⟨u, rfl⟩ := F.map_surjective u'
    exact ⟨u, holds_of_map F (by rw [ext_comp]; exact hu)⟩

end Exact

/-- `cat.abelian.chasing.proof`. (a) A small family of objects lies in a full subcategory with a
small family of objects that is abelian and has an exact inclusion. (b) A statement about a finite
diagram that holds for modules over all rings holds in every abelian category. -/
theorem chasing (C : Type u) [Category.{v} C] [Abelian C] :
    (∀ S : ObjectProperty C, ObjectProperty.Small.{v} S →
      ∃ T : ObjectProperty C, ObjectProperty.Small.{v} T ∧ S ≤ T ∧
        ∃ _ : Abelian T.FullSubcategory, PreservesFiniteLimits T.ι ∧ PreservesFiniteColimits T.ι) ∧
    ∀ {V : Type w} [Quiver.{w} V] [Finite V] (T : Stmt V),
      (∀ (R : Type v) [Ring R], T.HoldsIn (ModuleCat.{v} R)) → T.HoldsIn C := by
  refine ⟨fun S _ => ⟨hull S, inferInstance, le_hull S, inferInstance, inferInstance,
    inferInstance⟩, fun {V} _ _ T hT => ?_⟩
  -- every diagram in `C` lies in a small `𝒜₀`, which embeds into modules
  have key (D : V ⥤q C) : ∃ (S : ObjectProperty C) (D' : V ⥤q Hull S),
      D' ⋙q (hull S).ι.toPrefunctor = D ∧ T.HoldsIn (Hull S) := by
    have : Small.{v} V := inferInstance
    let S : ObjectProperty C := .ofObj D.obj
    refine ⟨S, { obj := fun a => ⟨D.obj a, le_hull S _ (ObjectProperty.ofObj_apply D.obj a)⟩
                 map := fun e => ObjectProperty.homMk (D.map e) }, rfl, ?_⟩
    let e := equivSmallModel.{v} (Hull S)
    let _ : Preadditive (SmallModel.{v} (Hull S)) := .ofFullyFaithful e.fullyFaithfulInverse
    have : HasFiniteProducts (SmallModel.{v} (Hull S)) :=
      ⟨fun n => Adjunction.hasLimitsOfShape_of_equivalence e.inverse⟩
    let _ : Abelian (SmallModel.{v} (Hull S)) := abelianOfEquivalence e.inverse
    obtain ⟨R, _, F, _, _, _, _⟩ := Abelian.freyd_mitchell (SmallModel.{v} (Hull S))
    have : PreservesFiniteLimits (e.functor ⋙ F) := comp_preservesFiniteLimits _ _
    have : PreservesFiniteColimits (e.functor ⋙ F) := comp_preservesFiniteColimits _ _
    exact pull (e.functor ⋙ F) T (hT R)
  cases T with
  | further H K =>
    intro D hD
    obtain ⟨S, D', rfl, h⟩ := key D
    exact holds_map _ (h D' (holds_of_map _ hD))
  | «exists» H x y K =>
    intro D hD
    obtain ⟨S, D', rfl, h⟩ := key D
    obtain ⟨u, hu⟩ := h D' (holds_of_map _ hD)
    exact ⟨(hull S).ι.map u, by rw [← ext_comp]; exact holds_map _ hu⟩

end Arche.Lessons.Spectral.Chasing
