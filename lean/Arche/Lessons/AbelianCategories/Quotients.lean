import Arche.Lessons.AbelianCategories.Elements
import Mathlib.CategoryTheory.ObjectProperty.Opposite

/-!
# Neglecting a Serre subcategory

Certificate for `cat.abelian.quotients.proof`: the exact sequence of six kernels and cokernels, the
rules for `S`-isomorphisms, and exact functors. Mathlib's files on `kernelCokernelComp` and on Serre
classes are not used. The theorem of Gabriel that the atom quotes is not part of the certificate.
-/

open CategoryTheory CategoryTheory.Limits ZeroObject
open Arche.Lessons.AbelianCategories.Exactness Arche.Lessons.AbelianCategories.Elements

universe v u v' u'

namespace Arche.Lessons.AbelianCategories.Quotients

variable {C : Type u} [Category.{v} C] [Abelian C]

/-! ### Step 1 -/

section Six

variable {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z)

/-- The inclusion of `ker f` into `ker gf`. -/
noncomputable def six₁ : kernel f ⟶ kernel (f ≫ g) :=
  kernel.lift _ (kernel.ι f) (by rw [kernel.condition_assoc, zero_comp])

/-- The restriction of `f`. -/
noncomputable def six₂ : kernel (f ≫ g) ⟶ kernel g :=
  kernel.lift _ (kernel.ι (f ≫ g) ≫ f) (by rw [Category.assoc, kernel.condition])

/-- The composition `ker g → Y → coker f`. -/
noncomputable def six₃ : kernel g ⟶ cokernel f := kernel.ι g ≫ cokernel.π f

/-- The morphism induced by `g`. -/
noncomputable def six₄ : cokernel f ⟶ cokernel (f ≫ g) :=
  cokernel.desc _ (g ≫ cokernel.π (f ≫ g)) (by rw [← Category.assoc, cokernel.condition])

/-- The projection. -/
noncomputable def six₅ : cokernel (f ≫ g) ⟶ cokernel g :=
  cokernel.desc _ (cokernel.π g) (by rw [Category.assoc, cokernel.condition, comp_zero])

@[reassoc (attr := simp)] lemma six₁_ι : six₁ f g ≫ kernel.ι _ = kernel.ι f := kernel.lift_ι _ _ _
@[reassoc (attr := simp)] lemma six₂_ι : six₂ f g ≫ kernel.ι _ = kernel.ι _ ≫ f :=
  kernel.lift_ι _ _ _
@[reassoc (attr := simp)] lemma π_six₄ : cokernel.π f ≫ six₄ f g = g ≫ cokernel.π _ :=
  cokernel.π_desc _ _ _
@[reassoc (attr := simp)] lemma π_six₅ : cokernel.π _ ≫ six₅ f g = cokernel.π g :=
  cokernel.π_desc _ _ _

lemma mono_six₁ : Mono (six₁ f g) := by
  have : Mono (six₁ f g ≫ kernel.ι _) := by rw [six₁_ι]; infer_instance
  exact mono_of_mono _ (kernel.ι _)

lemma epi_six₅ : Epi (six₅ f g) := by
  have : Epi (cokernel.π _ ≫ six₅ f g) := by rw [π_six₅]; infer_instance
  exact epi_of_epi (cokernel.π _) _

lemma exact₁₂ : ExactAt (six₁ f g) (six₂ f g) := by
  rw [exactAt_iff_elements]
  refine ⟨by rw [← cancel_mono (kernel.ι g)]; simp, fun T x hx => ?_⟩
  have h : (x ≫ kernel.ι _) ≫ f = 0 := by
    rw [Category.assoc, ← six₂_ι, ← Category.assoc, hx, zero_comp]
  refine ⟨T, 𝟙 T, kernel.lift f _ h, inferInstance, ?_⟩
  rw [← cancel_mono (kernel.ι _)]
  simp

lemma exact₂₃ : ExactAt (six₂ f g) (six₃ f g) := by
  rw [exactAt_iff_elements]
  refine ⟨by simp [six₃], fun T y hy => ?_⟩
  have h : (y ≫ kernel.ι g) ≫ cokernel.π f = 0 := by rw [Category.assoc]; exact hy
  obtain ⟨S, p, x, hp, hx⟩ := exists_lift_of_exactAt (isCoker_exactAt (isCoker_cokernel f)) _ h
  have h' : x ≫ f ≫ g = 0 := by rw [← Category.assoc, hx]; simp
  refine ⟨S, p, kernel.lift _ x h', hp, ?_⟩
  rw [← cancel_mono (kernel.ι g)]
  simp [hx]

lemma exact₃₄ : ExactAt (six₃ f g) (six₄ f g) := by
  rw [exactAt_iff_elements]
  refine ⟨by simp [six₃], fun T z hz => ?_⟩
  obtain ⟨S, p, y, hp, hy⟩ := exists_lift_of_epi (cokernel.π f) z
  have h : (y ≫ g) ≫ cokernel.π (f ≫ g) = 0 := by
    rw [Category.assoc, ← π_six₄, ← Category.assoc, hy, Category.assoc, hz, comp_zero]
  obtain ⟨S', p', x, hp', hx⟩ :=
    exists_lift_of_exactAt (isCoker_exactAt (isCoker_cokernel (f ≫ g))) _ h
  have h' : (p' ≫ y - x ≫ f) ≫ g = 0 := by
    rw [Preadditive.sub_comp, Category.assoc, Category.assoc, hx, sub_self]
  refine ⟨S', p' ≫ p, kernel.lift g _ h', epi_comp _ _, ?_⟩
  simp [six₃, hy]

lemma exact₄₅ : ExactAt (six₄ f g) (six₅ f g) := by
  rw [exactAt_iff_elements]
  refine ⟨by rw [← cancel_epi (cokernel.π f)]; simp, fun T w hw => ?_⟩
  obtain ⟨S, p, z, hp, hz⟩ := exists_lift_of_epi (cokernel.π (f ≫ g)) w
  have h : z ≫ cokernel.π g = 0 := by
    rw [← π_six₅ f g, ← Category.assoc, hz, Category.assoc, hw, comp_zero]
  obtain ⟨S', p', y, hp', hy⟩ := exists_lift_of_exactAt (isCoker_exactAt (isCoker_cokernel g)) _ h
  refine ⟨S', p' ≫ p, y ≫ cokernel.π f, epi_comp _ _, ?_⟩
  rw [Category.assoc, π_six₄, ← Category.assoc, hy, Category.assoc, hz, Category.assoc]

end Six

/-! ### Serre subcategories and Step 2 -/

/-- A Serre subcategory: it contains `0`, and for each exact sequence `0 → X' → X → X'' → 0` it
contains `X` if and only if it contains `X'` and `X''`. -/
structure IsSerre (S : ObjectProperty C) : Prop where
  zero : ∃ Z : C, IsZero Z ∧ S Z
  iff : ∀ {X' X X'' : C} (i : X' ⟶ X) (p : X ⟶ X''), Mono i → Epi p → ExactAt i p →
    (S X ↔ S X' ∧ S X'')

/-- An `S`-isomorphism. -/
def IsSIso (S : ObjectProperty C) {X Y : C} (f : X ⟶ Y) : Prop := S (kernel f) ∧ S (cokernel f)

section Serre

variable {S : ObjectProperty C} (hS : IsSerre S)
include hS

lemma IsSerre.of_mono {X Y : C} (i : X ⟶ Y) [Mono i] (h : S Y) : S X :=
  ((hS.iff i (cokernel.π i) inferInstance inferInstance (isCoker_exactAt (isCoker_cokernel i))).1
    h).1

lemma IsSerre.of_epi {X Y : C} (p : X ⟶ Y) [Epi p] (h : S X) : S Y :=
  ((hS.iff (kernel.ι p) p inferInstance inferInstance (isKer_exactAt (isKer_kernel p))).1 h).2

/-- The middle term of an exact sequence `X' → X → X''`. -/
lemma IsSerre.middle {X' X X'' : C} {a : X' ⟶ X} {b : X ⟶ X''} (h : ExactAt a b) (h' : S X')
    (h'' : S X'') : S X := by
  -- the kernel of `b` is a quotient of `X'`
  have hk : S (kernel b) := by
    have hq : Epi (kernel.lift b a h.1) := by
      rw [epi_iff_elements]
      intro T y
      obtain ⟨T', p, x, hp, hx⟩ := exists_lift_of_exactAt h (y ≫ kernel.ι b) (by simp)
      exact ⟨T', p, x, hp, by rw [← cancel_mono (kernel.ι b)]; simpa using hx⟩
    exact hS.of_epi (kernel.lift b a h.1) h'
  -- the image of `b` is a subobject of `X''`
  obtain ⟨I, e, m, he, hm, hb, -⟩ := exists_factorisation b _ (isCoker_cokernel b)
  exact (hS.iff (kernel.ι b) e inferInstance he
    (isKer_exactAt (isKer_factor (isKer_kernel b) e m hb))).2 ⟨hk, hS.of_mono m h''⟩

/-- Any kernel and any cokernel may be used. -/
lemma isSIso_iff {K X Y Q : C} {f : X ⟶ Y} {k : K ⟶ X} {c : Y ⟶ Q} (hk : IsKer k f)
    (hc : IsCoker c f) : IsSIso S f ↔ S K ∧ S Q := by
  obtain ⟨u, -, -⟩ := hk.uniqueIso (isKer_kernel f)
  obtain ⟨w, -, -⟩ := hc.uniqueIso (isCoker_cokernel f)
  exact ⟨fun h => ⟨hS.of_mono u.hom h.1, hS.of_mono w.hom h.2⟩,
    fun h => ⟨hS.of_mono u.inv h.1, hS.of_mono w.inv h.2⟩⟩

lemma two_of_three {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (IsSIso S f → IsSIso S g → IsSIso S (f ≫ g)) ∧
    (IsSIso S f → IsSIso S (f ≫ g) → IsSIso S g) ∧
    (IsSIso S g → IsSIso S (f ≫ g) → IsSIso S f) := by
  have := mono_six₁ f g
  have := epi_six₅ f g
  exact ⟨fun h h' => ⟨hS.middle (exact₁₂ f g) h.1 h'.1, hS.middle (exact₄₅ f g) h.2 h'.2⟩,
    fun h h' => ⟨hS.middle (exact₂₃ f g) h'.1 h.2, hS.of_epi (six₅ f g) h'.2⟩,
    fun h h' => ⟨hS.of_mono (six₁ f g) h'.1, hS.middle (exact₃₄ f g) h.1 h'.2⟩⟩

/-! ### Step 3 -/

lemma isSIso_pullback {P X Y Y' : C} {x : P ⟶ X} {f' : P ⟶ Y'} {f : X ⟶ Y} {w : Y' ⟶ Y}
    (hP : IsPullback x f' f w) (hf : IsSIso S f) : IsSIso S f' := by
  constructor
  · -- the kernels are isomorphic
    have u : kernel f' ≅ kernel f :=
      { hom := kernel.lift f (kernel.ι f' ≫ x) (by
          rw [Category.assoc, hP.w, ← Category.assoc, kernel.condition, zero_comp])
        inv := kernel.lift f' (hP.lift (kernel.ι f) 0 (by simp)) (hP.lift_snd _ _ _)
        hom_inv_id := by
          rw [← cancel_mono (kernel.ι f')]
          apply hP.hom_ext <;> simp
        inv_hom_id := by
          rw [← cancel_mono (kernel.ι f)]
          simp }
    exact hS.of_mono u.hom hf.1
  · -- the morphism between the cokernels is a monomorphism
    have hm : Mono (cokernel.map f' f x w hP.w) := by
      rw [mono_iff_zero]
      intro T z hz
      obtain ⟨T₁, p₁, y, hp₁, hy⟩ := exists_lift_of_epi (cokernel.π f') z
      have h0 : (y ≫ w) ≫ cokernel.π f = 0 := by
        have h1 : cokernel.π f' ≫ cokernel.map f' f x w hP.w = w ≫ cokernel.π f := by simp
        rw [Category.assoc, ← h1, ← Category.assoc, hy, Category.assoc, hz, comp_zero]
      obtain ⟨T₂, p₂, t, hp₂, ht⟩ :=
        exists_lift_of_exactAt (isCoker_exactAt (isCoker_cokernel f)) _ h0
      have h2 : hP.lift t (p₂ ≫ y) (by rw [ht, Category.assoc]) ≫ f' = p₂ ≫ y :=
        hP.lift_snd _ _ _
      have h3 : (p₂ ≫ p₁) ≫ z = 0 := by
        rw [Category.assoc, ← hy, ← Category.assoc, ← h2, Category.assoc, cokernel.condition,
          comp_zero]
      exact zero_of_epi_comp _ h3
    exact hS.of_mono (cokernel.map f' f x w hP.w) hf.2

/-- The conditions on `S` are the same in the opposite category. -/
lemma IsSerre.op : IsSerre S.op where
  zero := by
    obtain ⟨Z, hZ, h⟩ := hS.zero
    exact ⟨Opposite.op Z, hZ.op, h⟩
  iff i p _ _ h := by
    have := hS.iff p.unop i.unop inferInstance inferInstance ((exactAt_op _ _).2 h)
    exact this.trans and_comm

lemma isSIso_op {X Y : C} (f : X ⟶ Y) : IsSIso S.op f.op ↔ IsSIso S f := by
  rw [isSIso_iff hS.op (isCoker_cokernel f).op (isKer_kernel f).op]
  exact and_comm

lemma isSIso_pushout {P X Y X' : C} {f : X ⟶ Y} {w : X ⟶ X'} {i : Y ⟶ P} {f' : X' ⟶ P}
    (hP : IsPushout f w i f') (hf : IsSIso S f) : IsSIso S f' :=
  (isSIso_op hS f').1 (isSIso_pullback hS.op hP.op.flip ((isSIso_op hS f).2 hf))

end Serre

/-! ### Step 4 -/

section Functor

variable {D : Type u'} [Category.{v'} D] [Abelian D]

/-- An exact functor: it is additive and takes short exact sequences to short exact sequences. -/
structure IsExactFunctor (F : C ⥤ D) : Prop where
  additive : F.Additive
  exact : ∀ {X' X X'' : C} (i : X' ⟶ X) (p : X ⟶ X''), Mono i → Epi p → ExactAt i p →
    Mono (F.map i) ∧ Epi (F.map p) ∧ ExactAt (F.map i) (F.map p)

/-- The objects that `F` takes to `0`. -/
def killed (F : C ⥤ D) : ObjectProperty C := fun X => IsZero (F.obj X)

variable {F : C ⥤ D} (hF : IsExactFunctor F)
include hF

lemma isSerre_killed : IsSerre (killed F) where
  zero := by
    have := hF.additive
    exact ⟨0, isZero_zero C, F.map_isZero (isZero_zero C)⟩
  iff {X' X X''} i p hi hp h := by
    obtain ⟨h1, h2, h3⟩ := hF.exact i p hi hp h
    constructor
    · intro h0
      constructor
      · change IsZero (F.obj X')
        rw [IsZero.iff_id_eq_zero, ← cancel_mono (F.map i)]
        exact IsZero.eq_of_tgt h0 _ _
      · change IsZero (F.obj X'')
        rw [IsZero.iff_id_eq_zero, ← cancel_epi (F.map p)]
        exact IsZero.eq_of_src h0 _ _
    · rintro ⟨h', h''⟩
      change IsZero (F.obj X)
      rw [IsZero.iff_id_eq_zero]
      obtain ⟨T, q, a, hq, ha⟩ :=
        exists_lift_of_exactAt h3 (𝟙 (F.obj X)) (IsZero.eq_of_tgt h'' _ _)
      rw [← cancel_epi q, ← ha, IsZero.eq_of_tgt h' a 0, zero_comp, comp_zero]

/-- `F` takes the kernel and the cokernel of `f` to a kernel and a cokernel of `F(f)`. -/
lemma map_ker_coker {X Y : C} (f : X ⟶ Y) :
    IsKer (F.map (kernel.ι f)) (F.map f) ∧ IsCoker (F.map (cokernel.π f)) (F.map f) := by
  obtain ⟨J, e, m, he, hm, h, hmc⟩ := exists_factorisation f _ (isCoker_cokernel f)
  obtain ⟨h1, h2, h3⟩ := hF.exact (kernel.ι f) e inferInstance he
    (isKer_exactAt (isKer_factor (isKer_kernel f) e m h))
  obtain ⟨h4, h5, h6⟩ := hF.exact m (cokernel.π f) hm inferInstance (isKer_exactAt hmc)
  have hk := isKer_of_exactAt h3
  have hc := isCoker_of_exactAt h6
  have hf : F.map f = F.map e ≫ F.map m := by rw [← h, F.map_comp]
  constructor
  · refine ⟨by rw [hf, ← Category.assoc, hk.1, zero_comp], fun T t ht => hk.2 T t ?_⟩
    exact zero_of_comp_mono (F.map m) (by rw [Category.assoc, ← hf, ht])
  · refine ⟨by rw [hf, Category.assoc, hc.1, comp_zero], fun T t ht => hc.2 T t ?_⟩
    exact zero_of_epi_comp (F.map e) (by rw [← Category.assoc, ← hf, ht])

lemma isIso_map_iff {X Y : C} (f : X ⟶ Y) : IsIso (F.map f) ↔ IsSIso (killed F) f := by
  obtain ⟨hk, hc⟩ := map_ker_coker hF f
  constructor
  · intro _
    exact ⟨(mono_iff_isZero _ _ hk).1 inferInstance, (epi_iff_isZero _ _ hc).1 inferInstance⟩
  · rintro ⟨h1, h2⟩
    have := (mono_iff_isZero _ _ hk).2 h1
    have := (epi_iff_isZero _ _ hc).2 h2
    exact isIso_of_both _

end Functor

/-- `cat.abelian.quotients.proof`: parts (a), (b) and (c). -/
theorem quotients :
    -- (a)
    (∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z),
      Mono (six₁ f g) ∧ ExactAt (six₁ f g) (six₂ f g) ∧ ExactAt (six₂ f g) (six₃ f g) ∧
      ExactAt (six₃ f g) (six₄ f g) ∧ ExactAt (six₄ f g) (six₅ f g) ∧ Epi (six₅ f g)) ∧
    -- (b)
    (∀ S : ObjectProperty C, IsSerre S →
      (∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z),
        (IsSIso S f → IsSIso S g → IsSIso S (f ≫ g)) ∧
        (IsSIso S f → IsSIso S (f ≫ g) → IsSIso S g) ∧
        (IsSIso S g → IsSIso S (f ≫ g) → IsSIso S f)) ∧
      (∀ {P X Y Y' : C} (x : P ⟶ X) (f' : P ⟶ Y') (f : X ⟶ Y) (w : Y' ⟶ Y),
        IsPullback x f' f w → IsSIso S f → IsSIso S f') ∧
      (∀ {P X Y X' : C} (f : X ⟶ Y) (w : X ⟶ X') (i : Y ⟶ P) (f' : X' ⟶ P),
        IsPushout f w i f' → IsSIso S f → IsSIso S f')) ∧
    -- (c)
    (∀ (D : Type u') [Category.{v'} D] [Abelian D] (F : C ⥤ D), IsExactFunctor F →
      IsSerre (killed F) ∧
      (∀ {X Y : C} (f : X ⟶ Y), IsIso (F.map f) ↔ IsSIso (killed F) f) ∧
      ∀ S : ObjectProperty C, IsSerre S → (∀ X, S X → IsZero (F.obj X)) →
        ∀ {X Y : C} (f : X ⟶ Y), IsSIso S f → IsIso (F.map f)) :=
  ⟨fun f g => ⟨mono_six₁ f g, exact₁₂ f g, exact₂₃ f g, exact₃₄ f g, exact₄₅ f g, epi_six₅ f g⟩,
    fun _ hS => ⟨two_of_three hS, fun _ _ _ _ h => isSIso_pullback hS h,
      fun _ _ _ _ h => isSIso_pushout hS h⟩,
    fun _ _ _ _ hF => ⟨isSerre_killed hF, isIso_map_iff hF,
      fun _ _ h _ _ f hf => (isIso_map_iff hF f).2 ⟨h _ hf.1, h _ hf.2⟩⟩⟩

end Arche.Lessons.AbelianCategories.Quotients
