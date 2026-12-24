import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.Tactic

/-!
# Abelian categories and image factorisations

Certificate for `cat.abelian.exactness.proof`. Kernels and cokernels are written as in the atom, by
the property with "exactly one", and are related to Mathlib's limits. Composition is written in the
order of the diagram: `f ≫ g` is the `gf` of the text.
-/

open CategoryTheory CategoryTheory.Limits

universe v u

namespace Arche.Lessons.AbelianCategories.Exactness

section Definitions

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- `k` is a kernel of `f`. -/
def IsKer {K X Y : C} (k : K ⟶ X) (f : X ⟶ Y) : Prop :=
  k ≫ f = 0 ∧ ∀ (T : C) (t : T ⟶ X), t ≫ f = 0 → ∃! t' : T ⟶ K, t' ≫ k = t

/-- `c` is a cokernel of `f`. -/
def IsCoker {X Y Q : C} (c : Y ⟶ Q) (f : X ⟶ Y) : Prop :=
  f ≫ c = 0 ∧ ∀ (T : C) (t : Y ⟶ T), f ≫ t = 0 → ∃! t' : Q ⟶ T, c ≫ t' = t

lemma IsKer.mono {K X Y : C} {k : K ⟶ X} {f : X ⟶ Y} (h : IsKer k f) : Mono k :=
  ⟨fun a b hab => (h.2 _ (a ≫ k) (by rw [Category.assoc, h.1, comp_zero])).unique rfl hab.symm⟩

lemma IsCoker.epi {X Y Q : C} {c : Y ⟶ Q} {f : X ⟶ Y} (h : IsCoker c f) : Epi c :=
  ⟨fun a b hab => (h.2 _ (c ≫ a) (by rw [← Category.assoc, h.1, zero_comp])).unique rfl hab.symm⟩

lemma IsKer.uniqueIso {K K' X Y : C} {k : K ⟶ X} {k' : K' ⟶ X} {f : X ⟶ Y} (h : IsKer k f)
    (h' : IsKer k' f) : ∃! u : K ≅ K', u.hom ≫ k' = k := by
  obtain ⟨a, ha, -⟩ := h'.2 _ k h.1
  obtain ⟨b, hb, -⟩ := h.2 _ k' h'.1
  have := h.mono
  have := h'.mono
  refine ⟨⟨a, b, ?_, ?_⟩, ha, fun z hz => ?_⟩
  · rw [← cancel_mono k, Category.assoc, hb, ha, Category.id_comp]
  · rw [← cancel_mono k', Category.assoc, ha, hb, Category.id_comp]
  · ext
    rw [← cancel_mono k']
    exact hz.trans ha.symm

lemma IsCoker.uniqueIso {X Y Q Q' : C} {c : Y ⟶ Q} {c' : Y ⟶ Q'} {f : X ⟶ Y} (h : IsCoker c f)
    (h' : IsCoker c' f) : ∃! u : Q ≅ Q', c ≫ u.hom = c' := by
  obtain ⟨a, ha, -⟩ := h.2 _ c' h'.1
  obtain ⟨b, hb, -⟩ := h'.2 _ c h.1
  have := h.epi
  have := h'.epi
  refine ⟨⟨a, b, ?_, ?_⟩, ha, fun z hz => ?_⟩
  · rw [← cancel_epi c, ← Category.assoc, ha, hb, Category.comp_id]
  · rw [← cancel_epi c', ← Category.assoc, hb, ha, Category.comp_id]
  · ext
    rw [← cancel_epi c]
    exact hz.trans ha.symm

lemma isKer_kernel {X Y : C} (f : X ⟶ Y) [HasKernel f] : IsKer (kernel.ι f) f :=
  ⟨kernel.condition f, fun _ t ht => ⟨kernel.lift f t ht, kernel.lift_ι f t ht, fun s hs => by
    rw [← cancel_mono (kernel.ι f), kernel.lift_ι]; exact hs⟩⟩

lemma isCoker_cokernel {X Y : C} (f : X ⟶ Y) [HasCokernel f] : IsCoker (cokernel.π f) f :=
  ⟨cokernel.condition f, fun _ t ht => ⟨cokernel.desc f t ht, cokernel.π_desc f t ht, fun s hs => by
    rw [← cancel_epi (cokernel.π f), cokernel.π_desc]; exact hs⟩⟩

/-- The kernels of the atom are Mathlib's. -/
lemma isKer_iff {K X Y : C} (k : K ⟶ X) (f : X ⟶ Y) :
    IsKer k f ↔ ∃ w : k ≫ f = 0, Nonempty (IsLimit (KernelFork.ofι k w)) := by
  constructor
  · intro h
    exact ⟨h.1, ⟨KernelFork.IsLimit.ofι k h.1 (fun g hg => (h.2 _ g hg).choose)
      (fun g hg => (h.2 _ g hg).choose_spec.1)
      (fun g hg m hm => (h.2 _ g hg).choose_spec.2 m hm)⟩⟩
  · rintro ⟨w, ⟨h⟩⟩
    refine ⟨w, fun T t ht => ?_⟩
    obtain ⟨l, hl⟩ := KernelFork.IsLimit.lift' h t ht
    exact ⟨l, hl, fun s hs => Fork.IsLimit.hom_ext h (hs.trans hl.symm)⟩

/-- The cokernels of the atom are Mathlib's. -/
lemma isCoker_iff {X Y Q : C} (c : Y ⟶ Q) (f : X ⟶ Y) :
    IsCoker c f ↔ ∃ w : f ≫ c = 0, Nonempty (IsColimit (CokernelCofork.ofπ c w)) := by
  constructor
  · intro h
    exact ⟨h.1, ⟨CokernelCofork.IsColimit.ofπ c h.1 (fun g hg => (h.2 _ g hg).choose)
      (fun g hg => (h.2 _ g hg).choose_spec.1)
      (fun g hg m hm => (h.2 _ g hg).choose_spec.2 m hm)⟩⟩
  · rintro ⟨w, ⟨h⟩⟩
    refine ⟨w, fun T t ht => ?_⟩
    obtain ⟨l, hl⟩ := CokernelCofork.IsColimit.desc' h t ht
    exact ⟨l, hl, fun s hs => Cofork.IsColimit.hom_ext h (hs.trans hl.symm)⟩

lemma IsKer.op {K X Y : C} {k : K ⟶ X} {f : X ⟶ Y} (h : IsKer k f) : IsCoker k.op f.op := by
  refine ⟨by rw [← op_comp, h.1, op_zero], fun T t ht => ?_⟩
  obtain ⟨s, hs, hu⟩ := h.2 _ t.unop (Quiver.Hom.op_inj (by simpa using ht))
  exact ⟨s.op, by simp [← op_comp, hs], fun s' hs' => by
    rw [← hu s'.unop (by simp [← hs']), Quiver.Hom.op_unop]⟩

lemma IsCoker.op {X Y Q : C} {c : Y ⟶ Q} {f : X ⟶ Y} (h : IsCoker c f) : IsKer c.op f.op := by
  refine ⟨by rw [← op_comp, h.1, op_zero], fun T t ht => ?_⟩
  obtain ⟨s, hs, hu⟩ := h.2 _ t.unop (Quiver.Hom.op_inj (by simpa using ht))
  exact ⟨s.op, by simp [← op_comp, hs], fun s' hs' => by
    rw [← hu s'.unop (by simp [← hs']), Quiver.Hom.op_unop]⟩

lemma IsKer.unop {K X Y : Cᵒᵖ} {k : K ⟶ X} {f : X ⟶ Y} (h : IsKer k f) :
    IsCoker k.unop f.unop := by
  refine ⟨by rw [← unop_comp, h.1, unop_zero], fun T t ht => ?_⟩
  obtain ⟨s, hs, hu⟩ := h.2 _ t.op (by rw [← Quiver.Hom.op_unop f, ← op_comp, ht, op_zero])
  exact ⟨s.unop, by simp [← unop_comp, hs], fun s' hs' => by
    rw [← hu s'.op (by simp [← hs']), Quiver.Hom.unop_op]⟩

lemma IsCoker.unop {X Y Q : Cᵒᵖ} {c : Y ⟶ Q} {f : X ⟶ Y} (h : IsCoker c f) :
    IsKer c.unop f.unop := by
  refine ⟨by rw [← unop_comp, h.1, unop_zero], fun T t ht => ?_⟩
  obtain ⟨s, hs, hu⟩ := h.2 _ t.op (by rw [← Quiver.Hom.op_unop f, ← op_comp, ht, op_zero])
  exact ⟨s.unop, by simp [← unop_comp, hs], fun s' hs' => by
    rw [← hu s'.op (by simp [← hs']), Quiver.Hom.unop_op]⟩

variable (C) in
/-- The definition of an abelian category in the atom: an additive category with kernels and
cokernels, in which a monomorphism is a kernel of its cokernel and an epimorphism a cokernel of
its kernel. -/
structure AbelianConditions : Prop where
  zero : HasZeroObject C
  sums : HasBinaryBiproducts C
  ker : ∀ {X Y : C} (f : X ⟶ Y), ∃ (K : C) (k : K ⟶ X), IsKer k f
  coker : ∀ {X Y : C} (f : X ⟶ Y), ∃ (Q : C) (c : Y ⟶ Q), IsCoker c f
  mono : ∀ {X Y Q : C} (f : X ⟶ Y) (c : Y ⟶ Q), Mono f → IsCoker c f → IsKer f c
  epi : ∀ {K X Y : C} (f : X ⟶ Y) (k : K ⟶ X), Epi f → IsKer k f → IsCoker f k

/-- The conditions go over into themselves when all arrows are reversed. -/
lemma AbelianConditions.op (h : AbelianConditions C) : AbelianConditions Cᵒᵖ where
  zero := by have := h.zero; infer_instance
  sums := by
    have := h.sums
    have : HasBinaryProducts Cᵒᵖ := inferInstance
    exact HasBinaryBiproducts.of_hasBinaryProducts
  ker f := by
    obtain ⟨Q, c, hc⟩ := h.coker f.unop
    exact ⟨_, _, hc.op⟩
  coker f := by
    obtain ⟨K, k, hk⟩ := h.ker f.unop
    exact ⟨_, _, hk.op⟩
  mono f c _ hc := (h.epi f.unop c.unop inferInstance hc.unop).op
  epi f k _ hk := (h.mono f.unop k.unop inferInstance hk.unop).op

end Definitions

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- In Mathlib's abelian categories a monomorphism is a kernel of some morphism, hence of its
cokernel. -/
lemma mono_isKer {X Y Q : C} (f : X ⟶ Y) (c : Y ⟶ Q) [Mono f] (hc : IsCoker c f) : IsKer f c := by
  let n := normalMonoOfMono f
  obtain ⟨g', hg', -⟩ := hc.2 _ n.g n.w
  have hn : IsKer f n.g := (isKer_iff _ _).2 ⟨n.w, ⟨n.isLimit⟩⟩
  exact ⟨hc.1, fun T t ht => hn.2 T t (by rw [← hg', ← Category.assoc, ht, zero_comp])⟩

lemma epi_isCoker {K X Y : C} (f : X ⟶ Y) (k : K ⟶ X) [Epi f] (hk : IsKer k f) :
    IsCoker f k := by
  let n := normalEpiOfEpi f
  obtain ⟨g', hg', -⟩ := hk.2 _ n.g n.w
  have hn : IsCoker f n.g := (isCoker_iff _ _).2 ⟨n.w, ⟨n.isColimit⟩⟩
  exact ⟨hk.1, fun T t ht => hn.2 T t (by rw [← hg', Category.assoc, ht, comp_zero])⟩

variable (C) in
lemma abelianConditions : AbelianConditions C where
  zero := inferInstance
  sums := inferInstance
  ker f := ⟨_, _, isKer_kernel f⟩
  coker f := ⟨_, _, isCoker_cokernel f⟩
  mono f c _ hc := mono_isKer f c hc
  epi f k _ hk := epi_isCoker f k hk

/-! ### Step 1 -/

lemma mono_iff_zero {X Y : C} (f : X ⟶ Y) :
    Mono f ↔ ∀ (T : C) (t : T ⟶ X), t ≫ f = 0 → t = 0 := by
  constructor
  · intro _ T t ht
    rw [← cancel_mono f, ht, zero_comp]
  · intro h
    refine ⟨fun x y hxy => ?_⟩
    rw [← sub_eq_zero]
    exact h _ _ (by rw [Preadditive.sub_comp, hxy, sub_self])

lemma mono_iff_isZero {K X Y : C} (f : X ⟶ Y) (k : K ⟶ X) (hk : IsKer k f) :
    Mono f ↔ IsZero K := by
  rw [mono_iff_zero]
  constructor
  · intro h
    have := hk.mono
    rw [IsZero.iff_id_eq_zero, ← cancel_mono k, h _ k hk.1, comp_zero, comp_zero]
  · intro h T t ht
    obtain ⟨t', ht', -⟩ := hk.2 _ t ht
    rw [← ht', h.eq_of_tgt t' 0, zero_comp]

/-- The statement on epimorphisms is the one on monomorphisms in the opposite category. -/
lemma epi_iff_isZero {X Y Q : C} (f : X ⟶ Y) (c : Y ⟶ Q) (hc : IsCoker c f) :
    Epi f ↔ IsZero Q := by
  rw [← op_mono_iff, mono_iff_isZero f.op c.op hc.op]
  exact ⟨fun h => h.unop, fun h => h.op⟩

lemma isIso_of_both {X Y : C} (f : X ⟶ Y) [Mono f] [Epi f] : IsIso f := by
  have hc := isCoker_cokernel f
  have h0 : cokernel.π f = 0 := ((epi_iff_isZero f _ hc).1 inferInstance).eq_of_tgt _ _
  obtain ⟨s, hs, -⟩ := (mono_isKer f _ hc).2 _ (𝟙 Y) (by rw [h0, comp_zero])
  exact ⟨s, by rw [← cancel_mono f, Category.assoc, hs, Category.comp_id, Category.id_comp], hs⟩

/-! ### Step 2 -/

/-- The morphism to the kernel of the cokernel is an epimorphism. -/
lemma epi_to_image {X Y Q I : C} (f : X ⟶ Y) (c : Y ⟶ Q) (hc : IsCoker c f) (m : I ⟶ Y)
    (hm : IsKer m c) (e : X ⟶ I) (he : e ≫ m = f) : Epi e := by
  have := hm.mono
  rw [Preadditive.epi_iff_cancel_zero]
  intro T t ht
  -- `n` is a kernel of `t`, and `e` factors through `n`
  have hn := isKer_kernel t
  have := hn.mono
  obtain ⟨e', he', -⟩ := hn.2 _ e ht
  -- `mn` is a kernel of its cokernel `d`
  have hd := isCoker_cokernel (kernel.ι t ≫ m)
  have hmn := mono_isKer (kernel.ι t ≫ m) _ hd
  set d := cokernel.π (kernel.ι t ≫ m)
  have hfd : f ≫ d = 0 := by
    rw [← he, ← he', Category.assoc, Category.assoc, ← Category.assoc (kernel.ι t), hd.1, comp_zero]
  obtain ⟨d', hd', -⟩ := hc.2 _ d hfd
  have hmd : m ≫ d = 0 := by rw [← hd', ← Category.assoc, hm.1, zero_comp]
  obtain ⟨s, hs, -⟩ := hmn.2 _ m hmd
  have hsn : s ≫ kernel.ι t = 𝟙 I := by
    rw [← cancel_mono m, Category.assoc, hs, Category.id_comp]
  rw [← Category.id_comp t, ← hsn, Category.assoc, hn.1, comp_zero]

lemma exists_factorisation {X Y Q : C} (f : X ⟶ Y) (c : Y ⟶ Q) (hc : IsCoker c f) :
    ∃ (I : C) (e : X ⟶ I) (m : I ⟶ Y), Epi e ∧ Mono m ∧ e ≫ m = f ∧ IsKer m c := by
  have hm := isKer_kernel c
  obtain ⟨e, he, -⟩ := hm.2 _ f hc.1
  exact ⟨_, e, _, epi_to_image f c hc _ hm e he, hm.mono, he, hm⟩

/-! ### Step 3 -/

/-- `f = me` and `e` have the same kernels. -/
lemma isKer_factor {K X Y I : C} {f : X ⟶ Y} {k : K ⟶ X} (hk : IsKer k f) (e : X ⟶ I) (m : I ⟶ Y)
    [Mono m] (h : e ≫ m = f) : IsKer k e := by
  have key : ∀ {T : C} (t : T ⟶ X), t ≫ f = 0 ↔ t ≫ e = 0 := fun t => by
    rw [← h, ← Category.assoc]
    exact ⟨fun h0 => zero_of_comp_mono m h0, fun h0 => by rw [h0, zero_comp]⟩
  exact ⟨(key _).1 hk.1, fun T t ht => hk.2 T t ((key t).2 ht)⟩

lemma factorisation_unique {X Y I I' : C} {f : X ⟶ Y} (e : X ⟶ I) (m : I ⟶ Y) (e' : X ⟶ I')
    (m' : I' ⟶ Y) [Epi e] [Mono m] [Epi e'] [Mono m'] (h : e ≫ m = f) (h' : e' ≫ m' = f) :
    ∃! u : I ≅ I', e ≫ u.hom = e' ∧ u.hom ≫ m' = m := by
  have hk := isKer_kernel f
  have he := epi_isCoker e _ (isKer_factor hk e m h)
  have he' := epi_isCoker e' _ (isKer_factor hk e' m' h')
  obtain ⟨u, hu, -⟩ := he.2 _ e' he'.1
  obtain ⟨w, hw, -⟩ := he'.2 _ e he.1
  refine ⟨⟨u, w, ?_, ?_⟩, ⟨hu, ?_⟩, fun z hz => ?_⟩
  · rw [← cancel_epi e, ← Category.assoc, hu, hw, Category.comp_id]
  · rw [← cancel_epi e', ← Category.assoc, hw, hu, Category.comp_id]
  · change u ≫ m' = m
    rw [← cancel_epi e, ← Category.assoc, hu, h', h]
  · ext
    rw [← cancel_epi e]
    exact hz.1.trans hu.symm

/-- The monomorphism of any factorisation is a kernel of the cokernel. -/
lemma isKer_of_factorisation {X Y I Q : C} {f : X ⟶ Y} (e : X ⟶ I) (m : I ⟶ Y) [Epi e] [Mono m]
    (h : e ≫ m = f) (c : Y ⟶ Q) (hc : IsCoker c f) : IsKer m c := by
  obtain ⟨I', e', m', _, _, h', hm'⟩ := exists_factorisation f c hc
  obtain ⟨u, ⟨-, hu⟩, -⟩ := factorisation_unique e m e' m' h h'
  refine ⟨by rw [← hu, Category.assoc, hm'.1, comp_zero], fun T t ht => ?_⟩
  obtain ⟨s, hs, -⟩ := hm'.2 T t ht
  refine ⟨s ≫ u.inv, by simp [← hu, hs], fun r hr => ?_⟩
  rw [← cancel_mono m, hr, ← hu]
  simp [hs]

/-! ### Step 4 -/

/-- Exactness of `A → B → C` as in part (c): the composition is `0`, and so is the composition of a
kernel of the second morphism with a cokernel of the first. -/
def ExactAt {A B D : C} (f : A ⟶ B) (g : B ⟶ D) : Prop :=
  f ≫ g = 0 ∧ ∀ (K Q : C) (k : K ⟶ B) (c : B ⟶ Q), IsKer k g → IsCoker c f → k ≫ c = 0

/-- One kernel and one cokernel are enough. -/
lemma exactAt_iff {A B D K Q : C} (f : A ⟶ B) (g : B ⟶ D) (k : K ⟶ B) (c : B ⟶ Q)
    (hk : IsKer k g) (hc : IsCoker c f) : ExactAt f g ↔ f ≫ g = 0 ∧ k ≫ c = 0 := by
  refine ⟨fun h => ⟨h.1, h.2 _ _ k c hk hc⟩, fun h => ⟨h.1, fun K' Q' k' c' hk' hc' => ?_⟩⟩
  obtain ⟨a, ha, -⟩ := hk.2 _ k' hk'.1
  obtain ⟨b, hb, -⟩ := hc.2 _ c' hc'.1
  rw [← ha, ← hb, Category.assoc, ← Category.assoc k, h.2, zero_comp, comp_zero]

/-- The exact sequences of the atom are Mathlib's. -/
lemma exactAt_iff_exact {A B D : C} (f : A ⟶ B) (g : B ⟶ D) :
    ExactAt f g ↔ ∃ w : f ≫ g = 0, (ShortComplex.mk f g w).Exact := by
  rw [exactAt_iff f g _ _ (isKer_kernel g) (isCoker_cokernel f)]
  constructor
  · rintro ⟨w, h⟩
    exact ⟨w, (ShortComplex.exact_iff_kernel_ι_comp_cokernel_π_zero _).2 h⟩
  · rintro ⟨w, h⟩
    exact ⟨w, (ShortComplex.exact_iff_kernel_ι_comp_cokernel_π_zero _).1 h⟩

lemma exactAt_iff_subobject {A B D K I : C} (f : A ⟶ B) (g : B ⟶ D) (k : K ⟶ B) (hk : IsKer k g)
    (e : A ⟶ I) (m : I ⟶ B) [Epi e] [Mono m] [Mono k] (h : e ≫ m = f) :
    ExactAt f g ↔ Subobject.mk m = Subobject.mk k := by
  have hc := isCoker_cokernel f
  have hm := isKer_of_factorisation e m h _ hc
  rw [exactAt_iff f g k _ hk hc]
  have h1 : f ≫ g = 0 ↔ Subobject.mk m ≤ Subobject.mk k := by
    have h3 : (e ≫ m) ≫ g = 0 ↔ m ≫ g = 0 := by
      rw [Category.assoc]
      exact ⟨fun h0 => zero_of_epi_comp e h0, fun h0 => by rw [h0, comp_zero]⟩
    rw [← h, h3]
    constructor
    · intro h0
      obtain ⟨s, hs, -⟩ := hk.2 _ m h0
      exact Subobject.mk_le_mk_of_comm s hs
    · intro hle
      rw [← Subobject.ofMkLEMk_comp hle, Category.assoc, hk.1, comp_zero]
  have h2 : k ≫ cokernel.π f = 0 ↔ Subobject.mk k ≤ Subobject.mk m := by
    constructor
    · intro h0
      obtain ⟨s, hs, -⟩ := hm.2 _ k h0
      exact Subobject.mk_le_mk_of_comm s hs
    · intro hle
      rw [← Subobject.ofMkLEMk_comp hle, Category.assoc, hm.1, comp_zero]
  rw [h1, h2, le_antisymm_iff]

lemma exactAt_op {A B D : C} (f : A ⟶ B) (g : B ⟶ D) : ExactAt f g ↔ ExactAt g.op f.op := by
  have hk := isKer_kernel g
  have hc := isCoker_cokernel f
  rw [exactAt_iff f g _ _ hk hc, exactAt_iff g.op f.op _ _ hc.op hk.op]
  simp only [← op_comp, ← op_zero, Quiver.Hom.op_inj.eq_iff]

/-- `cat.abelian.exactness.proof`: kernels are monomorphisms, cokernels are epimorphisms, both
are unique up to a unique isomorphism; the conditions on an abelian category are self-dual, and parts
(a), (b) and (c). In (c) exactness is also compared with Mathlib's image and kernel subobjects and
with `ShortComplex.Exact`. -/
theorem exactness :
    -- kernels and cokernels
    (∀ {X Y : C} (f : X ⟶ Y),
      (∀ (K : C) (k : K ⟶ X), IsKer k f → Mono k ∧
        ∀ (K' : C) (k' : K' ⟶ X), IsKer k' f → ∃! u : K ≅ K', u.hom ≫ k' = k) ∧
      (∀ (Q : C) (c : Y ⟶ Q), IsCoker c f → Epi c ∧
        ∀ (Q' : C) (c' : Y ⟶ Q'), IsCoker c' f → ∃! u : Q ≅ Q', c ≫ u.hom = c')) ∧
    (∀ (D : Type u) [Category.{v} D] [Preadditive D],
      AbelianConditions D → AbelianConditions Dᵒᵖ) ∧
    AbelianConditions C ∧
    -- (a)
    (∀ {X Y : C} (f : X ⟶ Y),
      (∀ (K : C) (k : K ⟶ X), IsKer k f → (Mono f ↔ IsZero K)) ∧
      (∀ (Q : C) (c : Y ⟶ Q), IsCoker c f → (Epi f ↔ IsZero Q)) ∧
      (Mono f → Epi f → IsIso f)) ∧
    -- (b)
    (∀ {X Y : C} (f : X ⟶ Y),
      (∃ (I : C) (e : X ⟶ I) (m : I ⟶ Y), Epi e ∧ Mono m ∧ e ≫ m = f) ∧
      ∀ (I : C) (e : X ⟶ I) (m : I ⟶ Y), Epi e → Mono m → e ≫ m = f →
        (∀ (Q : C) (c : Y ⟶ Q), IsCoker c f → IsKer m c) ∧
        (∀ (K : C) (k : K ⟶ X), IsKer k f → IsCoker e k) ∧
        ∀ (I' : C) (e' : X ⟶ I') (m' : I' ⟶ Y), Epi e' → Mono m' → e' ≫ m' = f →
          ∃! u : I ≅ I', e ≫ u.hom = e' ∧ u.hom ≫ m' = m) ∧
    -- (c)
    (∀ {A B D : C} (f : A ⟶ B) (g : B ⟶ D),
      (∀ (K Q : C) (k : K ⟶ B) (c : B ⟶ Q), IsKer k g → IsCoker c f →
        (ExactAt f g ↔ f ≫ g = 0 ∧ k ≫ c = 0)) ∧
      (∀ (K I : C) (k : K ⟶ B) (e : A ⟶ I) (m : I ⟶ B) [Mono k] [Mono m], IsKer k g → Epi e →
        e ≫ m = f → (ExactAt f g ↔ Subobject.mk m = Subobject.mk k)) ∧
      (ExactAt f g ↔ imageSubobject f = kernelSubobject g) ∧
      (ExactAt f g ↔ ∃ w : f ≫ g = 0, (ShortComplex.mk f g w).Exact) ∧
      (ExactAt f g ↔ ExactAt g.op f.op)) := by
  refine ⟨fun f => ⟨fun K k h => ⟨h.mono, fun K' k' h' => h.uniqueIso h'⟩,
    fun Q c h => ⟨h.epi, fun Q' c' h' => h.uniqueIso h'⟩⟩, fun D _ _ h => h.op, abelianConditions C, fun f => ⟨fun K k => mono_iff_isZero f k,
    fun Q c => epi_iff_isZero f c, fun _ _ => isIso_of_both f⟩, fun f => ⟨?_, ?_⟩, fun f g =>
    ⟨fun K Q k c => exactAt_iff f g k c, ?_, ?_, exactAt_iff_exact f g, exactAt_op f g⟩⟩
  · obtain ⟨I, e, m, he, hm, h, -⟩ := exists_factorisation f _ (isCoker_cokernel f)
    exact ⟨I, e, m, he, hm, h⟩
  · intro I e m _ _ h
    exact ⟨fun Q c => isKer_of_factorisation e m h c,
      fun K k hk => epi_isCoker e k (isKer_factor hk e m h),
      fun I' e' m' _ _ h' => factorisation_unique e m e' m' h h'⟩
  · intro K I k e m _ _ hk _ h
    exact exactAt_iff_subobject f g k hk e m h
  · exact exactAt_iff_subobject f g _ (isKer_kernel g) (factorThruImage f) (image.ι f)
      (image.fac f)

end Arche.Lessons.AbelianCategories.Exactness
