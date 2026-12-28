import Arche.Lessons.AbelianCategories.Exactness

/-!
# One demand instead of two

Certificate for `cat.middle.abelian.proof`. Kernels, cokernels and the conditions on an abelian
category are those of `cat.abelian.exactness`, in the form of its certificate. Composition is written
in the order of the diagram: `q ≫ h ≫ m` is the `mhq` of the text. Mathlib's comparison of the
coimage and the image is not used.
-/

open CategoryTheory CategoryTheory.Limits
open Arche.Lessons.AbelianCategories.Exactness

universe v u

namespace Arche.Lessons.Next.N6Middle.Abelian

section Definitions

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- The choices in the statement: `k` is a kernel and `c` a cokernel of `f`, and `q` is a cokernel of
`k` and `m` a kernel of `c`. -/
structure Choice {K X Y Z Q I : C} (f : X ⟶ Y) (k : K ⟶ X) (c : Y ⟶ Z) (q : X ⟶ Q)
    (m : I ⟶ Y) : Prop where
  ker : IsKer k f
  coker : IsCoker c f
  left : IsCoker q k
  right : IsKer m c

/-- All arrows turned round: `q` and `m` are exchanged. -/
lemma Choice.unop {K X Y Z Q I : Cᵒᵖ} {f : X ⟶ Y} {k : K ⟶ X} {c : Y ⟶ Z} {q : X ⟶ Q}
    {m : I ⟶ Y} (H : Choice f k c q m) : Choice f.unop c.unop k.unop m.unop q.unop :=
  ⟨H.coker.unop, H.ker.unop, H.right.unop, H.left.unop⟩

variable (C) in
/-- For every `f` and all choices the middle arrow is an isomorphism. -/
def AllMiddle : Prop :=
  ∀ {K X Y Z Q I : C} (f : X ⟶ Y) (k : K ⟶ X) (c : Y ⟶ Z) (q : X ⟶ Q) (m : I ⟶ Y) (h : Q ⟶ I),
    Choice f k c q m → q ≫ h ≫ m = f → IsIso h

variable (C) in
/-- For every `f` the middle arrow is an isomorphism for some choice. -/
def SomeMiddle : Prop :=
  ∀ {X Y : C} (f : X ⟶ Y), ∃ (K Z Q I : C) (k : K ⟶ X) (c : Y ⟶ Z) (q : X ⟶ Q) (m : I ⟶ Y)
    (h : Q ⟶ I), Choice f k c q m ∧ q ≫ h ≫ m = f ∧ IsIso h

/-! ### Step 1 -/

lemma existsUnique_middle {K X Y Z Q I : C} {f : X ⟶ Y} {k : K ⟶ X} {c : Y ⟶ Z} {q : X ⟶ Q}
    {m : I ⟶ Y} (H : Choice f k c q m) : ∃! h : Q ⟶ I, q ≫ h ≫ m = f := by
  have := H.left.epi
  have := H.right.mono
  -- `f = gq`
  obtain ⟨g, hg, -⟩ := H.left.2 _ f H.ker.1
  -- `cg = 0`, since `q` is epic
  have hgc : g ≫ c = 0 := by
    rw [← cancel_epi q, ← Category.assoc, hg, H.coker.1, comp_zero]
  -- `g = mh`
  obtain ⟨h, hh, -⟩ := H.right.2 _ g hgc
  refine ⟨h, show q ≫ h ≫ m = f by rw [hh, hg], fun h' hh' => ?_⟩
  rw [← cancel_mono m, ← cancel_epi q, hh', hh, hg]

/-! ### The choice does not matter -/

lemma isCoker_of_kernels {K K' X Y Q : C} {f : X ⟶ Y} {k : K ⟶ X} {k' : K' ⟶ X} {q : X ⟶ Q}
    (hk : IsKer k f) (hk' : IsKer k' f) (hq : IsCoker q k) : IsCoker q k' := by
  obtain ⟨a, ha, -⟩ := hk.2 _ k' hk'.1
  obtain ⟨b, hb, -⟩ := hk'.2 _ k hk.1
  exact ⟨by rw [← ha, Category.assoc, hq.1, comp_zero],
    fun T t ht => hq.2 T t (by rw [← hb, Category.assoc, ht, comp_zero])⟩

lemma isKer_of_cokernels {X Y Z Z' I : C} {f : X ⟶ Y} {c : Y ⟶ Z} {c' : Y ⟶ Z'} {m : I ⟶ Y}
    (hc : IsCoker c f) (hc' : IsCoker c' f) (hm : IsKer m c) : IsKer m c' := by
  obtain ⟨a, ha, -⟩ := hc.2 _ c' hc'.1
  obtain ⟨b, hb, -⟩ := hc'.2 _ c hc.1
  exact ⟨by rw [← ha, ← Category.assoc, hm.1, zero_comp],
    fun T t ht => hm.2 T t (by rw [← hb, ← Category.assoc, ht, zero_comp])⟩

/-- Two middle arrows of `f` differ by isomorphisms at both ends. -/
lemma middle_unique {K X Y Z Q I K' Z' Q' I' : C} {f : X ⟶ Y} {k : K ⟶ X} {c : Y ⟶ Z} {q : X ⟶ Q}
    {m : I ⟶ Y} {h : Q ⟶ I} {k' : K' ⟶ X} {c' : Y ⟶ Z'} {q' : X ⟶ Q'} {m' : I' ⟶ Y}
    {h' : Q' ⟶ I'} (H : Choice f k c q m) (H' : Choice f k' c' q' m') (e : q ≫ h ≫ m = f)
    (e' : q' ≫ h' ≫ m' = f) : ∃ (a : Q ≅ Q') (b : I ≅ I'), h' = a.inv ≫ h ≫ b.hom := by
  obtain ⟨a, ha, -⟩ := (isCoker_of_kernels H.ker H'.ker H.left).uniqueIso H'.left
  obtain ⟨b, hb, -⟩ := (isKer_of_cokernels H.coker H'.coker H.right).uniqueIso H'.right
  have ha' : q' ≫ a.inv = q := by rw [← ha, Category.assoc, a.hom_inv_id, Category.comp_id]
  refine ⟨a, b, (existsUnique_middle H').unique e' ?_⟩
  rw [Category.assoc, Category.assoc, hb, ← Category.assoc, ha', e]

lemma isIso_middle {K X Y Z Q I K' Z' Q' I' : C} {f : X ⟶ Y} {k : K ⟶ X} {c : Y ⟶ Z} {q : X ⟶ Q}
    {m : I ⟶ Y} {h : Q ⟶ I} {k' : K' ⟶ X} {c' : Y ⟶ Z'} {q' : X ⟶ Q'} {m' : I' ⟶ Y}
    {h' : Q' ⟶ I'} (H : Choice f k c q m) (H' : Choice f k' c' q' m') (e : q ≫ h ≫ m = f)
    (e' : q' ≫ h' ≫ m' = f) (hh : IsIso h) : IsIso h' := by
  obtain ⟨a, b, rfl⟩ := middle_unique H H' e e'
  infer_instance

/-! ### Step 2 -/

/-- The conditions of the atom make a category abelian in the sense of Mathlib, with the same
addition of morphisms. This is needed to quote `cat.abelian.exactness`. -/
@[reducible] noncomputable def toAbelian (h : AbelianConditions C) : CategoryTheory.Abelian C :=
  have := h.zero
  have := h.sums
  { (‹Preadditive C›) with
    has_finite_products := hasFiniteProducts_of_has_binary_and_terminal
    has_kernels := ⟨fun f => by
      obtain ⟨K, k, hk⟩ := h.ker f
      obtain ⟨w, ⟨l⟩⟩ := (isKer_iff k f).1 hk
      exact ⟨⟨⟨_, l⟩⟩⟩⟩
    has_cokernels := ⟨fun f => by
      obtain ⟨Q, c, hc⟩ := h.coker f
      obtain ⟨w, ⟨l⟩⟩ := (isCoker_iff c f).1 hc
      exact ⟨⟨⟨_, l⟩⟩⟩⟩
    normalMonoOfMono := fun f hf => by
      obtain ⟨Q, c, hc⟩ := h.coker f
      obtain ⟨w, ⟨l⟩⟩ := (isKer_iff f c).1 (h.mono f c hf hc)
      exact ⟨⟨Q, c, w, l⟩⟩
    normalEpiOfEpi := fun f hf => by
      obtain ⟨K, k, hk⟩ := h.ker f
      obtain ⟨w, ⟨l⟩⟩ := (isCoker_iff f k).1 (h.epi f k hf hk)
      exact ⟨⟨K, k, w, l⟩⟩ }

/-- `cat.abelian.exactness` (b), as it is used here: `f = me`, where `e` is a cokernel of the kernel
of `f`. -/
lemma exists_coker_factor {K X Y Z I : C} (hC : AbelianConditions C) {f : X ⟶ Y} {k : K ⟶ X}
    {c : Y ⟶ Z} {m : I ⟶ Y} (hk : IsKer k f) (hc : IsCoker c f) (hm : IsKer m c) :
    ∃ e : X ⟶ I, e ≫ m = f ∧ IsCoker e k := by
  let _ := toAbelian hC
  have := hm.mono
  obtain ⟨e, he, -⟩ := hm.2 _ f hc.1
  have := epi_to_image f c hc m hm e he
  exact ⟨e, he, epi_isCoker e k (isKer_factor hk e m he)⟩

lemma allMiddle_of_abelian (hC : AbelianConditions C) : AllMiddle C := by
  intro K X Y Z Q I f k c q m h H e
  obtain ⟨e', he', hc⟩ := exists_coker_factor hC H.ker H.coker H.right
  -- the isomorphism `v` with `vq = e'`
  obtain ⟨w, hw, -⟩ := H.left.uniqueIso hc
  have : h = w.hom := (existsUnique_middle H).unique e (by rw [← Category.assoc, hw, he'])
  rw [this]
  infer_instance

/-! ### Step 3 -/

lemma allMiddle_of_some (H : SomeMiddle C) : AllMiddle C := by
  intro K X Y Z Q I f k c q m h hc e
  obtain ⟨K', Z', Q', I', k', c', q', m', h', hc', e', hh⟩ := H f
  exact isIso_middle hc' hc e' e hh

lemma isKer_iso_comp {X I Y Z : C} {m : I ⟶ Y} {c : Y ⟶ Z} (hm : IsKer m c) (h : X ⟶ I)
    [IsIso h] : IsKer (h ≫ m) c := by
  refine ⟨by rw [Category.assoc, hm.1, comp_zero], fun T t ht => ?_⟩
  obtain ⟨s, hs, hu⟩ := hm.2 T t ht
  exact ⟨s ≫ inv h, by simp [hs], fun r hr => by
    rw [← hu (r ≫ h) (show (r ≫ h) ≫ m = t by rw [Category.assoc]; exact hr)]; simp⟩

/-- Each monomorphism is a kernel of its cokernel. -/
lemma mono_isKer_of_middle (hz : HasZeroObject C)
    (hker : ∀ {X Y : C} (f : X ⟶ Y), ∃ (K : C) (k : K ⟶ X), IsKer k f) (H : AllMiddle C)
    {X Y Z : C} (f : X ⟶ Y) (c : Y ⟶ Z) (hf : Mono f) (hc : IsCoker c f) : IsKer f c := by
  obtain ⟨O, hO⟩ := hz
  -- the kernel is `0 → X`
  have h0 : IsKer (0 : O ⟶ X) f := ⟨zero_comp, fun T t ht =>
    ⟨0, show (0 : T ⟶ O) ≫ 0 = t by rw [comp_zero, ← cancel_mono f, ht, zero_comp], fun _ _ => hO.eq_of_tgt _ _⟩⟩
  -- the identity is a cokernel of it
  have h1 : IsCoker (𝟙 X) (0 : O ⟶ X) := ⟨zero_comp, fun T t _ =>
    ⟨t, Category.id_comp t, fun s hs => by rw [← hs]; exact (Category.id_comp s).symm⟩⟩
  obtain ⟨I, m, hm⟩ := hker c
  have hch : Choice f (0 : O ⟶ X) c (𝟙 X) m := ⟨h0, hc, h1, hm⟩
  obtain ⟨h, hh, -⟩ := existsUnique_middle hch
  have : IsIso h := H f _ c _ m h hch hh
  have hf : f = h ≫ m := by rw [← hh]; exact Category.id_comp _
  rw [hf]
  exact isKer_iso_comp hm h

/-- The hypothesis goes over into itself when all arrows are turned round. -/
lemma AllMiddle.op (H : AllMiddle C) : AllMiddle Cᵒᵖ := by
  intro K X Y Z Q I f k c q m h hc e
  have : IsIso h.unop := H f.unop c.unop k.unop m.unop q.unop h.unop hc.unop (by
    rw [← e, unop_comp, unop_comp, Category.assoc])
  exact (isIso_unop_iff h).1 this

lemma abelian_of_middle (hz : HasZeroObject C) (hs : HasBinaryBiproducts C)
    (hker : ∀ {X Y : C} (f : X ⟶ Y), ∃ (K : C) (k : K ⟶ X), IsKer k f)
    (hcoker : ∀ {X Y : C} (f : X ⟶ Y), ∃ (Q : C) (c : Y ⟶ Q), IsCoker c f) (H : AllMiddle C) :
    AbelianConditions C where
  zero := hz
  sums := hs
  ker := hker
  coker := hcoker
  mono := mono_isKer_of_middle hz hker H
  epi f k _ hk := by
    have hz' : HasZeroObject Cᵒᵖ := inferInstance
    refine (mono_isKer_of_middle hz' (fun g => ?_) H.op f.op k.op inferInstance hk.op).unop
    obtain ⟨Q, c, hc⟩ := hcoker g.unop
    exact ⟨_, _, hc.op⟩

end Definitions

/-- `cat.middle.abelian.proof`: in an additive category with kernels and cokernels, (a) each `f` has
exactly one middle arrow, and (b) the category is abelian if and only if all middle arrows are
isomorphisms. For (b) all choices of `q` and `m` may be tested, or one for each `f`. The last part
says that "abelian" here means the same as in Mathlib. -/
theorem middle_abelian (C : Type u) [Category.{v} C] [P : Preadditive C] (hz : HasZeroObject C)
    (hs : HasBinaryBiproducts C)
    (hker : ∀ {X Y : C} (f : X ⟶ Y), ∃ (K : C) (k : K ⟶ X), IsKer k f)
    (hcoker : ∀ {X Y : C} (f : X ⟶ Y), ∃ (Q : C) (c : Y ⟶ Q), IsCoker c f) :
    -- (a)
    (∀ {K X Y Z Q I : C} (f : X ⟶ Y) (k : K ⟶ X) (c : Y ⟶ Z) (q : X ⟶ Q) (m : I ⟶ Y),
      IsKer k f → IsCoker c f → IsCoker q k → IsKer m c → ∃! h : Q ⟶ I, q ≫ h ≫ m = f) ∧
    -- (b)
    (AbelianConditions C ↔ AllMiddle C) ∧
    (AbelianConditions C ↔ SomeMiddle C) ∧
    (AbelianConditions C ↔ ∃ A : CategoryTheory.Abelian C, A.toPreadditive = P) := by
  have key : AbelianConditions C ↔ AllMiddle C :=
    ⟨allMiddle_of_abelian, abelian_of_middle hz hs hker hcoker⟩
  refine ⟨fun f k c q m h1 h2 h3 h4 => existsUnique_middle ⟨h1, h2, h3, h4⟩, key,
    ⟨fun hC X Y f => ?_, fun H => key.2 (allMiddle_of_some H)⟩,
    ⟨fun hC => ⟨toAbelian hC, rfl⟩, ?_⟩⟩
  · obtain ⟨K, k, hk⟩ := hker f
    obtain ⟨Z, c, hc⟩ := hcoker f
    obtain ⟨Q, q, hq⟩ := hcoker k
    obtain ⟨I, m, hm⟩ := hker c
    have H : Choice f k c q m := ⟨hk, hc, hq, hm⟩
    obtain ⟨h, hh, -⟩ := existsUnique_middle H
    exact ⟨K, Z, Q, I, k, c, q, m, h, H, hh, key.1 hC f k c q m h H hh⟩
  · rintro ⟨A, rfl⟩
    exact abelianConditions C

end Arche.Lessons.Next.N6Middle.Abelian
