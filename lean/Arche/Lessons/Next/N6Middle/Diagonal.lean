import Arche.Lessons.Category.Coequalisers
import Arche.Lessons.Category.Equalisers
import Arche.Lessons.Category.ImagesInCategories

/-!
A quotient followed by an inclusion, and the middle arrow: cat.middle.diagonal.proof and
cat.middle.two-images.proof. In Lean `f ≫ g` is the prose `g ∘ f`. Equalisers, coequalisers,
pullbacks and pushouts are those of `Universal`: exactly one arrow such that. A kernel pair is a
pullback of an arrow with itself, a cokernel pair a pushout of an arrow with itself. Mathlib's
regular epimorphisms, kernel pairs and images are not used.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N6Middle.Diagonal

open CategoryTheory Opposite
open Arche.Lessons.Category Arche.Lessons.Category.Universal
open Arche.Lessons.Category.SubobjectMeets (Monic)
open Arche.Lessons.Category.ImagesInCategories (IsImage)

universe u v

section
variable {C : Type u} [Category.{v} C]

/-! ### The diagonal -/

/-- Step 1. The monic arrow sees no difference, so `e'` passes through `e` in one way, and the
arrow found lies over `Y`. -/
theorem partA {W X I I' Y : C} {a b : W ⟶ X} {e : X ⟶ I} {m : I ⟶ Y} {f : X ⟶ Y}
    (he : Coequaliser a b e) (hf : e ≫ m = f) {e' : X ⟶ I'} {m' : I' ⟶ Y} (hm' : Mono m')
    (hf' : e' ≫ m' = f) :
    (∃! w : I ⟶ I', e ≫ w = e') ∧ ∀ w : I ⟶ I', e ≫ w = e' → w ≫ m' = m := by
  have chain : (a ≫ e') ≫ m' = (b ≫ e') ≫ m' := by
    calc
      (a ≫ e') ≫ m' = a ≫ f := by rw [Category.assoc, hf']
      _ = (a ≫ e) ≫ m := by rw [Category.assoc, hf]
      _ = (b ≫ e) ≫ m := by rw [he.fork]
      _ = b ≫ f := by rw [Category.assoc, hf]
      _ = (b ≫ e') ≫ m' := by rw [Category.assoc, hf']
  have same : a ≫ e' = b ≫ e' := hm'.right_cancellation _ _ chain
  refine ⟨he.mediate I' e' same, fun w hw => Coequalisers.cancel he _ _ ?_⟩
  calc
    e ≫ (w ≫ m') = (e ≫ w) ≫ m' := (Category.assoc _ _ _).symm
    _ = e' ≫ m' := by rw [hw]
    _ = e ≫ m := hf'.trans hf.symm

/-- Step 1, the conclusion: `(I, m)` is an image. -/
theorem image {W X I Y : C} {a b : W ⟶ X} {e : X ⟶ I} {m : I ⟶ Y} {f : X ⟶ Y}
    (he : Coequaliser a b e) (hm : Mono m) (hf : e ≫ m = f) : IsImage f ⟨I, m, hm⟩ := by
  refine ⟨⟨e, hf⟩, fun J ⟨e', he'⟩ => ?_⟩
  obtain ⟨⟨w, hw, _⟩, over⟩ := partA he hf J.mono he'
  exact ⟨w, over w hw⟩

/-- Step 2. A coequaliser of some pair is one of the kernel pair. -/
theorem partB {W X I Y R : C} {a b : W ⟶ X} {e : X ⟶ I} {m : I ⟶ Y} {f : X ⟶ Y}
    (he : Coequaliser a b e) (hm : Mono m) (hf : e ≫ m = f) {r s : R ⟶ X}
    (hrs : Pullback f f r s) : Coequaliser r s e := by
  constructor
  · refine hm.right_cancellation _ _ ?_
    rw [Category.assoc, Category.assoc, hf, hrs.comm]
  · intro Z k hk
    have hab : a ≫ f = b ≫ f := by
      rw [← hf, ← Category.assoc, he.fork, Category.assoc]
    obtain ⟨t, ⟨ha, hb⟩, _⟩ := hrs.mediate W a b hab
    refine he.mediate Z k ?_
    calc
      a ≫ k = t ≫ (r ≫ k) := by rw [← ha, Category.assoc]
      _ = t ≫ (s ≫ k) := by rw [hk]
      _ = b ≫ k := by rw [← hb, Category.assoc]

/-- Step 3. With the roles exchanged there is an arrow back. -/
theorem partC {W W' X I I' Y : C} {a b : W ⟶ X} {a' b' : W' ⟶ X} {e : X ⟶ I} {m : I ⟶ Y}
    {f : X ⟶ Y} (he : Coequaliser a b e) (hm : Mono m) (hf : e ≫ m = f)
    {e' : X ⟶ I'} {m' : I' ⟶ Y} (he' : Coequaliser a' b' e') (hf' : e' ≫ m' = f)
    (w : I ⟶ I') (hw : e ≫ w = e') : IsIso w := by
  obtain ⟨w', hw', _⟩ := (partA he' hf' hm hf).1
  have one : w ≫ w' = 𝟙 I := Coequalisers.cancel he _ _ (by
    rw [← Category.assoc, hw, hw', Category.comp_id])
  have two : w' ≫ w = 𝟙 I' := Coequalisers.cancel he' _ _ (by
    rw [← Category.assoc, hw', hw, Category.comp_id])
  exact (IsomorphismRules.isIso_iff w).mpr ⟨w', one, two⟩

/-- Certifies `cat.middle.diagonal.proof`: parts (a), (b) and (c). -/
theorem diagonal {W X I Y : C} (a b : W ⟶ X) (e : X ⟶ I) (m : I ⟶ Y) (f : X ⟶ Y)
    (he : Coequaliser a b e) (hm : Mono m) (hf : f = e ≫ m) :
    -- (a)
    ((∀ (I' : C) (e' : X ⟶ I') (m' : I' ⟶ Y), Mono m' → f = e' ≫ m' →
        ∃ w : I ⟶ I', e ≫ w = e' ∧ (∀ w' : I ⟶ I', e ≫ w' = e' → w' = w) ∧ w ≫ m' = m) ∧
      IsImage f ⟨I, m, hm⟩) ∧
    -- (b)
    (∀ (R : C) (r s : R ⟶ X), Pullback f f r s → Coequaliser r s e) ∧
    -- (c)
    (∀ (I' W' : C) (e' : X ⟶ I') (m' : I' ⟶ Y) (a' b' : W' ⟶ X), Mono m' → f = e' ≫ m' →
      Coequaliser a' b' e' → ∀ w : I ⟶ I', e ≫ w = e' → IsIso w) := by
  refine ⟨⟨fun I' e' m' hm' hf' => ?_, image he hm hf.symm⟩,
    fun R r s hrs => partB he hm hf.symm hrs,
    fun I' W' e' m' a' b' _ hf' he' w hw => partC he hm hf.symm he' hf'.symm w hw⟩
  obtain ⟨⟨w, hw, only⟩, over⟩ := partA he hf.symm hm' hf'.symm
  exact ⟨w, hw, only, over w hw⟩

/-! ### The opposite category -/

/-- An equaliser is monic. -/
theorem inclusionMonic {E X Y : C} {e : E ⟶ X} {f g : X ⟶ Y} (h : Equaliser e f g) : Mono e :=
  ⟨fun a b same => Equalisers.monic h a b same⟩

/-- An equaliser is a coequaliser in the opposite category. -/
theorem equaliserOp {E X Y : C} {e : E ⟶ X} {f g : X ⟶ Y} (h : Equaliser e f g) :
    Coequaliser f.op g.op e.op := by
  refine ⟨congrArg Quiver.Hom.op h.fork, fun S k hk => ?_⟩
  obtain ⟨w, hw, only⟩ := h.mediate S.unop k.unop (congrArg Quiver.Hom.unop hk)
  exact ⟨w.op, congrArg Quiver.Hom.op hw,
    fun w' hw' => congrArg Quiver.Hom.op (only w'.unop (congrArg Quiver.Hom.unop hw'))⟩

/-- A coequaliser in the opposite category is an equaliser. -/
theorem equaliserUnop {E X Y : C} {e : E ⟶ X} {f g : X ⟶ Y} (h : Coequaliser f.op g.op e.op) :
    Equaliser e f g := by
  refine ⟨congrArg Quiver.Hom.unop h.fork, fun S k hk => ?_⟩
  obtain ⟨w, hw, only⟩ := h.mediate (op S) k.op (congrArg Quiver.Hom.op hk)
  exact ⟨w.unop, congrArg Quiver.Hom.unop hw,
    fun w' hw' => congrArg Quiver.Hom.unop (only w'.op (congrArg Quiver.Hom.op hw'))⟩

/-- A cokernel pair is a kernel pair in the opposite category. -/
theorem cokernelPairOp {X Y P : C} {f : X ⟶ Y} {c₁ c₂ : Y ⟶ P} (h : Pushout f f c₁ c₂) :
    Pullback f.op f.op c₁.op c₂.op := by
  refine ⟨congrArg Quiver.Hom.op h.comm, fun T i j hij => ?_⟩
  obtain ⟨w, ⟨h₁, h₂⟩, only⟩ :=
    h.mediate T.unop i.unop j.unop (congrArg Quiver.Hom.unop hij)
  exact ⟨w.op, ⟨congrArg Quiver.Hom.op h₁, congrArg Quiver.Hom.op h₂⟩, fun w' hw' =>
    congrArg Quiver.Hom.op (only w'.unop
      ⟨congrArg Quiver.Hom.unop hw'.1, congrArg Quiver.Hom.unop hw'.2⟩)⟩

/-! ### The middle arrow -/

/-- The arrows from which cat.middle.two-images starts: a kernel pair `r, s` of `f`, a coequaliser
`q` of it, a cokernel pair `c₁, c₂` of `f` and an equaliser `m` of it. -/
structure Data {X Y R Q P I : C} (f : X ⟶ Y) (r s : R ⟶ X) (q : X ⟶ Q) (c₁ c₂ : Y ⟶ P)
    (m : I ⟶ Y) : Prop where
  kernelPair : Pullback f f r s
  quotient : Coequaliser r s q
  cokernelPair : Pushout f f c₁ c₂
  inclusion : Equaliser m c₁ c₂

variable {X Y R Q P I : C} {f : X ⟶ Y} {r s : R ⟶ X} {q : X ⟶ Q} {c₁ c₂ : Y ⟶ P} {m : I ⟶ Y}

/-- Step 1. -/
theorem middleArrow (D : Data f r s q c₁ c₂ m) : ∃! h : Q ⟶ I, f = q ≫ h ≫ m := by
  -- Once from the left.
  obtain ⟨g, hg, _⟩ := D.quotient.mediate Y f D.kernelPair.comm
  have same : g ≫ c₁ = g ≫ c₂ := Coequalisers.cancel D.quotient _ _ (by
    rw [← Category.assoc, ← Category.assoc, hg, D.cokernelPair.comm])
  -- Once from the right.
  obtain ⟨h, hh, _⟩ := D.inclusion.mediate Q g same
  refine ⟨h, by change f = q ≫ h ≫ m; rw [hh, hg], fun h' (hh' : f = q ≫ h' ≫ m) => ?_⟩
  have over : h' ≫ m = h ≫ m := Coequalisers.cancel D.quotient _ _ (by
    rw [← hh', hh, hg])
  exact (inclusionMonic D.inclusion).right_cancellation _ _ over

/-- Step 2. With `q` also `q` followed by an isomorphism is a coequaliser. -/
theorem quotientIso (hq : Coequaliser r s q) (h : Q ⟶ I) (iso : IsIso h) :
    Coequaliser r s (q ≫ h) := by
  obtain ⟨k, hk, kh⟩ := (IsomorphismRules.isIso_iff h).mp iso
  refine ⟨by rw [← Category.assoc, hq.fork, Category.assoc], fun S t ht => ?_⟩
  obtain ⟨w, hw, only⟩ := hq.mediate S t ht
  refine ⟨k ≫ w, ?_, fun w' hw' => ?_⟩
  · change (q ≫ h) ≫ k ≫ w = t
    rw [Category.assoc, ← Category.assoc h, hk, Category.id_comp, hw]
  · have := only (h ≫ w') ((Category.assoc _ _ _).symm.trans hw')
    rw [← this, ← Category.assoc, kh, Category.id_comp]

/-- Step 3. If `f` is a coequaliser followed by an equaliser, the middle arrow is an isomorphism. -/
theorem converse (D : Data f r s q c₁ c₂ m) {h : Q ⟶ I} (hh : f = q ≫ h ≫ m)
    {I' W Z : C} {e' : X ⟶ I'} {m' : I' ⟶ Y} {a b : W ⟶ X} {a' b' : Y ⟶ Z}
    (he' : Coequaliser a b e') (hm' : Equaliser m' a' b') (hf : f = e' ≫ m') : IsIso h := by
  -- On the left.
  have left : Coequaliser r s e' := partB he' (inclusionMonic hm') hf.symm D.kernelPair
  obtain ⟨⟨w, hw, _⟩, isoLeft⟩ := Coequalisers.unique r s q e' D.quotient left
  obtain ⟨w', _, hw₁, hw₂⟩ := isoLeft w hw |>.2
  -- In the opposite category `m'` is a coequaliser and `e'` is monic.
  have monicOp : Mono e'.op := ⟨fun x y hxy => congrArg Quiver.Hom.op
    (Coequalisers.cancel he' x.unop y.unop (congrArg Quiver.Hom.unop hxy))⟩
  have right : Equaliser m' c₁ c₂ := equaliserUnop
    (partB (equaliserOp hm') monicOp (congrArg Quiver.Hom.op hf.symm)
      (cokernelPairOp D.cokernelPair))
  obtain ⟨x, hx, _⟩ := D.inclusion.mediate I' m' right.fork
  obtain ⟨x', hx', _⟩ := right.mediate I m D.inclusion.fork
  have one : x ≫ x' = 𝟙 I' := (inclusionMonic right).right_cancellation _ _ (by
    rw [Category.assoc, hx', hx, Category.id_comp])
  have two : x' ≫ x = 𝟙 I := (inclusionMonic D.inclusion).right_cancellation _ _ (by
    rw [Category.assoc, hx, hx', Category.id_comp])
  -- The composite of the two isomorphisms is the middle arrow.
  have same : h = w ≫ x := (middleArrow D).unique hh (by
    rw [Category.assoc, hx, ← Category.assoc, hw, hf])
  refine (IsomorphismRules.isIso_iff h).mpr ⟨x' ≫ w', ?_, ?_⟩
  · rw [same, Category.assoc, ← Category.assoc x, one, Category.id_comp, hw₁]
  · rw [same, Category.assoc, ← Category.assoc w', hw₂, Category.id_comp, two]

/-- Certifies `cat.middle.two-images.proof`: parts (a) and (b). -/
theorem twoImages (D : Data f r s q c₁ c₂ m) :
    (∃! h : Q ⟶ I, f = q ≫ h ≫ m) ∧
    ∀ h : Q ⟶ I, f = q ≫ h ≫ m →
      (IsIso h ↔ ∃ (I' W Z : C) (e' : X ⟶ I') (m' : I' ⟶ Y) (a b : W ⟶ X) (a' b' : Y ⟶ Z),
        Coequaliser a b e' ∧ Equaliser m' a' b' ∧ f = e' ≫ m') := by
  refine ⟨middleArrow D, fun h hh => ⟨fun iso => ?_, ?_⟩⟩
  · exact ⟨I, R, P, q ≫ h, m, r, s, c₁, c₂, quotientIso D.quotient h iso, D.inclusion,
      hh.trans (Category.assoc _ _ _).symm⟩
  · rintro ⟨I', W, Z, e', m', a, b, a', b', he', hm', hf⟩
    exact converse D hh he' hm' hf

end

end Arche.Lessons.Next.N6Middle.Diagonal
