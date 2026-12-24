import Arche.Lessons.Spectral.Triangles
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCocone
import Mathlib.Algebra.Homology.Localization
import Mathlib.CategoryTheory.Localization.Predicate

/-!
# The calculus of roofs

Steps 1 and 2 construct complexes. Step 3 builds the category of roofs from these two steps alone,
for any class of morphisms that has the two properties, and proves its universal property. Mathlib's
calculus of fractions is not used.
-/

namespace Arche.Lessons.Spectral.Roofs
open CategoryTheory Category Limits CochainComplex CochainComplex.HomComplex HomologicalComplex
open Triangles

universe v u v' u'
variable {A : Type u} [Category.{v} A] [Abelian A]

section Cocone
variable {X Y : CochainComplex A ℤ} (φ : X ⟶ Y)

lemma ext_cocone {T : A} {n m : ℤ} (hm : n + (-1) = m) {a b : T ⟶ (mappingCocone φ).X n}
    (h₁ : a ≫ (mappingCocone.fst φ).f n = b ≫ (mappingCocone.fst φ).f n)
    (h₂ : a ≫ (mappingCocone.snd φ).v n m hm = b ≫ (mappingCocone.snd φ).v n m hm) : a = b := by
  rw [← comp_id a, ← comp_id b, ← mappingCocone.id_X φ n m hm]
  simp only [Preadditive.comp_add, reassoc_of% h₁, reassoc_of% h₂]

/-- In the complex with the terms `X^n ⊕ Y^{n-1}` the last coordinate `h` satisfies
`dh + hd = -φ`. -/
lemma δ_snd : δ (-1) 0 (mappingCocone.snd φ) = -Cochain.ofHom (mappingCocone.fst φ ≫ φ) := by
  have e : mappingCocone.snd φ =
      mappingCocone.descCochain φ (0 : Cochain X Y (-1)) (Cochain.ofHom (𝟙 Y)) (neg_add_cancel 1) := by
    ext p q hpq
    rw [← cancel_epi (𝟙 _), ← mappingCocone.id_X φ p q hpq]
    simp only [Preadditive.add_comp, assoc, mappingCocone.inl_v_snd_v,
      mappingCocone.inr_v_snd_v, mappingCocone.inl_v_descCochain_v,
      mappingCocone.inr_v_descCochain_v (m := -1) _ _ _ _ q p (by lia) q (by lia)]
    simp
  rw [e, mappingCocone.δ_descCochain _ _ _ _ 1 (by lia)]
  simp

/-- The cocone of a quasi-isomorphism has no cohomology. -/
lemma cocone_acyclic (h : QuasiIso φ) (n : ℤ) : IsZero ((mappingCocone φ).homology n) :=
  ((quasiIso_iff_cone φ).1 h (n - 1)).of_iso
    (((homologyFunctor A (ComplexShape.up ℤ) 0).shiftIso (-1) n (n - 1) (by lia)).app
      (mappingCone φ))

end Cocone

/-! ### Step 1 -/

section Ore
variable {X Y Y' : CochainComplex A ℤ} (f : X ⟶ Y) (s : Y' ⟶ Y)

/-- The complex `X'` with the terms `X^n ⊕ Y'^n ⊕ Y^{n-1}`. -/
noncomputable abbrev X' : CochainComplex A ℤ := mappingCocone (biprod.desc (-f) s)

/-- `t (x, y', y) = x`. -/
noncomputable def t : X' f s ⟶ X := mappingCocone.fst _ ≫ biprod.fst

/-- `f' (x, y', y) = y'`. -/
noncomputable def f' : X' f s ⟶ Y' := mappingCocone.fst _ ≫ biprod.snd

/-- `h (x, y', y) = y`. -/
noncomputable def h : Cochain (X' f s) Y (-1) := mappingCocone.snd _

lemma ext_X' {T : A} {n m : ℤ} (hm : n + (-1) = m) {a b : T ⟶ (X' f s).X n}
    (h₁ : a ≫ (t f s).f n = b ≫ (t f s).f n) (h₂ : a ≫ (f' f s).f n = b ≫ (f' f s).f n)
    (h₃ : a ≫ (h f s).v n m hm = b ≫ (h f s).v n m hm) : a = b := by
  refine ext_cocone _ hm ?_ h₃
  have e : (biprod.fst : X ⊞ Y' ⟶ X).f n ≫ (biprod.inl : X ⟶ X ⊞ Y').f n +
      (biprod.snd : X ⊞ Y' ⟶ Y').f n ≫ (biprod.inr : Y' ⟶ X ⊞ Y').f n = 𝟙 _ := by
    rw [← comp_f, ← comp_f, ← add_f_apply, biprod.total, id_f]
  simp only [t, f', comp_f, ← assoc] at h₁ h₂
  rw [← comp_id (a ≫ _), ← comp_id (b ≫ _), ← e, Preadditive.comp_add, Preadditive.comp_add,
    ← assoc, ← assoc, ← assoc, ← assoc, h₁, h₂]

/-- `(dh + hd)(x, y', y) = f x - s y'`. -/
lemma δ_h : δ (-1) 0 (h f s) = Cochain.ofHom (t f s ≫ f) - Cochain.ofHom (f' f s ≫ s) := by
  rw [h, δ_snd, ← Cochain.ofHom_sub, ← Cochain.ofHom_neg]
  congr 1
  have e : biprod.desc (-f) s = -(biprod.fst ≫ f) + biprod.snd ≫ s :=
    biprod.hom_ext' _ _ (by simp) (by simp)
  have e' := congr(mappingCocone.fst (biprod.desc (-f) s) ≫ $e)
  rw [e', t, f', Preadditive.comp_add, Preadditive.comp_neg, assoc, assoc, neg_add, neg_neg,
    sub_eq_add_neg]

/-- `ft` and `sf'` are homotopic. -/
noncomputable def square : Homotopy (t f s ≫ f) (f' f s ≫ s) :=
  (Cochain.equivHomotopy _ _).symm ⟨h f s, by rw [δ_h, sub_add_cancel]⟩

/-- The kernel of `t`: the pairs `(y', y)`, which form the cone of `s` shifted back. -/
noncomputable def ker : mappingCocone s ⟶ X' f s :=
  mappingCocone.lift _ (mappingCocone.fst s ≫ biprod.inr) (mappingCocone.snd s) (by
    rw [δ_snd]; simp)

lemma ker_t : ker f s ≫ t f s = 0 := by simp [ker, t]

lemma ker_f' : ker f s ≫ f' f s = mappingCocone.fst s := by simp [ker, f']

lemma ker_h {n m : ℤ} (hm : n + (-1) = m) :
    (ker f s).f n ≫ (h f s).v n m hm = (mappingCocone.snd s).v n m hm := by simp [ker, h]

lemma t_exact : (ShortComplex.mk _ _ (ker_t f s)).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n => ?_
  have z : (ker f s).f n ≫ (t f s).f n = 0 := by rw [← comp_f, ker_t]; rfl
  have a : (ker f s).f n ≫ (f' f s).f n = (mappingCocone.fst s).f n := by rw [← comp_f, ker_f']
  have b := ker_h f s (show n + (-1) = n + (-1) from rfl)
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · rw [ShortComplex.exact_iff_exact_up_to_refinements]
    intro T w (hw : w ≫ (t f s).f n = 0)
    refine ⟨T, 𝟙 T, inferInstance, (w ≫ (f' f s).f n) ≫ (mappingCocone.inl s).v n n (add_zero n) +
      (w ≫ (h f s).v n (n + (-1)) rfl) ≫ (mappingCocone.inr s).val.v (n + (-1)) n (by lia), ?_⟩
    change 𝟙 T ≫ w = _ ≫ (ker f s).f n
    refine ext_X' f s (rfl : n + (-1) = n + (-1)) ?_ ?_ ?_
    · rw [assoc, assoc, z, id_comp, hw, comp_zero]
    · rw [assoc, assoc, a]; simp
    · rw [assoc, assoc, b]; simp
  · refine Preadditive.mono_of_cancel_zero _ fun {T} w (hw : w ≫ (ker f s).f n = 0) => ?_
    refine ext_cocone s (rfl : n + (-1) = n + (-1)) ?_ ?_
    · rw [← a, reassoc_of% hw]; simp
    · rw [← b, reassoc_of% hw]; simp
  · have : ((biprod.inl : X ⟶ X ⊞ Y').f n ≫ (mappingCocone.inl _).v n n (add_zero n)) ≫
        (t f s).f n = 𝟙 _ := by
      rw [assoc, t, comp_f, mappingCocone.inl_v_fst_f_assoc, ← comp_f, biprod.inl_fst, id_f]
    exact epi_of_epi_fac this

/-- `t` is a quasi-isomorphism, because its kernel has no cohomology. -/
lemma quasiIso_t (hs : QuasiIso s) : QuasiIso (t f s) :=
  quasiIso_of_kernel (t_exact f s) (cocone_acyclic s hs)

end Ore

/-! ### Step 2 -/

/-- If `sf` is homotopic to zero, so is `ft` for a quasi-isomorphism `t`. -/
lemma cancel {X Y Y' : CochainComplex A ℤ} (f : X ⟶ Y) (s : Y ⟶ Y') (hs : QuasiIso s)
    (H : Homotopy (f ≫ s) 0) : ∃ (X₁ : CochainComplex A ℤ) (t : X₁ ⟶ X), QuasiIso t ∧
      Nonempty (Homotopy (t ≫ f) 0) := by
  obtain ⟨z, hz⟩ := Cochain.equivHomotopy _ _ H
  rw [Cochain.ofHom_zero, add_zero] at hz
  -- `g x = (f x, -h x)` with values in `W = C(s)[-1]`
  let g : X ⟶ mappingCocone s := mappingCocone.lift s f (-z) (by rw [δ_neg, hz, neg_add_cancel])
  have hg : g ≫ mappingCocone.fst s = f := mappingCocone.lift_fst _ _ _ _
  let O : CochainComplex A ℤ := (HasZeroObject.zero' (CochainComplex A ℤ)).zero
  have h0 : QuasiIso (0 : O ⟶ mappingCocone s) := by
    refine ⟨fun n => (quasiIsoAt_iff_isIso_homologyMap _ _).2 ?_⟩
    have z0 : IsZero (O.homology n) :=
      (homologyFunctor A (ComplexShape.up ℤ) n).map_isZero (isZero_zero _)
    exact ⟨0, z0.eq_of_src _ _, (cocone_acyclic s hs n).eq_of_src _ _⟩
  refine ⟨_, t g 0, quasiIso_t g 0 h0, ⟨?_⟩⟩
  have e := (square g (0 : O ⟶ mappingCocone s)).compRight (mappingCocone.fst s)
  exact (Homotopy.ofEq (by rw [assoc, hg])).trans (e.trans (Homotopy.ofEq (by simp)))

/-! ### Step 3: the category of roofs -/

section Fractions
variable {K : Type u'} [Category.{v'} K]

/-- What Step 3 uses of the quasi-isomorphisms: Steps 1 and 2, and that they are closed under
composition and under the removal of a factor. -/
structure Ore (W : MorphismProperty K) : Prop where
  one : ∀ X, W (𝟙 X)
  comp : ∀ {X Y Z} (f : X ⟶ Y) (g : Y ⟶ Z), W f → W g → W (f ≫ g)
  left : ∀ {X Y Z} (f : X ⟶ Y) (g : Y ⟶ Z), W g → W (f ≫ g) → W f
  square : ∀ {X Y Y'} (f : X ⟶ Y) (s : Y' ⟶ Y), W s →
    ∃ (X' : K) (t : X' ⟶ X) (f' : X' ⟶ Y'), W t ∧ t ≫ f = f' ≫ s
  cancel : ∀ {X Y Y'} (f g : X ⟶ Y) (s : Y ⟶ Y'), W s → f ≫ s = g ≫ s →
    ∃ (X' : K) (t : X' ⟶ X), W t ∧ t ≫ f = t ≫ g

variable (W : MorphismProperty K)

/-- A roof `X ← Z → Y`. -/
structure Roof (X Y : K) where
  {Z : K}
  s : Z ⟶ X
  f : Z ⟶ Y
  hs : W s

variable {W}

/-- Two roofs are equal if a third one lies over both. -/
def Roof.Rel {X Y : K} (a b : Roof W X Y) : Prop :=
  ∃ (T : K) (u : T ⟶ a.Z) (v : T ⟶ b.Z), u ≫ a.s = v ≫ b.s ∧ W (u ≫ a.s) ∧ u ≫ a.f = v ≫ b.f

/-- `c` is a composition of `a` and `b`: it is built from some square over `a.f` and `b.s`. -/
def IsComp {X Y Z : K} (a : Roof W X Y) (b : Roof W Y Z) (c : Roof W X Z) : Prop :=
  ∃ (u : c.Z ⟶ a.Z) (v : c.Z ⟶ b.Z), W u ∧ u ≫ a.f = v ≫ b.s ∧ c.s = u ≫ a.s ∧ c.f = v ≫ b.f

variable (hW : Ore W)
include hW

omit hW in
lemma rel_refl {X Y : K} (a : Roof W X Y) : a.Rel a :=
  ⟨a.Z, 𝟙 _, 𝟙 _, rfl, by rw [id_comp]; exact a.hs, rfl⟩

omit hW in
lemma rel_symm {X Y : K} {a b : Roof W X Y} : a.Rel b → b.Rel a := by
  rintro ⟨T, u, v, h₁, h₂, h₃⟩
  exact ⟨T, v, u, h₁.symm, h₁ ▸ h₂, h₃.symm⟩

lemma rel_trans {X Y : K} {a b c : Roof W X Y} : a.Rel b → b.Rel c → a.Rel c := by
  rintro ⟨T, u, v, h₁, h₂, h₃⟩ ⟨T', u', v', h₁', h₂', h₃'⟩
  obtain ⟨P, p, p', hp, e⟩ := hW.square v u' (hW.left _ _ b.hs h₂')
  refine ⟨P, p ≫ u, p' ≫ v', ?_, ?_, ?_⟩
  · rw [assoc, assoc, h₁, ← h₁', reassoc_of% e]
  · rw [assoc]; exact hW.comp _ _ hp h₂
  · rw [assoc, assoc, h₃, ← h₃', reassoc_of% e]

omit hW in
/-- A roof over `a` is equal to `a`. -/
lemma rel_over {X Y : K} (a : Roof W X Y) {T : K} (u : T ⟶ a.Z) (h : W (u ≫ a.s)) :
    Roof.Rel ⟨u ≫ a.s, u ≫ a.f, h⟩ a :=
  ⟨T, 𝟙 _, u, id_comp _, by rw [id_comp]; exact h, id_comp _⟩

lemma exists_comp {X Y Z : K} (a : Roof W X Y) (b : Roof W Y Z) : ∃ c, IsComp a b c := by
  obtain ⟨T, u, v, hu, e⟩ := hW.square a.f b.s b.hs
  exact ⟨⟨u ≫ a.s, v ≫ b.f, hW.comp _ _ hu a.hs⟩, u, v, hu, e, rfl, rfl⟩

/-- Two compositions of the same roofs are equal. -/
lemma comp_unique {X Y Z : K} {a : Roof W X Y} {b : Roof W Y Z} {c d : Roof W X Z}
    (hc : IsComp a b c) (hd : IsComp a b d) : c.Rel d := by
  obtain ⟨u, v, hu, e, e₁, e₂⟩ := hc
  obtain ⟨u', v', hu', e', e₁', e₂'⟩ := hd
  obtain ⟨P, p, p', hp, q⟩ := hW.square u u' hu'
  obtain ⟨P', r, hr, q'⟩ := hW.cancel (p ≫ v) (p' ≫ v') b.s b.hs (by
    rw [assoc, assoc, ← e, ← e', reassoc_of% q])
  refine ⟨P', r ≫ p, r ≫ p', ?_, ?_, ?_⟩
  · rw [e₁, e₁', assoc, assoc, reassoc_of% q]
  · exact hW.comp _ _ (hW.comp _ _ hr hp) c.hs
  · rw [e₂, e₂', assoc, assoc, reassoc_of% q']

/-- The composition respects the equality of roofs. -/
lemma comp_rel {X Y Z : K} {a a' : Roof W X Y} {b b' : Roof W Y Z} {c c' : Roof W X Z}
    (ha : a.Rel a') (hb : b.Rel b') (hc : IsComp a b c) (hc' : IsComp a' b' c') : c.Rel c' := by
  obtain ⟨T, u, v, h₁, h₂, h₃⟩ := ha
  obtain ⟨T', u', v', h₁', h₂', h₃'⟩ := hb
  -- a composition of the two common refinements is a composition of both pairs
  obtain ⟨d, x, y, hx, e, e₁, e₂⟩ := exists_comp hW ⟨u ≫ a.s, u ≫ a.f, h₂⟩ ⟨u' ≫ b.s, u' ≫ b.f, h₂'⟩
  dsimp at x y e e₁ e₂
  refine rel_trans hW (comp_unique hW hc (d := d) ?_) (comp_unique hW (c := d) ?_ hc')
  · exact ⟨x ≫ u, y ≫ u', hW.comp _ _ hx (hW.left _ _ a.hs h₂), by simpa using e, by simpa using e₁,
      by simpa using e₂⟩
  · exact ⟨x ≫ v, y ≫ v', hW.comp _ _ hx (hW.left _ _ a'.hs (h₁ ▸ h₂)),
      by rw [assoc, assoc, ← h₃, ← h₁']; exact e, by rw [assoc, ← h₁]; exact e₁,
      by rw [assoc, ← h₃']; exact e₂⟩

omit hW in
/-- The objects of the category of roofs are those of `K`. -/
structure Frac (_ : Ore W) where
  of : K

/-- The equality of roofs. -/
def setoid (X Y : K) : Setoid (Roof W X Y) :=
  ⟨Roof.Rel, rel_refl, rel_symm, rel_trans hW⟩

/-- The morphisms of the category of roofs. -/
abbrev FracHom (X Y : K) := Quotient (setoid hW X Y)

/-- The class of a roof. -/
abbrev mk {X Y : K} (a : Roof W X Y) : FracHom hW X Y := Quotient.mk (setoid hW X Y) a

lemma mk_eq {X Y : K} (a b : Roof W X Y) : mk hW a = mk hW b ↔ a.Rel b := Quotient.eq

/-- The composition of classes of roofs. -/
noncomputable def fcomp {X Y Z : K} : FracHom hW X Y → FracHom hW Y Z → FracHom hW X Z :=
  Quotient.map₂ (fun a b => (exists_comp hW a b).choose) fun a a' ha b b' hb =>
    comp_rel hW ha hb (exists_comp hW a b).choose_spec (exists_comp hW a' b').choose_spec

lemma fcomp_eq {X Y Z : K} {a : Roof W X Y} {b : Roof W Y Z} {c : Roof W X Z} (h : IsComp a b c) :
    fcomp hW (mk hW a) (mk hW b) = mk hW c :=
  Quotient.sound (comp_unique hW (exists_comp hW a b).choose_spec h)

/-- The roof `X = X → Y`. -/
def ofHom {X Y : K} (f : X ⟶ Y) : Roof W X Y := ⟨𝟙 X, f, hW.one X⟩

/-- The roof `X ← Z = Z`. -/
def ofInv {X Z : K} (s : Z ⟶ X) (hs : W s) : Roof W X Z := ⟨s, 𝟙 Z, hs⟩

noncomputable instance : Category (Frac hW) where
  Hom X Y := FracHom hW X.of Y.of
  id X := mk hW (ofHom hW (𝟙 X.of))
  comp := fcomp hW
  id_comp f := by
    induction f using Quotient.inductionOn with | _ a
    exact fcomp_eq hW ⟨a.s, 𝟙 _, a.hs, by simp [ofHom], by simp [ofHom], by simp⟩
  comp_id f := by
    induction f using Quotient.inductionOn with | _ a
    exact fcomp_eq hW ⟨𝟙 _, a.f, hW.one _, by simp [ofHom], by simp, by simp [ofHom]⟩
  assoc f g h := by
    induction f using Quotient.inductionOn with | _ a
    induction g using Quotient.inductionOn with | _ b
    induction h using Quotient.inductionOn with | _ c
    obtain ⟨e, x, y, hx, h₁, h₂, h₃⟩ := exists_comp hW b c
    obtain ⟨d, u, v, hu, k₁, k₂, k₃⟩ := exists_comp hW a e
    have ab : IsComp a b ⟨u ≫ a.s, (v ≫ x) ≫ b.f, hW.comp _ _ hu a.hs⟩ :=
      ⟨u, v ≫ x, hu, (k₁.trans (congrArg (v ≫ ·) h₂)).trans (assoc _ _ _).symm, rfl, rfl⟩
    refine (congrArg (fcomp hW · (mk hW c)) (fcomp_eq hW ab)).trans ?_
    refine Eq.trans ?_ (congrArg (fcomp hW (mk hW a)) (fcomp_eq hW ⟨x, y, hx, h₁, h₂, h₃⟩)).symm
    rw [fcomp_eq hW ⟨u, v, hu, k₁, k₂, k₃⟩]
    refine fcomp_eq hW ⟨𝟙 _, v ≫ y, hW.one _, ?_, ?_, ?_⟩
    · change 𝟙 _ ≫ (v ≫ x) ≫ b.f = (v ≫ y) ≫ c.s
      rw [id_comp, assoc, assoc, h₁]
    · exact k₂.trans (id_comp _).symm
    · rw [k₃, h₃, assoc]

/-- The functor `K → D` that sends `f` to the roof `f · 1⁻¹`. -/
@[simps]
noncomputable def P : K ⥤ Frac hW where
  obj X := ⟨X⟩
  map f := mk hW (ofHom hW f)
  map_id _ := rfl
  map_comp {X _ _} f _ :=
    (fcomp_eq hW ⟨𝟙 X, f, hW.one _, (id_comp _).trans (comp_id _).symm, (id_comp _).symm, rfl⟩).symm

/-- `s⁻¹ s = 1` and `s s⁻¹ = 1`. -/
noncomputable def invIso {X Z : K} (s : Z ⟶ X) (hs : W s) : (P hW).obj Z ≅ (P hW).obj X where
  hom := (P hW).map s
  inv := mk hW (ofInv s hs)
  hom_inv_id := fcomp_eq hW ⟨𝟙 Z, 𝟙 Z, hW.one _, rfl, (id_comp _).symm, (id_comp _).symm⟩
  inv_hom_id := (fcomp_eq hW (c := ⟨s, s, hs⟩)
    ⟨𝟙 Z, 𝟙 Z, hW.one _, rfl, (id_comp _).symm, (id_comp _).symm⟩).trans <| (mk_eq hW _ _).2
      ⟨Z, 𝟙 Z, s, (id_comp _).trans (comp_id _).symm, by rw [id_comp]; exact hs,
        (id_comp _).trans (comp_id _).symm⟩

lemma P_inverts : W.IsInvertedBy (P hW) := fun _ _ s hs => (invIso hW s hs).isIso_hom

/-- The class of a roof as a morphism of the category. -/
noncomputable def cls {X Y : K} (a : Roof W X Y) : (P hW).obj X ⟶ (P hW).obj Y := mk hW a

/-- The class of a roof is `f s⁻¹`. -/
lemma mk_fac {X Y : K} (a : Roof W X Y) : (P hW).map a.s ≫ cls hW a = (P hW).map a.f := by
  have e : (invIso hW a.s a.hs).inv ≫ (P hW).map a.f = cls hW a :=
    fcomp_eq hW (a := ofInv a.s a.hs) (b := ofHom hW a.f) (c := a)
      ⟨𝟙 _, 𝟙 _, hW.one _, rfl, (id_comp _).symm, (id_comp _).symm⟩
  rw [← e]
  exact (invIso hW a.s a.hs).hom_inv_id_assoc _

variable {E : Type*} [Category* E]

omit hW in
/-- If three roofs belong together, their images under a functor that inverts `W` compose. -/
lemma image_comp (F : K ⥤ E) (hF : W.IsInvertedBy F) {X Y Z : K} {a : Roof W X Y} {b : Roof W Y Z}
    {c : Roof W X Z} (h : IsComp a b c) :
    let := hF _ a.hs; let := hF _ b.hs; let := hF _ c.hs
    inv (F.map c.s) ≫ F.map c.f = (inv (F.map a.s) ≫ F.map a.f) ≫ inv (F.map b.s) ≫ F.map b.f := by
  obtain ⟨u, v, hu, e, e₁, e₂⟩ := h
  let := hF _ a.hs; let := hF _ b.hs; let := hF _ c.hs
  have q := congrArg F.map e
  rw [F.map_comp, F.map_comp] at q
  rw [IsIso.inv_comp_eq, e₁, e₂, F.map_comp, F.map_comp, assoc, assoc, IsIso.hom_inv_id_assoc,
    reassoc_of% q, IsIso.hom_inv_id_assoc]

/-- The functor on roofs that `F` induces, `f s⁻¹ ↦ F(f) F(s)⁻¹`. -/
noncomputable def lift (F : K ⥤ E) (hF : W.IsInvertedBy F) : Frac hW ⥤ E where
  obj X := F.obj X.of
  map {X Y} := Quotient.lift (fun a : Roof W X.of Y.of =>
      letI := hF _ a.hs; inv (F.map a.s) ≫ F.map a.f) (by
    rintro a b ⟨T, u, v, h₁, h₂, h₃⟩
    let := hF _ a.hs; let := hF _ b.hs; let := hF _ h₂
    change inv (F.map a.s) ≫ F.map a.f = inv (F.map b.s) ≫ F.map b.f
    have : IsIso (F.map u) := hF _ (hW.left _ _ a.hs h₂)
    rw [IsIso.inv_comp_eq, ← cancel_epi (F.map u), ← F.map_comp, h₃, ← F.map_comp_assoc, h₁, F.map_comp, F.map_comp, assoc,
      IsIso.hom_inv_id_assoc])
  map_id X := by
    let := hF _ (hW.one X.of)
    change inv (F.map (𝟙 _)) ≫ F.map (𝟙 _) = _
    exact IsIso.inv_hom_id _
  map_comp f g := by
    induction f using Quotient.inductionOn with | _ a
    induction g using Quotient.inductionOn with | _ b
    exact image_comp F hF (exists_comp hW a b).choose_spec

lemma lift_fac (F : K ⥤ E) (hF : W.IsInvertedBy F) : P hW ⋙ lift hW F hF = F := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun X Y f => ?_
  let := hF _ (hW.one X)
  have k : inv (F.map (𝟙 X)) ≫ F.map f = F.map f := by
    rw [IsIso.inv_comp_eq, F.map_id, id_comp]
  exact k.trans ((id_comp _).trans (comp_id (F.map f))).symm

lemma lift_unique (F G : Frac hW ⥤ E) (h : P hW ⋙ F = P hW ⋙ G) : F = G := by
  have ho (X : Frac hW) : F.obj X = G.obj X := congrArg (fun H : K ⥤ E => H.obj X.of) h
  refine CategoryTheory.Functor.ext ho fun X Y f => ?_
  induction f using Quotient.inductionOn with | _ a
  have := P_inverts hW _ a.hs
  have : IsIso (F.map ((P hW).map a.s)) := inferInstance
  have k {U V : K} (x : U ⟶ V) := Functor.congr_hom h x
  dsimp only [Functor.comp_map] at k
  have m := mk_fac hW a
  have m₁ := congrArg F.map m
  have m₂ := congrArg G.map m
  rw [F.map_comp] at m₁
  rw [G.map_comp] at m₂
  change F.map (cls hW (X := X.of) (Y := Y.of) a) =
    eqToHom (ho _) ≫ G.map (cls hW a) ≫ eqToHom (ho _).symm
  refine (cancel_epi (F.map ((P hW).map a.s))).1 (m₁.trans ?_)
  rw [k, k, ← m₂]
  simp

/-- The universal property: every functor that inverts `W` factors in exactly one way. -/
theorem universal (F : K ⥤ E) (hF : W.IsInvertedBy F) : ∃! G : Frac hW ⥤ E, P hW ⋙ G = F :=
  ⟨lift hW F hF, lift_fac hW F hF, fun _ hG => lift_unique hW _ _ (hG.trans (lift_fac hW F hF).symm)⟩

lemma isLocalization : (P hW).IsLocalization W := by
  have (E : Type _) [Category E] : Localization.StrictUniversalPropertyFixedTarget (P hW) W E :=
    ⟨P_inverts hW, lift hW, lift_fac hW, lift_unique hW⟩
  exact Functor.IsLocalization.mk' _ _ (this _) (this _)

/-- In any category `D` with the universal property the morphisms are the roofs, two roofs are
equal there if and only if a third one lies over both. -/
theorem describe {D : Type*} [Category* D] (L : K ⥤ D) [L.IsLocalization W] :
    (∀ {X Y : K} (φ : L.obj X ⟶ L.obj Y), ∃ a : Roof W X Y, L.map a.s ≫ φ = L.map a.f) ∧
    (∀ {X Y : K} (a b : Roof W X Y) (φ : L.obj X ⟶ L.obj Y), L.map a.s ≫ φ = L.map a.f →
      (L.map b.s ≫ φ = L.map b.f ↔ a.Rel b)) := by
  have := isLocalization hW
  let e := Localization.uniq (P hW) L W
  let i : P hW ⋙ e.functor ≅ L := Localization.compUniqFunctor (P hW) L W
  -- `Φ` compares the morphisms of the two categories
  let Φ {X Y : K} (ψ : (P hW).obj X ⟶ (P hW).obj Y) : L.obj X ⟶ L.obj Y :=
    i.inv.app X ≫ e.functor.map ψ ≫ i.hom.app Y
  have inj {X Y : K} {ψ ψ' : (P hW).obj X ⟶ (P hW).obj Y} (h : Φ ψ = Φ ψ') : ψ = ψ' := by
    apply e.functor.map_injective
    exact (cancel_mono (i.hom.app Y)).1 ((cancel_epi (i.inv.app X)).1 h)
  have surj {X Y : K} (φ : L.obj X ⟶ L.obj Y) : ∃ ψ, Φ ψ = φ := by
    obtain ⟨ψ, hψ⟩ := e.functor.map_surjective (i.hom.app X ≫ φ ≫ i.inv.app Y)
    exact ⟨ψ, by simp only [Φ, hψ]; simp⟩
  have comp {X Y Z : K} (f : X ⟶ Y) (ψ : (P hW).obj Y ⟶ (P hW).obj Z) :
      L.map f ≫ Φ ψ = Φ ((P hW).map f ≫ ψ) := by
    have := i.inv.naturality f
    simp only [Φ, e.functor.map_comp, assoc]
    rw [← reassoc_of% this]
  have ofMap {X Y : K} (f : X ⟶ Y) : Φ ((P hW).map f) = L.map f := by
    have := i.hom.naturality f
    change i.inv.app X ≫ (P hW ⋙ e.functor).map f ≫ i.hom.app Y = _
    rw [this, Iso.inv_hom_id_app_assoc]
  have key {X Y : K} (a : Roof W X Y) (ψ : (P hW).obj X ⟶ (P hW).obj Y) :
      L.map a.s ≫ Φ ψ = L.map a.f ↔ ψ = cls hW a := by
    rw [comp, ← ofMap]
    constructor
    · intro h
      have := P_inverts hW _ a.hs
      exact (cancel_epi ((P hW).map a.s)).1 ((inj h).trans (mk_fac hW a).symm)
    · rintro rfl
      exact congrArg Φ (mk_fac hW a)
  constructor
  · intro X Y φ
    obtain ⟨ψ, rfl⟩ := surj φ
    obtain ⟨a, ha⟩ := Quotient.exists_rep ψ
    exact ⟨a, (key a ψ).2 ha.symm⟩
  · intro X Y a b φ h
    obtain ⟨ψ, rfl⟩ := surj φ
    rw [key] at h ⊢
    rw [h]
    exact mk_eq hW a b

end Fractions

/-- Steps 1 and 2 say that the quasi-isomorphisms of `K(A)` can be exchanged with morphisms. -/
theorem quasiIso_ore : Ore (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)) where
  one X := MorphismProperty.id_mem _ X
  comp f g hf hg := MorphismProperty.comp_mem _ f g hf hg
  left f g hg h n := by
    have := hg n
    have := h n
    rw [Functor.map_comp] at this
    exact IsIso.of_isIso_comp_right _ ((HomotopyCategory.homologyFunctor _ _ n).map g)
  square {X Y Y'} f s hs := by
    obtain ⟨X, rfl⟩ := HomotopyCategory.quotient_obj_surjective X
    obtain ⟨Y, rfl⟩ := HomotopyCategory.quotient_obj_surjective Y
    obtain ⟨Y', rfl⟩ := HomotopyCategory.quotient_obj_surjective Y'
    obtain ⟨f, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective f
    obtain ⟨s, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective s
    rw [HomotopyCategory.quotient_map_mem_quasiIso_iff] at hs
    refine ⟨_, (HomotopyCategory.quotient _ _).map (t f s), (HomotopyCategory.quotient _ _).map (f' f s),
      ?_, ?_⟩
    · rw [HomotopyCategory.quotient_map_mem_quasiIso_iff]; exact quasiIso_t f s hs
    · rw [← Functor.map_comp, ← Functor.map_comp]
      exact HomotopyCategory.eq_of_homotopy _ _ (square f s)
  cancel {X Y Y'} f g s hs h := by
    obtain ⟨X, rfl⟩ := HomotopyCategory.quotient_obj_surjective X
    obtain ⟨Y, rfl⟩ := HomotopyCategory.quotient_obj_surjective Y
    obtain ⟨Y', rfl⟩ := HomotopyCategory.quotient_obj_surjective Y'
    obtain ⟨f, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective f
    obtain ⟨g, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective g
    obtain ⟨s, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective s
    rw [HomotopyCategory.quotient_map_mem_quasiIso_iff] at hs
    rw [← Functor.map_comp, ← Functor.map_comp] at h
    have H : Homotopy ((f - g) ≫ s) 0 := (Homotopy.ofEq (Preadditive.sub_comp _ _ _)).trans
      (Homotopy.equivSubZero (HomotopyCategory.homotopyOfEq _ _ h))
    obtain ⟨X₁, t, ht, ⟨H'⟩⟩ := cancel (f - g) s hs H
    refine ⟨_, (HomotopyCategory.quotient _ _).map t, ?_, ?_⟩
    · rw [HomotopyCategory.quotient_map_mem_quasiIso_iff]; exact ht
    · rw [← Functor.map_comp, ← Functor.map_comp]
      refine HomotopyCategory.eq_of_homotopy _ _ (Homotopy.equivSubZero.symm ?_)
      exact (Homotopy.ofEq (Preadditive.comp_sub _ _ _).symm).trans H'

/-- `cat.derived.roofs.proof`. In (c) the category `D` is any one that has the universal property of
the derived category with respect to `L : K(A) ⥤ D`; the category of roofs built above is one. -/
theorem roofs :
    -- (a)
    (∀ {X Y Y' : CochainComplex A ℤ} (f : X ⟶ Y) (s : Y' ⟶ Y), QuasiIso s →
      ∃ (X' : CochainComplex A ℤ) (t : X' ⟶ X) (f' : X' ⟶ Y'), QuasiIso t ∧
        Nonempty (Homotopy (t ≫ f) (f' ≫ s))) ∧
    -- (b)
    (∀ {X Y Y' : CochainComplex A ℤ} (f : X ⟶ Y) (s : Y ⟶ Y'), QuasiIso s →
      Nonempty (Homotopy (f ≫ s) 0) → ∃ (X' : CochainComplex A ℤ) (t : X' ⟶ X), QuasiIso t ∧
        Nonempty (Homotopy (t ≫ f) 0)) ∧
    -- (c)
    (P (quasiIso_ore (A := A))).IsLocalization (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)) ∧
    ∀ {D : Type*} [Category* D] (L : HomotopyCategory A (ComplexShape.up ℤ) ⥤ D)
      [L.IsLocalization (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))],
      -- every morphism is a roof
      (∀ {X Y : CochainComplex A ℤ}
        (φ : L.obj ((HomotopyCategory.quotient _ _).obj X) ⟶
          L.obj ((HomotopyCategory.quotient _ _).obj Y)),
        ∃ (Z : CochainComplex A ℤ) (s : Z ⟶ X) (f : Z ⟶ Y), QuasiIso s ∧
          L.map ((HomotopyCategory.quotient _ _).map s) ≫ φ =
            L.map ((HomotopyCategory.quotient _ _).map f)) ∧
      -- the composition of two roofs is a roof, built from the square of (a)
      (∀ {X X' Y Y' Z : CochainComplex A ℤ} (s : X' ⟶ X) (f : X' ⟶ Y) (t : Y' ⟶ Y) (g : Y' ⟶ Z),
        QuasiIso s → QuasiIso t → ∃ (T : CochainComplex A ℤ) (t' : T ⟶ X') (f' : T ⟶ Y'),
          QuasiIso (t' ≫ s) ∧ Nonempty (Homotopy (t' ≫ f) (f' ≫ t)) ∧
          ∀ φ ψ, L.map ((HomotopyCategory.quotient _ _).map s) ≫ φ =
              L.map ((HomotopyCategory.quotient _ _).map f) →
            L.map ((HomotopyCategory.quotient _ _).map t) ≫ ψ =
              L.map ((HomotopyCategory.quotient _ _).map g) →
            L.map ((HomotopyCategory.quotient _ _).map (t' ≫ s)) ≫ φ ≫ ψ =
              L.map ((HomotopyCategory.quotient _ _).map (f' ≫ g))) ∧
      -- `f` becomes zero
      (∀ {X Y : CochainComplex A ℤ} (f : X ⟶ Y),
        L.map ((HomotopyCategory.quotient _ _).map f) =
          L.map ((HomotopyCategory.quotient _ _).map 0) ↔
        ∃ (T : CochainComplex A ℤ) (t : T ⟶ X), QuasiIso t ∧ Nonempty (Homotopy (t ≫ f) 0)) := by
  have ore {X Y Y' : CochainComplex A ℤ} (f : X ⟶ Y) (s : Y' ⟶ Y) (hs : QuasiIso s) :
      ∃ (X' : CochainComplex A ℤ) (t : X' ⟶ X) (f' : X' ⟶ Y'), QuasiIso t ∧
        Nonempty (Homotopy (t ≫ f) (f' ≫ s)) :=
    ⟨_, t f s, f' f s, quasiIso_t f s hs, ⟨square f s⟩⟩
  refine ⟨ore, fun f s hs ⟨H⟩ => cancel f s hs H, isLocalization _, fun {D} _ L _ => ⟨?_, ?_, ?_⟩⟩
  · intro X Y φ
    obtain ⟨⟨s, f, hs⟩, e⟩ := (describe quasiIso_ore L).1 φ
    rename_i Z
    obtain ⟨Z, rfl⟩ := HomotopyCategory.quotient_obj_surjective Z
    obtain ⟨s, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective s
    obtain ⟨f, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective f
    rw [HomotopyCategory.quotient_map_mem_quasiIso_iff] at hs
    exact ⟨Z, s, f, hs, e⟩
  · intro X X' Y Y' Z s f u g hs hu
    obtain ⟨T, t', f', ht, ⟨H⟩⟩ := ore f u hu
    refine ⟨T, t', f', quasiIso_comp _ _, ⟨H⟩, fun φ ψ hφ hψ => ?_⟩
    have e := HomotopyCategory.eq_of_homotopy _ _ H
    simp only [Functor.map_comp] at e ⊢
    rw [assoc, reassoc_of% hφ, ← L.map_comp_assoc, e, L.map_comp, assoc, hψ]
  · intro X Y f
    have h1 := (describe quasiIso_ore L).2 (ofHom quasiIso_ore ((HomotopyCategory.quotient _ _).map f))
      (ofHom quasiIso_ore ((HomotopyCategory.quotient _ _).map 0))
      (L.map ((HomotopyCategory.quotient _ _).map f)) (by simp [ofHom])
    have h2 : L.map ((HomotopyCategory.quotient _ _).map f) =
        L.map ((HomotopyCategory.quotient _ _).map 0) ↔ _ := Iff.trans (by simp [ofHom]) h1
    rw [h2]
    constructor
    · rintro ⟨T, u, v, e, hu, k⟩
      dsimp [ofHom] at T u v e hu k
      rw [comp_id, comp_id] at e
      rw [comp_id] at hu
      subst e
      obtain ⟨T, rfl⟩ := HomotopyCategory.quotient_obj_surjective T
      obtain ⟨u, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective u
      rw [HomotopyCategory.quotient_map_mem_quasiIso_iff] at hu
      rw [← Functor.map_comp, ← Functor.map_comp, comp_zero] at k
      exact ⟨T, u, hu, ⟨HomotopyCategory.homotopyOfEq _ _ k⟩⟩
    · rintro ⟨T, u, hu, ⟨H⟩⟩
      refine ⟨_, (HomotopyCategory.quotient _ _).map u, (HomotopyCategory.quotient _ _).map u, rfl,
        ?_, ?_⟩
      · simp only [ofHom, comp_id]
        rwa [HomotopyCategory.quotient_map_mem_quasiIso_iff]
      · simp only [ofHom]
        rw [← Functor.map_comp, ← Functor.map_comp, comp_zero]
        exact HomotopyCategory.eq_of_homotopy _ _ H

end Arche.Lessons.Spectral.Roofs
