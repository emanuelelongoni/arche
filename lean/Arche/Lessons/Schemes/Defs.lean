import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.Tactic

/-!
# Shared definitions and lemmas for the family on schemes

Schemes, their open subschemes and their morphisms are Mathlib's. This file states in the language
of open subsets what the atoms `geo.schemes.scheme` and `geo.schemes.gluing` say about gluing
morphisms and sections.
-/

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite

namespace Arche.Lessons.Schemes.Defs

/-- Mathlib's `IsAffine` is the notion of the atom: `X` is isomorphic to the spectrum of a ring. -/
theorem isAffine_iff_exists_iso (X : Scheme.{u}) :
    IsAffine X ↔ ∃ A : CommRingCat.{u}, Nonempty (X ≅ Spec A) :=
  ⟨fun _ => ⟨Γ(X, ⊤), ⟨X.isoSpec⟩⟩, fun ⟨_, ⟨e⟩⟩ => IsAffine.of_isIso e.hom⟩

/-- Two morphisms that agree on an open cover are equal. -/
theorem hom_ext_opens {X Y : Scheme.{u}} {ι : Type*} (U : ι → X.Opens) (hU : ⨆ i, U i = ⊤)
    {f g : X ⟶ Y} (h : ∀ i, (U i).ι ≫ f = (U i).ι ≫ g) : f = g :=
  Scheme.Cover.hom_ext (X.openCoverOfIsOpenCover U (.mk hU)) _ _ h

/-- The open cover given by a jointly surjective family of open immersions. -/
def coverOfFamily {X : Scheme.{u}} {ι : Type*} {U : ι → Scheme.{u}} (j : ∀ i, U i ⟶ X)
    [∀ i, IsOpenImmersion (j i)] (hj : ∀ x : X, ∃ i, ∃ y : U i, j i y = x) : X.OpenCover where
  I₀ := ι
  X := U
  f := j
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    exact ⟨hj, inferInstance⟩

/-- Two morphisms that agree on a jointly surjective family of open subschemes are equal. -/
theorem hom_ext_family {X Y : Scheme.{u}} {ι : Type*} {U : ι → Scheme.{u}} (j : ∀ i, U i ⟶ X)
    [∀ i, IsOpenImmersion (j i)] (hj : ∀ x : X, ∃ i, ∃ y : U i, j i y = x) {f g : X ⟶ Y}
    (h : ∀ i, j i ≫ f = j i ≫ g) : f = g :=
  Scheme.Cover.hom_ext (coverOfFamily j hj) _ _ h

/-- Morphisms can be glued: morphisms on the sets of an open cover that agree on the
intersections come from exactly one morphism. -/
theorem existsUnique_glue {X Y : Scheme.{u}} {ι : Type*} (U : ι → X.Opens) (hU : ⨆ i, U i = ⊤)
    (F : ∀ i, (U i).toScheme ⟶ Y)
    (hF : ∀ i j, X.homOfLE (inf_le_left : U i ⊓ U j ≤ U i) ≫ F i =
      X.homOfLE (inf_le_right : U i ⊓ U j ≤ U j) ≫ F j) :
    ∃! f : X ⟶ Y, ∀ i, (U i).ι ≫ f = F i := by
  let C := X.openCoverOfIsOpenCover U (.mk hU)
  have hc : ∀ i j : C.I₀, Limits.pullback.fst (C.f i) (C.f j) ≫ F i =
      Limits.pullback.snd (C.f i) (C.f j) ≫ F j := by
    intro i j
    have hp := isPullback_opens_inf (U i) (U j)
    have e1 : hp.isoPullback.inv ≫ X.homOfLE inf_le_left = _ := hp.isoPullback_inv_fst
    have e2 : hp.isoPullback.inv ≫ X.homOfLE inf_le_right = _ := hp.isoPullback_inv_snd
    have := congrArg (fun t => hp.isoPullback.inv ≫ t) (hF i j)
    simp only [← Category.assoc, e1, e2] at this
    exact this
  refine ⟨C.glueMorphisms F hc, fun i => C.ι_glueMorphisms F hc i, fun g hg => ?_⟩
  exact hom_ext_opens U hU fun i => (hg i).trans (C.ι_glueMorphisms F hc i).symm

/-- The affine open subsets contained in an open set cover this set. -/
theorem iSup_affine_le {X : Scheme.{u}} (W : X.Opens) :
    ⨆ V : {V : X.Opens // IsAffineOpen V ∧ V ≤ W}, V.1 = W := by
  refine le_antisymm (iSup_le fun V => V.2.2) fun x hx => ?_
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hle⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open hx W.2
  exact Opens.mem_iSup.2 ⟨⟨V, hV, hle⟩, hxV⟩

/-- Two morphisms on an open subscheme that agree on all smaller affine open sets are equal. -/
theorem hom_ext_affine {X Y : Scheme.{u}} (W : X.Opens) {f g : W.toScheme ⟶ Y}
    (h : ∀ (V : X.Opens) (_ : IsAffineOpen V) (hle : V ≤ W),
      X.homOfLE hle ≫ f = X.homOfLE hle ≫ g) : f = g := by
  refine hom_ext_family (fun V : {V : X.Opens // IsAffineOpen V ∧ V ≤ W} => X.homOfLE V.2.2)
    (fun x => ?_) fun V => h V.1 V.2.1 V.2.2
  obtain ⟨V, hV⟩ := Opens.mem_iSup.1 ((iSup_affine_le W).ge x.2)
  exact ⟨V, ⟨x.1, hV⟩, Subtype.ext (X.homOfLE_apply V.2.2 _)⟩

/-- Restriction of sections, as a ring map. -/
abbrev res {X : Scheme.{u}} {U V : X.Opens} (h : V ≤ U) : Γ(X, U) →+* Γ(X, V) :=
  (X.presheaf.map (homOfLE h).op).hom

theorem res_res {X : Scheme.{u}} {U V W : X.Opens} (h : V ≤ U) (h' : W ≤ V) (s : Γ(X, U)) :
    res h' (res h s) = res (h'.trans h) s := by
  rw [← CommRingCat.comp_apply, ← Functor.map_comp]; rfl

theorem res_self {X : Scheme.{u}} {U : X.Opens} (h : U ≤ U) (s : Γ(X, U)) : res h s = s := by
  have : (homOfLE h).op = 𝟙 (op U) := rfl
  rw [res, this, CategoryTheory.Functor.map_id]; rfl

/-- Sections can be glued: sections over the sets of a cover of `W` that agree on the
intersections come from a section over `W`. -/
theorem exists_section {X : Scheme.{u}} {ι : Type*} (U : ι → X.Opens) (W : X.Opens)
    (hle : ∀ i, U i ≤ W) (hU : W ≤ ⨆ i, U i) (s : ∀ i, Γ(X, U i))
    (hs : ∀ i j, res (inf_le_left : U i ⊓ U j ≤ U i) (s i) =
      res (inf_le_right : U i ⊓ U j ≤ U j) (s j)) :
    ∃ t : Γ(X, W), ∀ i, res (hle i) t = s i :=
  (X.sheaf.existsUnique_gluing' U W (fun i => homOfLE (hle i)) hU s hs).exists

/-- Two sections that agree on the sets of a cover are equal. -/
theorem section_ext {X : Scheme.{u}} {ι : Type*} (U : ι → X.Opens) (W : X.Opens)
    (hle : ∀ i, U i ≤ W) (hU : W ≤ ⨆ i, U i) {s t : Γ(X, W)}
    (h : ∀ i, res (hle i) s = res (hle i) t) : s = t :=
  X.sheaf.eq_of_locally_eq' U W (fun i => homOfLE (hle i)) hU s t h

/-- A fibre product in the sense of the atoms is the same as a pullback square in Mathlib. -/
theorem isPullback_iff {P X Y S : Scheme.{u}} {fst : P ⟶ X} {snd : P ⟶ Y} {p : X ⟶ S}
    {q : Y ⟶ S} : IsPullback fst snd p q ↔ fst ≫ p = snd ≫ q ∧
      ∀ (T : Scheme.{u}) (a : T ⟶ X) (b : T ⟶ Y), a ≫ p = b ≫ q →
        ∃! c : T ⟶ P, c ≫ fst = a ∧ c ≫ snd = b := by
  constructor
  · intro h
    exact ⟨h.w, fun T a b hab => ⟨h.lift a b hab, ⟨h.lift_fst a b hab, h.lift_snd a b hab⟩,
      fun c hc => h.hom_ext (by simp [hc.1]) (by simp [hc.2])⟩⟩
  · rintro ⟨w, h⟩
    choose c hc hu using h
    exact ⟨⟨w⟩, ⟨Limits.PullbackCone.IsLimit.mk w (fun s => c _ s.fst s.snd s.condition)
      (fun s => (hc _ _ _ s.condition).1) (fun s => (hc _ _ _ s.condition).2)
      fun s m h1 h2 => hu _ _ _ s.condition m ⟨h1, h2⟩⟩⟩

/-- A closed immersion: a homeomorphism to a closed subset for which all maps of stalks are
surjective. -/
structure IsClosedImm {Z X : Scheme.{u}} (F : Z ⟶ X) : Prop where
  isClosedEmbedding : Topology.IsClosedEmbedding F
  surjective_stalkMap : ∀ z : Z, Function.Surjective (F.stalkMap z)

end Arche.Lessons.Schemes.Defs
