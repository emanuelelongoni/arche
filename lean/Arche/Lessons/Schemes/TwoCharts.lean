import Arche.Lessons.Schemes.Defs

/-!
# Gluing two schemes along an open part

The last part of the atom `geo.schemes.gluing`: two schemes `U`, `V` and a scheme `W` that is an
open subscheme of both (by `f` and `g`) give a scheme `X = U ∪ V` with `U ∩ V = W`. Its morphisms
and its global sections are pairs.
-/

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Arche.Lessons.Schemes.Defs

namespace Arche.Lessons.Schemes.TwoCharts

variable {U V W : Scheme.{u}}

/-- `X` is the union of the open subschemes `U` and `V`, and `W` is their intersection. -/
structure Glued (f : W ⟶ U) (g : W ⟶ V) where
  /-- the glued scheme -/
  X : Scheme.{u}
  /-- the inclusion of `U` -/
  i : U ⟶ X
  /-- the inclusion of `V` -/
  j : V ⟶ X
  isOpenImmersion_i : IsOpenImmersion i
  isOpenImmersion_j : IsOpenImmersion j
  isPullback : IsPullback f g i j
  cover : ∀ x : X, x ∈ Set.range i ∨ x ∈ Set.range j

attribute [instance] Glued.isOpenImmersion_i Glued.isOpenImmersion_j

/-- The gluing data of two pieces: there is no condition on triple intersections. -/
noncomputable def glueData' (f : W ⟶ U) (g : W ⟶ V) [IsOpenImmersion f] [IsOpenImmersion g] :
    CategoryTheory.GlueData' Scheme.{u} where
  J := ULift.{u} Bool
  U b := bif b.down then U else V
  V _ _ _ := W
  f a _ _ := match a with
    | ⟨true⟩ => f
    | ⟨false⟩ => g
  f_mono := by rintro ⟨_ | _⟩ _ _ <;> dsimp <;> infer_instance
  f_hasPullback := by rintro ⟨_ | _⟩ _ _ _ _ <;> dsimp <;> infer_instance
  t _ _ _ := 𝟙 W
  t' i j k hij hik hjk := by
    exfalso; revert i j k; rintro ⟨_ | _⟩ ⟨_ | _⟩ ⟨_ | _⟩ <;> simp
  t_fac := by rintro ⟨_ | _⟩ ⟨_ | _⟩ ⟨_ | _⟩ h1 h2 h3 <;> simp at h1 h2 h3
  t_inv _ _ _ := Category.id_comp _
  cocycle := by rintro ⟨_ | _⟩ ⟨_ | _⟩ ⟨_ | _⟩ h1 h2 h3 <;> simp at h1 h2 h3

/-- The same data for Mathlib's gluing of schemes. -/
noncomputable def glueData (f : W ⟶ U) (g : W ⟶ V) [IsOpenImmersion f] [IsOpenImmersion g] :
    Scheme.GlueData.{u} where
  toGlueData := CategoryTheory.GlueData.ofGlueData' (glueData' f g)
  f_open := by
    rintro ⟨_ | _⟩ ⟨_ | _⟩ <;>
    · dsimp [CategoryTheory.GlueData.ofGlueData', CategoryTheory.GlueData'.f', glueData']
      split_ifs <;> infer_instance

theorem eqToHom_aux {V₁ V₂ : Scheme.{u}} (g : W ⟶ V) (e : V₁ = W) (e' : V₂ = W) :
    (eqToHom e ≫ 𝟙 W ≫ eqToHom e'.symm) ≫ eqToHom e' ≫ g = eqToHom e ≫ g := by
  subst e; subst e'; simp

/-- Two schemes can be glued along isomorphic open parts. -/
theorem exists_glued (f : W ⟶ U) (g : W ⟶ V) [IsOpenImmersion f] [IsOpenImmersion g] :
    Nonempty (Glued f g) := by
  let D := glueData f g
  let a : D.J := (⟨true⟩ : ULift.{u} Bool)
  let b : D.J := (⟨false⟩ : ULift.{u} Bool)
  have hab : ¬ (a = b) := by
    intro h; have := congrArg ULift.down h; exact absurd this (by decide)
  have h := IsPullback.of_isLimit (D.vPullbackConeIsLimit a b)
  have e : D.V (a, b) = W := dite_eq_right hab
  have e' : D.V (b, a) = W := dite_eq_right (Ne.symm hab)
  have hf : D.f a b = eqToHom e ≫ f := dite_eq_right hab
  have hg : D.f b a = eqToHom e' ≫ g := dite_eq_right (Ne.symm hab)
  have ht : D.t a b = eqToHom e ≫ 𝟙 W ≫ eqToHom e'.symm := dite_eq_right hab
  refine ⟨⟨D.glued, D.ι a, D.ι b, D.ι_isOpenImmersion a, D.ι_isOpenImmersion b, ?_, fun x => ?_⟩⟩
  · refine h.of_iso (eqToIso e) (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
    · exact (Category.comp_id _).trans hf
    · refine (Category.comp_id _).trans ?_
      change D.t a b ≫ D.f b a = eqToHom e ≫ g
      rw [ht, hg]
      exact eqToHom_aux g e e'
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · obtain ⟨⟨_ | _⟩, y, hy⟩ := D.ι_jointly_surjective x
    · exact Or.inr ⟨y, hy⟩
    · exact Or.inl ⟨y, hy⟩

namespace Glued

variable {f : W ⟶ U} {g : W ⟶ V} (G : Glued f g)

/-- A morphism is determined by its restrictions to the two pieces. -/
theorem hom_ext {Y : Scheme.{u}} {F F' : G.X ⟶ Y} (h1 : G.i ≫ F = G.i ≫ F')
    (h2 : G.j ≫ F = G.j ≫ F') : F = F' := by
  refine Scheme.hom_ext_of_forall _ _ fun x => ?_
  rcases G.cover x with hx | hx
  · refine ⟨G.i.opensRange, hx, ?_⟩
    rw [← cancel_epi G.i.isoOpensRange.hom]; simpa using h1
  · refine ⟨G.j.opensRange, hx, ?_⟩
    rw [← cancel_epi G.j.isoOpensRange.hom]; simpa using h2

/-- Morphisms on the two pieces that agree on the intersection are glued. -/
theorem exists_hom {Y : Scheme.{u}} (F : U ⟶ Y) (F' : V ⟶ Y) (h : f ≫ F = g ≫ F') :
    ∃ H : G.X ⟶ Y, G.i ≫ H = F ∧ G.j ≫ H = F' := by
  let p : ∀ b : Bool, (bif b then U else V : Scheme.{u}) ⟶ G.X := fun b =>
    match b with | true => G.i | false => G.j
  have : ∀ b, IsOpenImmersion (p b) := by rintro (_ | _) <;> dsimp [p] <;> infer_instance
  let q : ∀ b : Bool, (bif b then U else V : Scheme.{u}) ⟶ Y := fun b =>
    match b with | true => F | false => F'
  have hp : ∀ x : G.X, ∃ b, ∃ y, p b y = x := fun x =>
    (G.cover x).elim (fun ⟨y, hy⟩ => ⟨true, y, hy⟩) fun ⟨y, hy⟩ => ⟨false, y, hy⟩
  let C := coverOfFamily p hp
  have hc : ∀ x y : C.I₀, Limits.pullback.fst (C.f x) (C.f y) ≫ q x =
      Limits.pullback.snd (C.f x) (C.f y) ≫ q y := by
    have h1 := G.isPullback
    rintro (_ | _) (_ | _)
    · exact congrArg (· ≫ F')
        ((cancel_mono G.j).1 (Limits.pullback.condition (f := G.j) (g := G.j)))
    · change Limits.pullback.fst G.j G.i ≫ F' = Limits.pullback.snd G.j G.i ≫ F
      have h2 := h1.flip
      rw [← cancel_epi h2.isoPullback.hom, ← Category.assoc, ← Category.assoc,
        h2.isoPullback_hom_fst, h2.isoPullback_hom_snd, h]
    · change Limits.pullback.fst G.i G.j ≫ F = Limits.pullback.snd G.i G.j ≫ F'
      rw [← cancel_epi h1.isoPullback.hom, ← Category.assoc, ← Category.assoc,
        h1.isoPullback_hom_fst, h1.isoPullback_hom_snd, h]
    · exact congrArg (· ≫ F)
        ((cancel_mono G.i).1 (Limits.pullback.condition (f := G.i) (g := G.i)))
  exact ⟨C.glueMorphisms q hc, C.ι_glueMorphisms q hc true, C.ι_glueMorphisms q hc false⟩

/-- A global section is determined by its restrictions to the two pieces. -/
theorem section_ext' {s t : Γ(G.X, ⊤)} (h1 : G.i.appTop s = G.i.appTop t)
    (h2 : G.j.appTop s = G.j.appTop t) : s = t := by
  have key : ∀ {Z : Scheme.{u}} (k : Z ⟶ G.X) [IsOpenImmersion k], k.appTop s = k.appTop t →
      res inf_le_right s = (res inf_le_right t : Γ(G.X, k.opensRange ⊓ ⊤)) := by
    intro Z k _ h
    have := IsOpenImmersion.app_ΓIso_hom k ⊤
    exact (congrArg (fun φ => φ s) this).symm.trans
      ((congrArg (IsOpenImmersion.ΓIso k ⊤).hom h).trans (congrArg (fun φ => φ t) this))
  refine section_ext (fun b : Bool => (bif b then G.i.opensRange else G.j.opensRange) ⊓ ⊤) ⊤
    (fun _ => le_top) (fun x _ => ?_) ?_
  · rcases G.cover x with hx | hx
    · exact Opens.mem_iSup.2 ⟨true, hx, trivial⟩
    · exact Opens.mem_iSup.2 ⟨false, hx, trivial⟩
  · rintro (_ | _)
    · exact key G.j h2
    · exact key G.i h1

/-- The sections over the image of an open immersion are those of its source. -/
theorem appLE_bijective {Z X : Scheme.{u}} (k : Z ⟶ X) [IsOpenImmersion k] (O : X.Opens)
    (hO : (O : Set X) = Set.range k) (e : ⊤ ≤ k ⁻¹ᵁ O) : Function.Bijective (k.appLE O ⊤ e) := by
  have h1 : O = k.opensRange ⊓ ⊤ := by
    ext x; exact (Set.ext_iff.1 hO x).trans (and_iff_left trivial).symm
  subst h1
  have h3 := (ConcreteCategory.isIso_iff_bijective (IsOpenImmersion.ΓIso k ⊤).inv).1 inferInstance
  rw [IsOpenImmersion.ΓIso_inv k ⊤] at h3
  exact h3

/-- The intersection of the two pieces is the image of `W`. -/
theorem inter : ((G.i.opensRange ⊓ G.j.opensRange : G.X.Opens) : Set G.X) =
    Set.range (f ≫ G.i) := by
  have h1 := IsOpenImmersion.range_pullback_to_base_of_left G.i G.j
  rw [← G.isPullback.isoPullback_inv_fst, Category.assoc] at h1
  ext x
  constructor
  · rintro ⟨hx, hx'⟩
    obtain ⟨y, hy⟩ := h1.ge ⟨hx, hx'⟩
    exact ⟨G.isPullback.isoPullback.inv y, hy⟩
  · rintro ⟨y, rfl⟩
    exact ⟨⟨f y, rfl⟩, ⟨g y, congrArg (fun φ => φ y) G.isPullback.w.symm⟩⟩

/-- The restrictions from the two pieces to their intersection are the maps of sections of `f`
and `g`. -/
theorem transition [IsOpenImmersion f] :
    ∃ (a : Γ(G.X, G.i.opensRange) →+* Γ(U, ⊤)) (b : Γ(G.X, G.j.opensRange) →+* Γ(V, ⊤))
      (c : Γ(G.X, G.i.opensRange ⊓ G.j.opensRange) →+* Γ(W, ⊤)),
      Function.Bijective a ∧ Function.Bijective b ∧ Function.Bijective c ∧
      (∀ s, c (res inf_le_left s) = f.appTop (a s)) ∧
      (∀ t, c (res inf_le_right t) = g.appTop (b t)) ∧
      (∀ r, a (res le_top r) = G.i.appTop r) ∧ ∀ r, b (res le_top r) = G.j.appTop r := by
  have e1 : ⊤ ≤ G.i ⁻¹ᵁ G.i.opensRange := fun y _ => ⟨y, rfl⟩
  have e2 : ⊤ ≤ G.j ⁻¹ᵁ G.j.opensRange := fun y _ => ⟨y, rfl⟩
  have e3 : ⊤ ≤ (f ≫ G.i) ⁻¹ᵁ (G.i.opensRange ⊓ G.j.opensRange) := fun y _ =>
    G.inter.ge ⟨y, rfl⟩
  have c1 : G.X.presheaf.map (homOfLE inf_le_left).op ≫ (f ≫ G.i).appLE _ ⊤ e3 =
      G.i.appLE G.i.opensRange ⊤ e1 ≫ f.appTop := by
    rw [Scheme.Hom.map_appLE, show f.appTop = f.appLE ⊤ ⊤ le_rfl from Scheme.Hom.app_eq_appLE f]
    exact (Scheme.Hom.appLE_comp_appLE f G.i _ ⊤ ⊤ e1 le_top).symm
  have c2 : G.X.presheaf.map (homOfLE inf_le_right).op ≫ (f ≫ G.i).appLE _ ⊤ e3 =
      G.j.appLE G.j.opensRange ⊤ e2 ≫ g.appTop := by
    rw [Scheme.Hom.map_appLE, show g.appTop = g.appLE ⊤ ⊤ le_rfl from Scheme.Hom.app_eq_appLE g]
    refine Eq.trans ?_ (Scheme.Hom.appLE_comp_appLE g G.j _ ⊤ ⊤ e2 le_top).symm
    congr 1
    exact G.isPullback.w
  have c3 : G.X.presheaf.map (homOfLE le_top).op ≫ G.i.appLE G.i.opensRange ⊤ e1 = G.i.appTop := by
    rw [Scheme.Hom.map_appLE]; exact (Scheme.Hom.app_eq_appLE G.i).symm
  have c4 : G.X.presheaf.map (homOfLE le_top).op ≫ G.j.appLE G.j.opensRange ⊤ e2 = G.j.appTop := by
    rw [Scheme.Hom.map_appLE]; exact (Scheme.Hom.app_eq_appLE G.j).symm
  exact ⟨(G.i.appLE _ ⊤ e1).hom, (G.j.appLE _ ⊤ e2).hom, ((f ≫ G.i).appLE _ ⊤ e3).hom,
    appLE_bijective G.i _ rfl e1, appLE_bijective G.j _ rfl e2, appLE_bijective _ _ G.inter e3,
    fun s => congrArg (fun φ => φ s) c1, fun t => congrArg (fun φ => φ t) c2,
    fun r => congrArg (fun φ => φ r) c3, fun r => congrArg (fun φ => φ r) c4⟩

/-- The same for two affine pieces `Spec B` and `Spec C` with the intersection `Spec L`: the
restrictions are the ring maps `B → L` and `C → L`. -/
theorem transition_spec {B C L : CommRingCat.{u}} {φ : B ⟶ L} {ψ : C ⟶ L}
    [IsOpenImmersion (Spec.map φ)] (G : Glued (Spec.map φ) (Spec.map ψ)) :
    ∃ (a : Γ(G.X, G.i.opensRange) →+* B) (b : Γ(G.X, G.j.opensRange) →+* C)
      (c : Γ(G.X, G.i.opensRange ⊓ G.j.opensRange) →+* L),
      Function.Bijective a ∧ Function.Bijective b ∧ Function.Bijective c ∧
      (∀ s, c (res inf_le_left s) = φ (a s)) ∧ ∀ t, c (res inf_le_right t) = ψ (b t) := by
  obtain ⟨a, b, c, ha, hb, hc, h1, h2, -⟩ := G.transition
  have hS : ∀ R : CommRingCat.{u}, Function.Bijective (Scheme.ΓSpecIso R).hom := fun R =>
    (ConcreteCategory.isIso_iff_bijective _).1 inferInstance
  refine ⟨(Scheme.ΓSpecIso B).hom.hom.comp a, (Scheme.ΓSpecIso C).hom.hom.comp b,
    (Scheme.ΓSpecIso L).hom.hom.comp c, (hS B).comp ha, (hS C).comp hb, (hS L).comp hc,
    fun s => ?_, fun t => ?_⟩
  · refine (congrArg (Scheme.ΓSpecIso L).hom (h1 s)).trans ?_
    exact congrArg (fun k => k (a s)) (Scheme.ΓSpecIso_naturality φ)
  · refine (congrArg (Scheme.ΓSpecIso L).hom (h2 t)).trans ?_
    exact congrArg (fun k => k (b t)) (Scheme.ΓSpecIso_naturality ψ)

/-- A global section of the glued scheme is a pair of sections of the pieces that agree on the
intersection. -/
theorem existsUnique_section [IsOpenImmersion f] (s : Γ(U, ⊤)) (t : Γ(V, ⊤)) (h : f.appTop s = g.appTop t) :
    ∃! r : Γ(G.X, ⊤), G.i.appTop r = s ∧ G.j.appTop r = t := by
  refine existsUnique_of_exists_of_unique ?_
    fun r r' h1 h2 => G.section_ext' (h1.1.trans h2.1.symm) (h1.2.trans h2.2.symm)
  obtain ⟨a, b, c, ha, hb, hc, hac, hbc, har, hbr⟩ := G.transition
  obtain ⟨s', rfl⟩ := ha.2 s
  obtain ⟨t', rfl⟩ := hb.2 t
  -- the sections agree on the intersection
  have hW : res (inf_le_left : G.i.opensRange ⊓ G.j.opensRange ≤ _) s' = res inf_le_right t' :=
    hc.1 (by rw [hac, hbc]; exact h)
  let O : Bool → G.X.Opens := fun b => bif b then G.i.opensRange else G.j.opensRange
  let σ : ∀ b, Γ(G.X, O b) := fun b => match b with
    | true => s'
    | false => t'
  have hcov : (⊤ : G.X.Opens) ≤ ⨆ b, O b := by
    intro x _
    rcases G.cover x with hx | hx
    · exact Opens.mem_iSup.2 ⟨true, hx⟩
    · exact Opens.mem_iSup.2 ⟨false, hx⟩
  obtain ⟨r, hr⟩ := exists_section O ⊤ (fun _ => le_top) hcov σ (by
    rintro (_ | _) (_ | _)
    · rfl
    · have h1 : O false ⊓ O true ≤ O true ⊓ O false := (inf_comm _ _).le
      have := congrArg (res h1) hW
      rw [res_res, res_res] at this
      exact this.symm
    · exact hW
    · rfl)
  exact ⟨r, (har r).symm.trans (congrArg a (hr true)), (hbr r).symm.trans (congrArg b (hr false))⟩

end Glued

end Arche.Lessons.Schemes.TwoCharts
