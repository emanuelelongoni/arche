import Arche.Lessons.Sheaves.Stalks

/-! Certificate for `top.sheaves.sheafify.proof`: the sheaf of a presheaf, built from families of
germs. -/

namespace Arche.Lessons.Sheaves.Sheafify
open TopologicalSpace

variable {X : Type} [TopologicalSpace X]

/-- The families of germs on `U` that are locally given by sections of `F`. -/
def families (F : Presheaf X) (U : Opens X) : AddSubgroup (∀ x : U, F.Stalk x.1) where
  carrier := {g | ∀ x : U, ∃ (V : Opens X) (_ : x.1 ∈ V) (h : V ≤ U) (s : F.sec V),
    ∀ (y : X) (hy : y ∈ V), g ⟨y, h hy⟩ = F.germ hy s}
  zero_mem' := fun x => ⟨U, x.2, le_rfl, 0, fun y hy => (map_zero _).symm⟩
  add_mem' := by
    intro a b ha hb x
    obtain ⟨V, hV, h, s, hs⟩ := ha x
    obtain ⟨V', hV', h', s', hs'⟩ := hb x
    refine ⟨V ⊓ V', ⟨hV, hV'⟩, inf_le_left.trans h, F.res inf_le_left s + F.res inf_le_right s',
      fun y hy => ?_⟩
    rw [map_add, F.germ_res, F.germ_res, ← hs, ← hs']; rfl
  neg_mem' := by
    intro a ha x
    obtain ⟨V, hV, h, s, hs⟩ := ha x
    exact ⟨V, hV, h, -s, fun y hy => by rw [map_neg, ← hs]; rfl⟩

/-- The presheaf `F⁺`. -/
def plus (F : Presheaf X) : Presheaf X where
  sec U := families F U
  res {U V} h := AddMonoidHom.mk' (fun g => ⟨fun x => g.1 ⟨x.1, h x.2⟩, fun x => by
    obtain ⟨W, hW, k, s, hs⟩ := g.2 ⟨x.1, h x.2⟩
    exact ⟨W ⊓ V, ⟨hW, x.2⟩, inf_le_right, F.res inf_le_left s, fun y hy => by
      rw [F.germ_res]; exact hs y hy.1⟩⟩) fun _ _ => rfl
  res_self _ _ := rfl
  res_res _ _ _ := rfl

/-- Step 1: `F⁺` is a sheaf. -/
lemma plus_isSheaf (F : Presheaf X) : (plus F).IsSheaf := by
  intro ι W U hW hU s hs
  have hc : ∀ x : U, ∃ i, x.1 ∈ W i := fun x => by simpa using hU x.2
  choose c hc using hc
  have key : ∀ (x : U) (i) (hi : x.1 ∈ W i), (s (c x)).1 ⟨x.1, hc x⟩ = (s i).1 ⟨x.1, hi⟩ :=
    fun x i hi => congrFun (congrArg Subtype.val (hs (c x) i)) ⟨x.1, hc x, hi⟩
  refine ⟨⟨fun x => (s (c x)).1 ⟨x.1, hc x⟩, fun x => ?_⟩, ?_, ?_⟩
  · obtain ⟨V, hV, h, r, hr⟩ := (s (c x)).2 ⟨x.1, hc x⟩
    exact ⟨V, hV, h.trans (hW _), r, fun y hy =>
      (key ⟨y, hW _ (h hy)⟩ _ (h hy)).trans (hr y hy)⟩
  · intro i
    apply Subtype.ext
    funext x
    exact key ⟨x.1, hW i x.2⟩ i x.2
  · intro t ht
    apply Subtype.ext
    funext x
    exact congrFun (congrArg Subtype.val (ht (c x))) ⟨x.1, hc x⟩

/-- `θ` sends `s ∈ F(U)` to the family of its germs. -/
def θ (F : Presheaf X) : Hom F (plus F) where
  app U := AddMonoidHom.mk' (fun s => ⟨fun x => F.germ x.2 s, fun x =>
    ⟨U, x.2, le_rfl, s, fun _ _ => rfl⟩⟩) fun s t => by
      apply Subtype.ext; funext x; exact map_add _ s t
  naturality h s := by apply Subtype.ext; funext x; exact F.germ_res h x.2 s

lemma θ_apply (F : Presheaf X) {U : Opens X} (s : F.sec U) (x : U) :
    ((θ F).app U s).1 x = F.germ x.2 s := rfl

/-- A section of `F⁺` is near each point the image of a section of `F`. -/
lemma locally_θ {F : Presheaf X} {U : Opens X} (g : (plus F).sec U) (x : U) :
    ∃ (V : Opens X) (_ : x.1 ∈ V) (h : V ≤ U) (s : F.sec V), (plus F).res h g = (θ F).app V s := by
  obtain ⟨V, hV, h, s, hs⟩ := g.2 x
  exact ⟨V, hV, h, s, Subtype.ext (funext fun y => hs y.1 y.2)⟩

/-- Step 2: `θ_x` is bijective. -/
lemma θ_stalk_bijective (F : Presheaf X) (x : X) : Function.Bijective ((θ F).stalk x) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨U, hx, s, rfl⟩ := F.exists_germ a
    rw [Hom.stalk_germ, Presheaf.germ_eq_zero_iff] at ha
    obtain ⟨V, hV, h, e⟩ := ha
    exact congrFun (congrArg Subtype.val e) ⟨x, hV⟩
  · intro a
    obtain ⟨U, hx, g, rfl⟩ := (plus F).exists_germ a
    obtain ⟨V, hV, h, s, e⟩ := locally_θ g ⟨x, hx⟩
    exact ⟨F.germ hV s, by rw [Hom.stalk_germ, ← e, Presheaf.germ_res]⟩

/-- Step 3: over each `U` exactly one section of `G` has the germs `φ_x(g_x)`. -/
lemma exists_section {F G : Presheaf X} (hG : G.IsSheaf) (φ : Hom F G) {U : Opens X}
    (g : (plus F).sec U) : ∃ r : G.sec U, ∀ (x : X) (hx : x ∈ U),
      G.germ hx r = φ.stalk x (g.1 ⟨x, hx⟩) := by
  choose V hx hV s hs using g.2
  obtain ⟨r, hr⟩ := hG.glue hV (fun x hxU => Opens.mem_iSup.2 ⟨⟨x, hxU⟩, hx _⟩)
    (fun i => φ.app (V i) (s i)) fun i j => Stalks.eq_of_germ hG fun x hx => by
      rw [G.germ_res, G.germ_res, ← φ.stalk_germ, ← φ.stalk_germ, ← hs i x hx.1, ← hs j x hx.2]
  refine ⟨r, fun x hxU => ?_⟩
  rw [← G.germ_res (hV ⟨x, hxU⟩) (hx _) r, hr, ← φ.stalk_germ, ← hs]

/-- Step 3: the universal property. -/
lemma lift {F G : Presheaf X} (hG : G.IsSheaf) (φ : Hom F G) :
    ∃! ψ : Hom (plus F) G, ψ.comp (θ F) = φ := by
  choose r hr using fun U (g : (plus F).sec U) => exists_section hG φ g
  refine ⟨⟨fun U => AddMonoidHom.mk' (r U) fun g h => Stalks.eq_of_germ hG fun x hx => ?_,
    fun {U V} h g => Stalks.eq_of_germ hG fun x hx => ?_⟩, ?_, ?_⟩
  · rw [map_add, hr, hr, hr, ← map_add]; rfl
  · change G.germ hx (r V _) = G.germ hx (G.res h (r U g))
    rw [hr, G.germ_res, hr]; rfl
  · refine Hom.ext' fun U s => Stalks.eq_of_germ hG fun x hx => ?_
    exact (hr U _ x hx).trans (φ.stalk_germ hx s)
  · intro ψ hψ
    refine Hom.ext' fun U g => Stalks.eq_of_germ hG fun x hx => ?_
    change _ = G.germ hx (r U g)
    -- near `x` the section `ψ(g)` must be `φ(s)`
    obtain ⟨V, hV, h, s, e⟩ := locally_θ g ⟨x, hx⟩
    rw [hr, ← G.germ_res h hV, ← ψ.naturality, e, ← ψ.comp_app, hψ, ← φ.stalk_germ,
      ← θ_apply F s ⟨x, hV⟩, ← e]
    rfl

/-- `θ' : F → F'` has the universal property of the sheaf of a presheaf. -/
def Universal {F F' : Presheaf X} (θ' : Hom F F') : Prop :=
  ∀ G : Presheaf X, G.IsSheaf → ∀ φ : Hom F G, ∃! ψ : Hom F' G, ψ.comp θ' = φ

/-- Two solutions differ by exactly one morphism that fits, and this is an isomorphism. -/
lemma unique {F F₁ F₂ : Presheaf X} (h₁ : F₁.IsSheaf) (h₂ : F₂.IsSheaf) {θ₁ : Hom F F₁}
    {θ₂ : Hom F F₂} (u₁ : Universal θ₁) (u₂ : Universal θ₂) :
    ∃! e : Hom F₁ F₂, e.comp θ₁ = θ₂ ∧ Stalks.IsIso e := by
  obtain ⟨e, he, ue⟩ := u₁ F₂ h₂ θ₂
  obtain ⟨d, hd, -⟩ := u₂ F₁ h₁ θ₁
  have he' : e.comp θ₁ = θ₂ := he
  have hd' : d.comp θ₂ = θ₁ := hd
  refine ⟨e, ⟨he, d, ?_, ?_⟩, fun e' h => ue e' h.1⟩
  · exact (u₁ F₁ h₁ θ₁).unique
      ((congrArg d.comp he').trans hd' : d.comp (e.comp θ₁) = θ₁) rfl
  · exact (u₂ F₂ h₂ θ₂).unique
      ((congrArg e.comp hd').trans he' : e.comp (d.comp θ₂) = θ₂) rfl

/-- The presheaf of constant functions with values in `A`. -/
def constantPresheaf (X : Type) [TopologicalSpace X] (A : Type) [AddCommGroup A] : Presheaf X where
  sec _ := A
  res _ := AddMonoidHom.id A
  res_self _ _ := rfl
  res_res _ _ _ := rfl

/-- A constant is a locally constant function. -/
def const (X : Type) [TopologicalSpace X] (A : Type) [AddCommGroup A] :
    Hom (constantPresheaf X A) (constantSheaf X A) where
  app _ := AddMonoidHom.mk' (fun a => ⟨fun _ => a, IsLocallyConstant.const a⟩) fun _ _ => rfl
  naturality _ _ := rfl

lemma const_stalk_bijective (X : Type) [TopologicalSpace X] (A : Type) [AddCommGroup A] (x : X) :
    Function.Bijective ((const X A).stalk x) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨U, hx, s, rfl⟩ := (constantPresheaf X A).exists_germ a
    rw [Hom.stalk_germ, Presheaf.germ_eq_zero_iff] at ha
    obtain ⟨V, hV, h, e⟩ := ha
    have : s = (0 : A) := congrFun (congrArg Subtype.val e) ⟨x, hV⟩
    rw [this]; exact map_zero _
  · intro a
    obtain ⟨U, hx, f, rfl⟩ := (constantSheaf X A).exists_germ a
    obtain ⟨V, hV, hxV, hc⟩ := (IsLocallyConstant.iff_exists_open f.1).1 f.2 ⟨x, hx⟩
    let V' : Opens X := ⟨Subtype.val '' V, U.2.isOpenMap_subtypeVal _ hV⟩
    have hV' : V' ≤ U := by rintro _ ⟨y, _, rfl⟩; exact y.2
    have hxV' : x ∈ V' := ⟨_, hxV, rfl⟩
    let a : (constantPresheaf X A).sec V' := f.1 ⟨x, hx⟩
    refine ⟨(constantPresheaf X A).germ hxV' a, ((const X A).stalk_germ hxV' a).trans ?_⟩
    rw [← (constantSheaf X A).germ_res hV' hxV' f]
    congr 1
    apply Subtype.ext
    funext y
    obtain ⟨z, hz, e⟩ := y.2
    have : z = ⟨y.1, hV' y.2⟩ := Subtype.ext e
    exact (hc _ (this ▸ hz)).symm

/-- Certifies `top.sheaves.sheafify.proof`: `F⁺` is a sheaf, `θ : F → F⁺` has the universal property
and is bijective on stalks; the pair is determined up to exactly one isomorphism; and the presheaf of
constant functions leads to the sheaf of locally constant functions. -/
theorem certify (X : Type) [TopologicalSpace X] :
    (∀ F : Presheaf X, ∃ (F' : Presheaf X) (θ' : Hom F F'), F'.IsSheaf ∧ Universal θ' ∧
      (∀ x, Function.Bijective (θ'.stalk x)) ∧
      ∀ (F₂ : Presheaf X) (θ₂ : Hom F F₂), F₂.IsSheaf → Universal θ₂ →
        ∃! e : Hom F' F₂, e.comp θ' = θ₂ ∧ Stalks.IsIso e) ∧
    ∀ (A : Type) [AddCommGroup A], (constantSheaf X A).IsSheaf ∧ Universal (const X A) := by
  refine ⟨fun F => ⟨plus F, θ F, plus_isSheaf F, fun G hG φ => lift hG φ, θ_stalk_bijective F,
    fun F₂ θ₂ h₂ u₂ => unique (plus_isSheaf F) h₂ (fun G hG φ => lift hG φ) u₂⟩, ?_⟩
  intro A _
  refine ⟨functions_isSheaf _, fun G hG φ => ?_⟩
  -- the morphism `F⁺ → A_X` is bijective on stalks, so it is an isomorphism
  obtain ⟨e, he, -⟩ := lift (functions_isSheaf (constantCondition X A)) (const X A)
  have he : e.comp (θ _) = const X A := he
  have hb : ∀ x, Function.Bijective (e.stalk x) := by
    intro x
    have h : ⇑(e.stalk x) ∘ ⇑((θ (constantPresheaf X A)).stalk x) = (const X A).stalk x := by
      funext a
      obtain ⟨U, hx, s, rfl⟩ := (constantPresheaf X A).exists_germ a
      rw [← he]; rfl
    refine (Function.Bijective.of_comp_iff _ (θ_stalk_bijective _ x)).1 ?_
    rw [h]; exact const_stalk_bijective X A x
  obtain ⟨d, hd, hd'⟩ := (Stalks.isIso_iff e).2
    (Stalks.app_bijective (plus_isSheaf _) (functions_isSheaf _) e hb)
  have hdc : d.comp (const X A) = θ _ := by
    rw [← he]; exact congrArg (fun χ : Hom (plus _) (plus _) => χ.comp (θ (constantPresheaf X A))) hd
  obtain ⟨ψ, hψ, uψ⟩ := lift hG φ
  have hψ : ψ.comp (θ _) = φ := hψ
  refine ⟨ψ.comp d, (congrArg ψ.comp hdc).trans hψ, fun χ hχ => ?_⟩
  have h1 : χ.comp e = ψ := uψ _ ((congrArg χ.comp he).trans hχ)
  have h2 : χ.comp (e.comp d) = χ := by rw [hd']; rfl
  exact h2.symm.trans (congrArg (fun ξ : Hom (plus _) G => ξ.comp d) h1)

end Arche.Lessons.Sheaves.Sheafify
