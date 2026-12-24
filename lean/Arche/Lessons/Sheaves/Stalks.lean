import Arche.Lessons.Sheaves.Basic

/-! Certificate for `top.sheaves.stalks.proof`: what the germs know about sections and morphisms. -/

namespace Arche.Lessons.Sheaves.Stalks
open TopologicalSpace

variable {X : Type} [TopologicalSpace X] {F G : Presheaf X}

/-- Step 1. Part (a): each `x` has a neighbourhood on which `s` and `t` agree, and these
neighbourhoods cover `U`. -/
lemma eq_of_germ (hF : F.IsSheaf) {U : Opens X} {s t : F.sec U}
    (h : ∀ (x : X) (hx : x ∈ U), F.germ hx s = F.germ hx t) : s = t := by
  have h' : ∀ x : U, ∃ (W : Opens X) (_ : x.1 ∈ W) (k : W ≤ U), F.res k s = F.res k t := by
    intro x
    obtain ⟨W, hx, k, _, e⟩ := (F.germ_eq_iff _ _ _ _).1 (h x.1 x.2)
    exact ⟨W, hx, k, e⟩
  choose W hx hW e using h'
  exact hF.ext hW (fun x hxU => Opens.mem_iSup.2 ⟨⟨x, hxU⟩, hx _⟩) e

/-- Step 2, part (b), first direction. -/
lemma app_injective (hF : F.IsSheaf) (φ : Hom F G) (h : ∀ x, Function.Injective (φ.stalk x))
    (U : Opens X) : Function.Injective (φ.app U) := by
  rw [injective_iff_map_eq_zero]
  intro s hs
  refine eq_of_germ hF fun x hx => ?_
  apply h x
  rw [φ.stalk_germ, hs, map_zero, map_zero, map_zero]

/-- Step 2, part (b), second direction. -/
lemma stalk_injective (φ : Hom F G) (h : ∀ U, Function.Injective (φ.app U)) (x : X) :
    Function.Injective (φ.stalk x) := by
  rw [injective_iff_map_eq_zero]
  intro g hg
  obtain ⟨U, hx, s, rfl⟩ := F.exists_germ g
  rw [φ.stalk_germ, G.germ_eq_zero_iff] at hg
  obtain ⟨V, hV, k, e⟩ := hg
  rw [← φ.naturality, ← map_zero (φ.app V)] at e
  exact (F.germ_eq_zero_iff _ _).2 ⟨V, hV, k, h V e⟩

/-- Every section of `G` is locally an image: `φ` is *surjective*. -/
def LocallySurjective (φ : Hom F G) : Prop :=
  ∀ (U : Opens X) (t : G.sec U), ∃ (ι : Type) (W : ι → Opens X) (hW : ∀ i, W i ≤ U),
    U = ⨆ i, W i ∧ ∀ i, ∃ s : F.sec (W i), φ.app (W i) s = G.res (hW i) t

/-- `t_x = φ_x(s_x)` means `t = φ(s)` on a neighbourhood of `x`. -/
lemma mem_range_stalk (φ : Hom F G) {x : X} {U : Opens X} (hx : x ∈ U) (t : G.sec U) :
    (∃ g, φ.stalk x g = G.germ hx t) ↔ ∃ (W : Opens X) (_ : x ∈ W) (h : W ≤ U) (s : F.sec W),
      φ.app W s = G.res h t := by
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨V, hV, s, rfl⟩ := F.exists_germ g
    rw [φ.stalk_germ, G.germ_eq_iff] at hg
    obtain ⟨W, hW, h, k, e⟩ := hg
    exact ⟨W, hW, k, F.res h s, by rw [φ.naturality, e]⟩
  · rintro ⟨W, hW, h, s, e⟩
    exact ⟨F.germ hW s, by rw [φ.stalk_germ, e, G.germ_res]⟩

/-- Step 2, part (c). -/
lemma stalk_surjective_iff (φ : Hom F G) :
    (∀ x, Function.Surjective (φ.stalk x)) ↔ LocallySurjective φ := by
  constructor
  · intro h U t
    choose W hx hW s e using fun x : U => (mem_range_stalk φ x.2 t).1 (h x.1 _)
    exact ⟨U, W, hW, le_antisymm (fun x hxU => Opens.mem_iSup.2 ⟨⟨x, hxU⟩, hx _⟩) (iSup_le hW),
      fun i => ⟨s i, e i⟩⟩
  · intro h x g
    obtain ⟨U, hx, t, rfl⟩ := G.exists_germ g
    obtain ⟨ι, W, hW, hU, H⟩ := h U t
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (show x ∈ ⨆ i, W i from hU ▸ hx)
    obtain ⟨s, hs⟩ := H i
    exact (mem_range_stalk φ hx t).2 ⟨W i, hi, hW i, s, hs⟩

/-- Step 3, part (d). The local preimages agree on the intersections by (b), so they are glued. -/
lemma app_bijective (hF : F.IsSheaf) (hG : G.IsSheaf) (φ : Hom F G)
    (h : ∀ x, Function.Bijective (φ.stalk x)) (U : Opens X) : Function.Bijective (φ.app U) := by
  have inj := app_injective hF φ fun x => (h x).1
  refine ⟨inj U, fun t => ?_⟩
  obtain ⟨ι, W, hW, hU, H⟩ := (stalk_surjective_iff φ).1 (fun x => (h x).2) U t
  choose s hs using H
  obtain ⟨r, hr⟩ := hF.glue hW hU.le s fun i j => inj _ (by
    rw [φ.naturality, φ.naturality, hs, hs, G.res_res, G.res_res])
  exact ⟨r, hG.ext hW hU.le fun i => by rw [← φ.naturality, hr, hs]⟩

/-- `φ` has an inverse morphism. -/
def IsIso (φ : Hom F G) : Prop :=
  ∃ ψ : Hom G F, ψ.comp φ = Hom.id F ∧ φ.comp ψ = Hom.id G

/-- A morphism has an inverse iff it is bijective on all sections. -/
lemma isIso_iff (φ : Hom F G) : IsIso φ ↔ ∀ U, Function.Bijective (φ.app U) := by
  constructor
  · rintro ⟨ψ, h1, h2⟩ U
    exact Function.bijective_iff_has_inverse.2 ⟨ψ.app U,
      fun s => congrArg (fun χ : Hom F F => χ.app U s) h1,
      fun s => congrArg (fun χ : Hom G G => χ.app U s) h2⟩
  · intro h
    let e := fun U => AddEquiv.ofBijective (φ.app U) (h U)
    have he : ∀ U s, φ.app U ((e U).symm s) = s := fun U s => (e U).apply_symm_apply s
    refine ⟨⟨fun U => ((e U).symm : G.sec U →+ F.sec U), fun {U V} k s => ?_⟩, ?_, ?_⟩
    · apply (h V).1
      rw [φ.naturality]
      exact (he V _).trans (congrArg _ (he U s).symm)
    · exact Hom.ext' fun U s => (e U).symm_apply_apply s
    · exact Hom.ext' fun U s => he U s

/-- Certifies `top.sheaves.stalks.proof`: the parts (a) to (d) for a morphism `φ : F → G` of sheaves
of abelian groups on `X`. -/
theorem certify (hF : F.IsSheaf) (hG : G.IsSheaf) (φ : Hom F G) :
    (∀ (U : Opens X) (s t : F.sec U),
      (∀ (x : X) (hx : x ∈ U), F.germ hx s = F.germ hx t) → s = t) ∧
    ((∀ x, Function.Injective (φ.stalk x)) ↔ ∀ U, Function.Injective (φ.app U)) ∧
    ((∀ x, Function.Surjective (φ.stalk x)) ↔ LocallySurjective φ) ∧
    ((∀ x, Function.Bijective (φ.stalk x)) ↔ IsIso φ) ∧
    (IsIso φ ↔ ∀ U, Function.Bijective (φ.app U)) := by
  refine ⟨fun U s t => eq_of_germ hF, ⟨app_injective hF φ, stalk_injective φ⟩,
    stalk_surjective_iff φ, ?_, isIso_iff φ⟩
  rw [isIso_iff]
  refine ⟨app_bijective hF hG φ, fun h x => ⟨stalk_injective φ (fun U => (h U).1) x, fun g => ?_⟩⟩
  obtain ⟨U, hx, t, rfl⟩ := G.exists_germ g
  obtain ⟨s, rfl⟩ := (h U).2 t
  exact ⟨F.germ hx s, rfl⟩

end Arche.Lessons.Sheaves.Stalks
