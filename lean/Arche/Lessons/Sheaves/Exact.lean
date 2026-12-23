import Arche.Lessons.Sheaves.Stalks
import Arche.Lessons.Sheaves.Cech

/-! Certificate for `top.sheaves.exact.proof`: sections of a short exact sequence of sheaves, and
the obstruction class of a section that lifts on the members of a cover. -/

namespace Arche.Lessons.Sheaves.Exact
open TopologicalSpace

variable {X : Type} [TopologicalSpace X] {F G H : Presheaf X}

/-- `0 → F → G → H → 0` is exact: it is exact on every stalk. -/
structure ShortExact (i : Hom F G) (p : Hom G H) : Prop where
  inj : ∀ x, Function.Injective (i.stalk x)
  mid : ∀ x g, p.stalk x g = 0 ↔ ∃ f, i.stalk x f = g
  surj : ∀ x, Function.Surjective (p.stalk x)

variable {i : Hom F G} {p : Hom G H}

/-- `π ι = 0` on germs and so on sections. -/
lemma comp_zero (hH : H.IsSheaf) (e : ShortExact i p) {U : Opens X} (s : F.sec U) :
    p.app U (i.app U s) = 0 := by
  refine Stalks.eq_of_germ hH fun x hx => ?_
  rw [map_zero, ← p.stalk_germ, ← i.stalk_germ]
  exact (e.mid x _).2 ⟨_, rfl⟩

/-- Step 1: over every open `U` the sequence `0 → F(U) → G(U) → H(U)` is exact. -/
lemma sections_exact (hF : F.IsSheaf) (hG : G.IsSheaf) (hH : H.IsSheaf) (e : ShortExact i p)
    (U : Opens X) : Function.Injective (i.app U) ∧
      ∀ g : G.sec U, p.app U g = 0 ↔ ∃ f, i.app U f = g := by
  have inj := Stalks.app_injective hF i e.inj
  refine ⟨inj U, fun g => ⟨fun hg => ?_, ?_⟩⟩
  · -- each germ of `g` comes from `F`, so `g` is locally an image
    have h : ∀ x : U, ∃ (W : Opens X) (_ : x.1 ∈ W) (h : W ≤ U) (s : F.sec W),
        i.app W s = G.res h g := fun x =>
      (Stalks.mem_range_stalk i x.2 g).1 ((e.mid x.1 _).1 (by rw [p.stalk_germ, hg, map_zero]))
    choose W hx hW s hs using h
    have hU : U ≤ ⨆ x, W x := fun x hxU => Opens.mem_iSup.2 ⟨⟨x, hxU⟩, hx _⟩
    obtain ⟨r, hr⟩ := hF.glue hW hU s fun a b => inj _ (by
      rw [i.naturality, i.naturality, hs, hs, G.res_res, G.res_res])
    exact ⟨r, hG.ext hW hU fun x => by rw [← i.naturality, hr, hs]⟩
  · rintro ⟨f, rfl⟩
    exact comp_zero hH e f

variable {m : ℕ} {U : Fin m → Opens X}

/-- `g` is a family of lifts of `h` over the members of the cover. -/
def Lifts (p : Hom G H) (U : Fin m → Opens X) (h : H.sec ⊤) (g : ∀ a, G.sec (U a)) : Prop :=
  ∀ a, p.app (U a) (g a) = H.res le_top h

/-- `ι(f_{ij}) = g_j - g_i` on `U_i ∩ U_j`. -/
def Compares (i : Hom F G) (g : ∀ a, G.sec (U a)) (f : Z1 F U) : Prop :=
  ∀ a b, i.app _ (f.1 a b) = G.res inf_le_right (g b) - G.res inf_le_left (g a)

/-- Step 2: there is exactly one such cocycle. -/
lemma exists_cocycle (hF : F.IsSheaf) (hG : G.IsSheaf) (hH : H.IsSheaf) (e : ShortExact i p)
    {h : H.sec ⊤} {g : ∀ a, G.sec (U a)} (hg : Lifts p U h g) : ∃! f : Z1 F U, Compares i g f := by
  have hd : ∀ a b, ∃ f, i.app (U a ⊓ U b) f = G.res inf_le_right (g b) - G.res inf_le_left (g a) :=
    fun a b => ((sections_exact hF hG hH e _).2 _).1 (by
      rw [map_sub, p.naturality, p.naturality, hg, hg, H.res_res, H.res_res, sub_self])
  choose f hf using hd
  refine ⟨⟨f, fun a b c => ?_⟩, hf, fun f' hf' => ?_⟩
  · apply (sections_exact hF hG hH e _).1
    rw [map_add, i.naturality, i.naturality, i.naturality, hf, hf, hf]
    simp only [map_sub, G.res_res]
    abel
  · apply Subtype.ext
    funext a b
    exact (sections_exact hF hG hH e _).1 ((hf' a b).trans (hf a b).symm)

/-- Step 2: other lifts are `g_i + ι(s_i)`, and `f_{ij}` changes by `s_j - s_i`. -/
lemma class_eq (hF : F.IsSheaf) (hG : G.IsSheaf) (hH : H.IsSheaf) (e : ShortExact i p)
    {h : H.sec ⊤} {g g' : ∀ a, G.sec (U a)} (hg : Lifts p U h g) (hg' : Lifts p U h g')
    {f f' : Z1 F U} (hf : Compares i g f) (hf' : Compares i g' f') :
    cls F U f' = cls F U f := by
  have hd : ∀ a, ∃ s, i.app (U a) s = g' a - g a := fun a =>
    ((sections_exact hF hG hH e _).2 _).1 (by rw [map_sub, hg, hg', sub_self])
  choose s hs using hd
  refine (cls_eq_iff f' f).2 ⟨s, fun a b => (sections_exact hF hG hH e _).1 ?_⟩
  rw [map_sub, map_sub, hf, hf', i.naturality, i.naturality, hs, hs, map_sub, map_sub]
  abel

/-- Step 3: `h` comes from `G(X)` iff the class is `0`. -/
lemma class_eq_zero_iff (hF : F.IsSheaf) (hG : G.IsSheaf) (hH : H.IsSheaf) (e : ShortExact i p)
    (hU : ⨆ a, U a = ⊤) {h : H.sec ⊤} {g : ∀ a, G.sec (U a)} (hg : Lifts p U h g)
    {f : Z1 F U} (hf : Compares i g f) : (∃ t : G.sec ⊤, p.app ⊤ t = h) ↔ cls F U f = 0 := by
  constructor
  · rintro ⟨t, rfl⟩
    -- take the restrictions of `t` as lifts, and the cocycle `0`
    rw [← map_zero (cls F U)]
    refine class_eq hF hG hH e (g := fun a => G.res le_top t) (fun a => p.naturality _ _) hg
      (fun a b => ?_) hf
    rw [G.res_res, G.res_res, sub_self]
    exact map_zero _
  · intro h0
    obtain ⟨s, hs⟩ := (cls_eq_zero_iff f).1 h0
    -- the sections `g_i - ι(s_i)` agree on the intersections
    obtain ⟨t, ht⟩ := hG.glue (fun a => (le_top : U a ≤ ⊤)) hU.ge
      (fun a => g a - i.app _ (s a)) fun a b => by
        have h1 := hf a b
        rw [hs, map_sub, i.naturality, i.naturality] at h1
        rw [map_sub, map_sub]
        rw [sub_eq_sub_iff_add_eq_add] at h1 ⊢
        rw [add_comm, h1, add_comm]
    refine ⟨t, hH.ext (fun a => (le_top : U a ≤ ⊤)) hU.ge fun a => ?_⟩
    rw [← p.naturality, ht, map_sub, comp_zero hH e, sub_zero, hg]

/-- Certifies `top.sheaves.exact.proof`: for a sequence `0 → F → G → H → 0` of sheaves that is exact
on stalks, (a) `0 → F(X) → G(X) → H(X)` is exact, and (b) for a finite open cover and `h ∈ H(X)`
with local lifts there is exactly one cocycle `f` with `ι(f_{ij}) = g_j - g_i`; its class `∂h` is the
same for all lifts, and `h` is the image of a section in `G(X)` iff `∂h = 0`. -/
theorem certify (hF : F.IsSheaf) (hG : G.IsSheaf) (hH : H.IsSheaf) (e : ShortExact i p) :
    (Function.Injective (i.app ⊤) ∧ ∀ g : G.sec ⊤, p.app ⊤ g = 0 ↔ ∃ f, i.app ⊤ f = g) ∧
    ∀ (m : ℕ) (U : Fin m → Opens X), ⨆ a, U a = ⊤ → ∀ h : H.sec ⊤, (∃ g, Lifts p U h g) →
      (∀ g, Lifts p U h g → ∃! f : Z1 F U, Compares i g f) ∧
      ∃! c : Sheaves.H F U 1, (∀ g f, Lifts p U h g → Compares i g f → cls F U f = c) ∧
        ((∃ t : G.sec ⊤, p.app ⊤ t = h) ↔ c = 0) := by
  refine ⟨sections_exact hF hG hH e ⊤, fun m U hU h ⟨g, hg⟩ =>
    ⟨fun g hg => exists_cocycle hF hG hH e hg, ?_⟩⟩
  obtain ⟨f, hf, -⟩ := exists_cocycle hF hG hH e hg
  exact ⟨cls F U f, ⟨fun g' f' hg' hf' => class_eq hF hG hH e hg hg' hf hf',
    class_eq_zero_iff hF hG hH e hU hg hf⟩, fun c hc => (hc.1 g f hg hf).symm⟩

end Arche.Lessons.Sheaves.Exact
