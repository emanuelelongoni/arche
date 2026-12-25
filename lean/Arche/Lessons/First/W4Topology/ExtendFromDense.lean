import Arche.Lessons.First.W4Topology.Uniformities
import Arche.Lessons.First.W4Topology.Diagonals
import Arche.Lessons.First.W4Topology.Subspaces

set_option autoImplicit false

/-! A uniformly continuous map from a dense subset to a complete Hausdorff uniform space extends.
The definitions are those of `top.filters.complete`. Mathlib's uniform spaces, its Cauchy filters
and its extension theorems are not used. -/

namespace Arche.Lessons.First.W4Topology.ExtendFromDense

open Topology Neighbourhoods Uniformities

variable {X Z : Type*}

/-- A filter converges to `x` if every open set that contains `x` belongs to it. -/
def ConvergesTo (t : TopologicalSpace X) (F : Filter X) (x : X) : Prop :=
  ∀ U : Set X, IsOpen[t] U → x ∈ U → U ∈ F

theorem ConvergesTo.nbhd {t : TopologicalSpace X} {F : Filter X} {x : X} (h : ConvergesTo t F x)
    {N : Set X} (hN : IsNbhd t x N) : N ∈ F := by
  obtain ⟨U, hU, hx, hUN⟩ := hN
  exact Filter.mem_of_superset (h U hU hx) hUN

/-- A Cauchy filter: proper, with an `E`-small member for every entourage `E`. -/
def IsCauchy (𝒰 : Uniformity X) (F : Filter X) : Prop :=
  ∅ ∉ F ∧ ∀ E ∈ 𝒰.ent, ∃ A ∈ F, A ×ˢ A ⊆ E

/-- Every Cauchy filter converges. -/
def IsComplete (𝒰 : Uniformity X) : Prop :=
  ∀ F : Filter X, IsCauchy 𝒰 F → ∃ x, ConvergesTo 𝒰.top F x

/-- A proper filter has at most one limit in a Hausdorff space. -/
theorem limit_unique {t : TopologicalSpace X} (hT : @T2Space X t) {F : Filter X} (hF : ∅ ∉ F)
    {x y : X} (hx : ConvergesTo t F x) (hy : ConvergesTo t F y) : x = y := by
  by_contra hne
  obtain ⟨U, V, hU, hV, hxU, hyV, hd⟩ := (@t2Space_iff X t).1 hT hne
  exact hF (hd.inter_eq ▸ Filter.inter_mem (hx U hU hxU) (hy V hV hyV))

/-- The uniformity of a subset `D`: its entourages are the sets `E ∩ (D × D)`. -/
def sub (𝒰 : Uniformity X) (D : Set X) : Uniformity D where
  ent :=
    { sets := {F | ∃ E ∈ 𝒰.ent, F = {p : D × D | ((p.1 : X), (p.2 : X)) ∈ E}}
      univ_sets := ⟨Set.univ, Filter.univ_mem, rfl⟩
      sets_of_superset := by
        rintro _ G ⟨E, hE, rfl⟩ hG
        refine ⟨E ∪ {q | ∃ p ∈ G, q = ((p.1 : X), (p.2 : X))},
          Filter.mem_of_superset hE Set.subset_union_left, ?_⟩
        ext p
        constructor
        · exact fun hp => Or.inr ⟨p, hp, rfl⟩
        · rintro (hp | ⟨q, hq, he⟩)
          · exact hG hp
          · obtain ⟨h1, h2⟩ := Prod.mk.inj he
            have : p = q := Prod.ext (Subtype.ext h1) (Subtype.ext h2)
            exact this ▸ hq
      inter_sets := by
        rintro _ _ ⟨E, hE, rfl⟩ ⟨E', hE', rfl⟩
        exact ⟨E ∩ E', Filter.inter_mem hE hE', rfl⟩ }
  refl := by
    rintro _ ⟨E, hE, rfl⟩ x
    exact 𝒰.refl E hE x
  symm := by
    rintro _ ⟨E, hE, rfl⟩
    exact ⟨inv E, 𝒰.symm E hE, rfl⟩
  half := by
    rintro _ ⟨E, hE, rfl⟩
    obtain ⟨C, hC, hCE⟩ := 𝒰.half E hE
    exact ⟨_, ⟨C, hC, rfl⟩, fun p ⟨y, h1, h2⟩ => hCE ⟨y, h1, h2⟩⟩

/-- The topology of the uniformity of a subset is the subspace topology. For an open set `V` of `D`
the open set of `X` is the set of all `y` with `E[y] ∩ D ⊆ V` for some entourage `E`. -/
theorem top_sub (𝒰 : Uniformity X) (D : Set X) :
    (sub 𝒰 D).top = Subspaces.subspaceTopology 𝒰.top D := by
  let := 𝒰.top
  rw [Subspaces.subspaceTopology_eq]
  apply TopologicalSpace.ext
  funext V
  refine propext ⟨fun hV => ?_, ?_⟩
  · refine isOpen_induced_iff.2
      ⟨{y | ∃ E ∈ 𝒰.ent, ∀ d : D, (d : X) ∈ at' E y → d ∈ V}, ?_, ?_⟩
    · rintro y ⟨E, hE, hEV⟩
      obtain ⟨C, hC, hCE⟩ := 𝒰.half E hE
      exact ⟨C, hC, fun z hz => ⟨C, hC, fun d hd => hEV d (hCE ⟨z, hz, hd⟩)⟩⟩
    · ext d
      constructor
      · rintro ⟨E, hE, hEV⟩
        exact hEV d (𝒰.refl E hE d)
      · intro hd
        obtain ⟨_, ⟨E, hE, rfl⟩, hEV⟩ := hV d hd
        exact ⟨E, hE, fun d' hd' => hEV hd'⟩
  · intro hV
    obtain ⟨U, hU, rfl⟩ := isOpen_induced_iff.1 hV
    intro d hd
    obtain ⟨E, hE, hEU⟩ := hU d hd
    exact ⟨_, ⟨E, hE, rfl⟩, fun d' hd' => hEU hd'⟩

/-- `D` is dense: every nonempty open set contains a point of `D`. -/
def IsDense (t : TopologicalSpace X) (D : Set X) : Prop :=
  ∀ U : Set X, IsOpen[t] U → U.Nonempty → ∃ d ∈ D, d ∈ U

theorem IsDense.nbhd {t : TopologicalSpace X} {D : Set X} (h : IsDense t D) {x : X} {N : Set X}
    (hN : IsNbhd t x N) : ∃ d : D, (d : X) ∈ N := by
  obtain ⟨U, hU, hx, hUN⟩ := hN
  obtain ⟨d, hd, hdU⟩ := h U hU ⟨x, hx⟩
  exact ⟨⟨d, hd⟩, hUN hdU⟩

theorem nbhd_inter {t : TopologicalSpace X} {x : X} {N N' : Set X} (h : IsNbhd t x N)
    (h' : IsNbhd t x N') : IsNbhd t x (N ∩ N') :=
  (threeRules_nbhd t).inter x N h N' h'

/-- The sets `f(N ∩ D)`, where `N` is a neighbourhood of `x`. -/
def valueSets (t : TopologicalSpace X) {D : Set X} (f : D → Z) (x : X) : Set (Set Z) :=
  {S | ∃ N, IsNbhd t x N ∧ S = f '' {d | (d : X) ∈ N}}

/-- Step 1: these sets form a filter base. -/
theorem isFilterBase_values {t : TopologicalSpace X} {D : Set X} (hD : IsDense t D) (f : D → Z)
    (x : X) : IsFilterBase (valueSets t f x) where
  nonempty := ⟨_, Set.univ, ⟨Set.univ, t.isOpen_univ, trivial, subset_rfl⟩, rfl⟩
  sets := by
    rintro _ ⟨N, hN, rfl⟩
    obtain ⟨d, hd⟩ := hD.nbhd hN
    exact ⟨f d, d, hd, rfl⟩
  inter := by
    rintro _ ⟨N, hN, rfl⟩ _ ⟨N', hN', rfl⟩
    refine ⟨_, ⟨N ∩ N', nbhd_inter hN hN', rfl⟩, ?_⟩
    rintro _ ⟨d, hd, rfl⟩
    exact ⟨⟨d, hd.1, rfl⟩, ⟨d, hd.2, rfl⟩⟩

/-- The filter of the values of `f` near `x`. -/
def values {t : TopologicalSpace X} {D : Set X} (hD : IsDense t D) (f : D → Z) (x : X) :
    Filter Z := generated _ (isFilterBase_values hD f x)

theorem mem_values {t : TopologicalSpace X} {D : Set X} (hD : IsDense t D) (f : D → Z) (x : X)
    (S : Set Z) : S ∈ values hD f x ↔ ∃ N, IsNbhd t x N ∧ ∀ d : D, (d : X) ∈ N → f d ∈ S := by
  constructor
  · rintro ⟨_, ⟨N, hN, rfl⟩, hS⟩
    exact ⟨N, hN, fun d hd => hS ⟨d, hd, rfl⟩⟩
  · rintro ⟨N, hN, hS⟩
    exact ⟨_, ⟨N, hN, rfl⟩, Set.image_subset_iff.2 hS⟩

theorem values_proper {t : TopologicalSpace X} {D : Set X} (hD : IsDense t D) (f : D → Z) (x : X) :
    ∅ ∉ values hD f x := by
  rintro ⟨B, hB, hs⟩
  obtain ⟨z, hz⟩ := (isFilterBase_values hD f x).sets B hB
  exact hs hz

section

variable {𝒰 : Uniformity X} {𝒱 : Uniformity Z} {D : Set X} {f : D → Z}

/-- Uniform continuity on `D` in terms of entourages of `X`. -/
theorem exists_degree (hf : UCont (sub 𝒰 D) 𝒱 f) {E : Set (Z × Z)} (hE : E ∈ 𝒱.ent) :
    ∃ A ∈ 𝒰.ent, ∀ d d' : D, ((d : X), (d' : X)) ∈ A → (f d, f d') ∈ E := by
  obtain ⟨A, hA, h⟩ := hf E hE
  exact ⟨A, hA, fun d d' hd =>
    h.ge (show (d, d') ∈ {p : D × D | ((p.1 : X), (p.2 : X)) ∈ A} from hd)⟩

/-- Step 1: the filter of the values near `x` is a Cauchy filter, because `f(B[x] ∩ D)` is
`E`-small. -/
theorem isCauchy_values (hD : IsDense 𝒰.top D) (hf : UCont (sub 𝒰 D) 𝒱 f) (x : X) :
    IsCauchy 𝒱 (values hD f x) := by
  refine ⟨values_proper hD f x, fun E hE => ?_⟩
  obtain ⟨A, hA, hAE⟩ := exists_degree hf hE
  obtain ⟨B, hB, hsymm, hBA⟩ := 𝒰.symm_half hA
  refine ⟨f '' {d | (d : X) ∈ at' B x}, ⟨_, ⟨_, isNbhd_at 𝒰 hB x, rfl⟩, subset_rfl⟩, ?_⟩
  rintro ⟨_, _⟩ ⟨⟨d, hd, rfl⟩, ⟨d', hd', rfl⟩⟩
  exact hAE d d' (hBA _ x _ (hsymm _ _ hd) hd')

/-- Step 1: the filter converges to exactly one point. -/
theorem existsUnique_limit (hD : IsDense 𝒰.top D) (hc : IsComplete 𝒱) (hT : @T2Space Z 𝒱.top)
    (hf : UCont (sub 𝒰 D) 𝒱 f) (x : X) : ∃! z, ConvergesTo 𝒱.top (values hD f x) z := by
  obtain ⟨z, hz⟩ := hc _ (isCauchy_values hD hf x)
  exact ⟨z, hz, fun y hy => limit_unique hT (values_proper hD f x) hy hz⟩

/-- Step 2: for `x ∈ D` the filter converges to `f x`, because `f` is continuous and the sets
`N ∩ D` are the neighbourhoods of `x` in `D`. -/
theorem converges_on (hD : IsDense 𝒰.top D) (hf : UCont (sub 𝒰 D) 𝒱 f) (d : D) :
    ConvergesTo 𝒱.top (values hD f d) (f d) := by
  intro V hV hd
  have h : IsOpen[(sub 𝒰 D).top] (f ⁻¹' V) :=
    (@continuous_def _ _ (sub 𝒰 D).top 𝒱.top f).1 hf.continuous V hV
  let := 𝒰.top
  rw [top_sub, Subspaces.subspaceTopology_eq] at h
  obtain ⟨U, hU, hUV⟩ := isOpen_induced_iff.1 h
  exact (mem_values hD f d V).2 ⟨U, ⟨U, hU, hUV.ge hd, subset_rfl⟩, fun d' hd' => hUV.le hd'⟩

/-- Step 3: the third rule twice. There is a symmetric entourage `C` with `C ∘ C ∘ C ⊆ E`. -/
theorem third (𝒲 : Uniformity X) {E : Set (X × X)} (hE : E ∈ 𝒲.ent) :
    ∃ C ∈ 𝒲.ent, (∀ x y, (x, y) ∈ C → (y, x) ∈ C) ∧
      ∀ x y z w, (x, y) ∈ C → (y, z) ∈ C → (z, w) ∈ C → (x, w) ∈ E := by
  obtain ⟨B, hB, _, hBE⟩ := 𝒲.symm_half hE
  obtain ⟨C, hC, hsymm, hCB⟩ := 𝒲.symm_half hB
  exact ⟨C, hC, hsymm, fun x y z w h1 h2 h3 =>
    hBE x z w (hCB x y z h1 h2) (hCB z w w h3 (𝒲.refl C hC w))⟩

/-- Step 3: a map that sends each `x` to a limit of the values near `x` is uniformly continuous. -/
theorem ucont_limit (hD : IsDense 𝒰.top D) (hf : UCont (sub 𝒰 D) 𝒱 f) {F : X → Z}
    (hF : ∀ x, ConvergesTo 𝒱.top (values hD f x) (F x)) : UCont 𝒰 𝒱 F := by
  intro E hE
  obtain ⟨C, hC, hCsymm, hCE⟩ := third 𝒱 hE
  obtain ⟨A, hA, hAC⟩ := exists_degree hf hC
  obtain ⟨B, hB, hBsymm, hBA⟩ := third 𝒰 hA
  have key : ∀ x, ∃ d : D, (x, (d : X)) ∈ B ∧ (F x, f d) ∈ C := by
    intro x
    obtain ⟨N, hN, hNC⟩ := (mem_values hD f x _).1 ((hF x).nbhd (isNbhd_at 𝒱 hC (F x)))
    obtain ⟨d, hdN, hdB⟩ := hD.nbhd (nbhd_inter hN (isNbhd_at 𝒰 hB x))
    exact ⟨d, hdB, hNC d hdN⟩
  refine Filter.mem_of_superset hB ?_
  rintro ⟨x, x'⟩ hx
  obtain ⟨d, hd, hFd⟩ := key x
  obtain ⟨d', hd', hFd'⟩ := key x'
  have h1 : ((d : X), (d' : X)) ∈ A := hBA _ x x' _ (hBsymm _ _ hd) hx hd'
  exact hCE _ (f d) (f d') _ hFd (hAC d d' h1) (hCsymm _ _ hFd')

end

/-- Certifies `top.filters.extend.proof`: a uniformly continuous map from a dense subset `D` of a
uniform space to a complete uniform space that is a Hausdorff space has exactly one continuous
extension, and this extension is uniformly continuous. The uniformity of `D` gives the subspace
topology. -/
theorem extend (𝒰 : Uniformity X) (𝒱 : Uniformity Z) (D : Set X) (hD : IsDense 𝒰.top D)
    (hc : IsComplete 𝒱) (hT : @T2Space Z 𝒱.top) (f : D → Z) (hf : UCont (sub 𝒰 D) 𝒱 f) :
    (∃! F : X → Z, Continuous[𝒰.top, 𝒱.top] F ∧ ∀ d : D, F d = f d) ∧
    (∀ F : X → Z, Continuous[𝒰.top, 𝒱.top] F → (∀ d : D, F d = f d) → UCont 𝒰 𝒱 F) ∧
    (sub 𝒰 D).top = Subspaces.subspaceTopology 𝒰.top D := by
  -- Step 1
  choose F hF hFu using existsUnique_limit hD hc hT hf
  -- Step 2
  have hext : ∀ d : D, F d = f d := fun d => (hFu d (f d) (converges_on hD hf d)).symm
  -- Step 3
  have huc : UCont 𝒰 𝒱 F := ucont_limit hD hf hF
  -- Step 4
  have huniq : ∀ G : X → Z, Continuous[𝒰.top, 𝒱.top] G → (∀ d : D, G d = f d) → G = F := by
    intro G hG hGf
    let := 𝒰.top
    let := 𝒱.top
    have := hT
    exact Diagonals.eq_of_agree hG huc.continuous hD
      fun d hd => (hGf ⟨d, hd⟩).trans (hext ⟨d, hd⟩).symm
  exact ⟨⟨F, ⟨huc.continuous, hext⟩, fun G hG => huniq G hG.1 hG.2⟩,
    fun G hG hGf => huniq G hG hGf ▸ huc, top_sub 𝒰 D⟩

end Arche.Lessons.First.W4Topology.ExtendFromDense
