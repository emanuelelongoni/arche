import Arche.Lessons.Metrisation.StoneCech
import Mathlib.Order.Filter.Ultrafilter.Basic

/-! The space of ultrafilters on a set. Mathlib's topology on `Ultrafilter X`, its compactness and
its extension of maps are not used: `UF X` is a separate type with its own topology. -/
namespace Arche.Lessons.Metrisation.Ultrafilters
open Set Topology TopologicalSpace Filter
universe u v w

/-- The set of all ultrafilters on `X`. -/
def UF (X : Type u) : Type u := Ultrafilter X

variable {X : Type u}

/-- `hat A` is the set of all ultrafilters that contain `A`. -/
def hat (A : Set X) : Set (UF X) := {U | A ∈ (show Ultrafilter X from U)}

/-- The ultrafilter of all sets that contain `x`. -/
def e (x : X) : UF X := (pure x : Ultrafilter X)

/-- The topology that the sets `hat A` generate. -/
instance : TopologicalSpace (UF X) := generateFrom (range hat)

lemma mem_e {x : X} {A : Set X} : e x ∈ hat A ↔ x ∈ A := Iff.rfl

lemma hat_inter (A B : Set X) : hat A ∩ hat B = hat (A ∩ B) := by
  ext U
  exact (inter_mem_iff (f := ((show Ultrafilter X from U) : Filter X))).symm

lemma hat_univ : hat (univ : Set X) = univ := eq_univ_of_forall fun _ => univ_mem

lemma hat_compl (A : Set X) : (hat A)ᶜ = hat Aᶜ := by
  ext U
  exact (Ultrafilter.compl_mem_iff_notMem (f := (show Ultrafilter X from U))).symm

/-- Step 1. The sets `hat A` are a basis of the topology. -/
theorem basis : IsTopologicalBasis (range (hat (X := X))) where
  exists_subset_inter := by
    rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩ U hU
    exact ⟨hat (A ∩ B), ⟨_, rfl⟩, hat_inter A B ▸ hU, (hat_inter A B).ge⟩
  sUnion_eq := eq_univ_of_univ_subset
    (hat_univ (X := X) ▸ subset_sUnion_of_mem ⟨univ, rfl⟩)
  eq_generateFrom := rfl

theorem clopen (A : Set X) : IsClopen (hat A) := by
  refine ⟨⟨?_⟩, basis.isOpen ⟨A, rfl⟩⟩
  rw [hat_compl]
  exact basis.isOpen ⟨_, rfl⟩

instance : T2Space (UF X) := by
  refine ⟨fun U V ne => ?_⟩
  obtain ⟨A, hU, hV⟩ : ∃ A : Set X, U ∈ hat A ∧ V ∉ hat A := by
    by_contra! h
    refine ne (Ultrafilter.ext fun A => ⟨h A, fun hV => ?_⟩)
    by_contra hU
    have : U ∈ hat Aᶜ := hat_compl A ▸ hU
    exact (hat_compl A ▸ h _ this : V ∈ (hat A)ᶜ) hV
  exact ⟨hat A, hat Aᶜ, (clopen A).isOpen, (clopen _).isOpen, hU, hat_compl A ▸ hV,
    hat_compl A ▸ disjoint_compl_right⟩

/-- Step 1, compactness, for coverings by basic sets. -/
theorem basicCover (J : Set (Set X)) (cover : ∀ U : UF X, ∃ A ∈ J, U ∈ hat A) :
    ∃ T : Set (Set X), T.Finite ∧ T ⊆ J ∧ ∀ U : UF X, ∃ A ∈ T, U ∈ hat A := by
  by_contra! no
  obtain ⟨V, hV⟩ := Ultrafilter.exists_ultrafilter_of_finite_inter_nonempty (compl '' J) (by
    intro T hT
    by_contra empty
    obtain ⟨U, hU⟩ := no (compl '' (T : Set (Set X))) (T.finite_toSet.image _) (by
      rintro _ ⟨B, hB, rfl⟩
      obtain ⟨A, hA, rfl⟩ := hT hB
      rwa [compl_compl])
    have all : ⋃₀ (compl '' (T : Set (Set X))) = univ := by
      rw [← compl_sInter, not_nonempty_iff_eq_empty.mp empty, compl_empty]
    obtain ⟨A, hA, hUA⟩ := (Ultrafilter.finite_sUnion_mem_iff
      (f := (show Ultrafilter X from U)) (T.finite_toSet.image compl)).mp (all ▸ univ_mem)
    exact hU A hA hUA)
  obtain ⟨A, hA, hVA⟩ := cover V
  have : (V : UF X) ∈ (hat A)ᶜ := hat_compl A ▸ hV ⟨A, hA, rfl⟩
  exact this hVA

instance : CompactSpace (UF X) := by
  classical
  refine ⟨isCompact_of_finite_subcover fun {ι} W hW cover => ?_⟩
  obtain ⟨T, fin, hT, hc⟩ := basicCover {A : Set X | ∃ i, hat A ⊆ W i} (by
    intro U
    obtain ⟨i, hi⟩ := mem_iUnion.mp (cover (mem_univ U))
    obtain ⟨_, ⟨A, rfl⟩, hA, sub⟩ := basis.exists_subset_of_mem_open hi (hW i)
    exact ⟨A, ⟨i, sub⟩, hA⟩)
  choose i hi using hT
  have := fin.fintype
  refine ⟨Finset.univ.image fun A : T => i A.2, fun U _ => ?_⟩
  obtain ⟨A, hA, hU⟩ := hc U
  exact mem_iUnion₂.mpr ⟨i hA, Finset.mem_image.mpr ⟨⟨A, hA⟩, Finset.mem_univ _, rfl⟩, hi hA hU⟩

/-- Step 2. The points of the set. -/
theorem e_injective : Function.Injective (e (X := X)) := by
  intro x x' h
  have : e x' ∈ hat {x} := h ▸ mem_e.mpr rfl
  exact (mem_e.mp this).symm

theorem e_dense : DenseRange (e (X := X)) := by
  refine basis.dense_iff.mpr ?_
  rintro _ ⟨A, rfl⟩ ⟨U, hU⟩
  obtain ⟨x, hx⟩ := Ultrafilter.nonempty_of_mem (f := (show Ultrafilter X from U)) hU
  exact ⟨e x, hx, x, rfl⟩

theorem e_single (x : X) : {e x} = hat ({x} : Set X) := by
  ext U
  refine ⟨fun h => h ▸ mem_e.mpr rfl, fun h => ?_⟩
  have small (A : Set X) (hA : x ∈ A) : U ∈ hat A :=
    mem_of_superset (f := ((show Ultrafilter X from U) : Filter X)) h (singleton_subset_iff.mpr hA)
  refine Ultrafilter.ext fun A => ⟨fun hU => ?_, small A⟩
  by_contra hx
  exact (hat_compl A ▸ small Aᶜ hx : U ∈ (hat A)ᶜ) hU

theorem e_open (x : X) : IsOpen ({e x} : Set (UF X)) := e_single x ▸ (clopen _).isOpen

theorem e_embedding [TopologicalSpace X] [DiscreteTopology X] : IsEmbedding (e (X := X)) := by
  refine ⟨isInducing_iff_nhds.mpr fun x => ?_, e_injective⟩
  rw [(isOpen_singleton_iff_nhds_eq_pure (e x)).mp (e_open x), comap_pure, nhds_discrete]
  have : e ⁻¹' {e x} = ({x} : Set X) := by ext y; simp [e_injective.eq_iff]
  rw [this, principal_singleton]

variable {K : Type v} [TopologicalSpace K] [CompactSpace K] [T2Space K]

/-- Step 3. The image of an ultrafilter converges to exactly one point. -/
theorem limit (f : X → K) (U : UF X) :
    ∃! y, ∀ V : Set K, IsOpen V → y ∈ V → U ∈ hat (f ⁻¹' V) := by
  let F : Ultrafilter K := Ultrafilter.map f U
  obtain ⟨y, _, hy⟩ := isCompact_univ.ultrafilter_le_nhds F (by simp)
  refine ⟨y, fun V hV yV => hy (hV.mem_nhds yV), fun z hz => ?_⟩
  by_contra ne
  obtain ⟨V, W, hV, hW, zV, yW, d⟩ := t2_separation ne
  have both : U ∈ hat (f ⁻¹' V ∩ f ⁻¹' W) :=
    hat_inter _ _ ▸ ⟨hz V hV zV, hy (hW.mem_nhds yW)⟩
  obtain ⟨x, h1, h2⟩ := Ultrafilter.nonempty_of_mem (f := (show Ultrafilter X from U)) both
  exact disjoint_left.mp d h1 h2

/-- Step 4. Taking limits is a continuous extension of `f`. -/
theorem byLimits (f : X → K) :
    ∃ g : C(UF X, K), (∀ x, g (e x) = f x) ∧
      ∀ U, ∀ V : Set K, IsOpen V → g U ∈ V → U ∈ hat (f ⁻¹' V) := by
  choose g hg only using limit f
  have cont : Continuous g := by
    refine continuous_iff_continuousAt.mpr fun U V hV => ?_
    obtain ⟨V', sub, oV, yV⟩ := mem_nhds_iff.mp hV
    obtain ⟨W, W', oW, oW', yW, cW, d⟩ := Arche.Separation.pointCompact
      oV.isClosed_compl.isCompact (x := g U) (fun k => k yV)
    have close : closure W ⊆ V' := (closure_minimal (fun _ h => d.notMem_of_mem_left h)
      oW'.isClosed_compl).trans (compl_subset_comm.mp cW)
    refine Filter.mem_map.mpr <| mem_of_superset ((clopen (f ⁻¹' W)).isOpen.mem_nhds (hg U W oW yW))
      fun U' hU' => sub (close (mem_closure_iff.mpr fun N oN hN => ?_))
    have both : U' ∈ hat (f ⁻¹' N ∩ f ⁻¹' W) := hat_inter _ _ ▸ ⟨hg U' N oN hN, hU'⟩
    obtain ⟨x, hx⟩ := Ultrafilter.nonempty_of_mem (f := (show Ultrafilter X from U')) both
    exact ⟨f x, hx⟩
  exact ⟨⟨g, cont⟩, fun x => (only (e x) (f x) fun _ _ h => mem_e.mpr h).symm, hg⟩

omit [CompactSpace K] in
/-- Two continuous extensions agree on the dense set of the points `e x`. -/
theorem same {f : X → K} {g h : C(UF X, K)} (hg : ∀ x, g (e x) = f x)
    (hh : ∀ x, h (e x) = f x) : h = g :=
  ContinuousMap.coe_injective (e_dense.equalizer h.continuous g.continuous
    (funext fun x => (hh x).trans (hg x).symm))

theorem extension (f : X → K) : ∃! g : C(UF X, K), ∀ x, g (e x) = f x := by
  obtain ⟨g, hg, _⟩ := byLimits f
  exact ⟨g, hg, fun _ hh => same hg hh⟩

/-- The value of the continuous extension is the limit of Step 3. -/
theorem extension_value (f : X → K) (g : C(UF X, K)) (hg : ∀ x, g (e x) = f x) (U : UF X) (y : K) :
    g U = y ↔ ∀ V : Set K, IsOpen V → y ∈ V → U ∈ hat (f ⁻¹' V) := by
  obtain ⟨g', hg', lim⟩ := byLimits f
  obtain rfl := same hg' hg
  exact ⟨fun h => h ▸ lim U, (limit f U).unique (lim U)⟩

/-- A discrete space is completely regular. -/
theorem discreteCR [TopologicalSpace X] [DiscreteTopology X] : CompletelyRegular.CR X := by
  classical
  refine ⟨fun _ => isClosed_discrete _, fun A _ x hx =>
    ⟨⟨fun y => if y ∈ A then 0 else 1, continuous_of_discreteTopology⟩, by simp [hx],
      fun y hy => by simp [hy]⟩⟩

/-- `top.metrisation.ultrafilters.proof`. Parts (a), (b), (c), and the comparison with the
Stone–Čech compactification of the discrete space `X`. -/
theorem ultrafilters (X : Type u) :
    (IsTopologicalBasis (range (hat (X := X))) ∧ (∀ A : Set X, IsClopen (hat A)) ∧
      CompactSpace (UF X) ∧ T2Space (UF X)) ∧
    (Function.Injective (e (X := X)) ∧ DenseRange (e (X := X)) ∧
      (∀ x : X, IsOpen ({e x} : Set (UF X))) ∧
      ∀ [TopologicalSpace X] [DiscreteTopology X], IsEmbedding (e (X := X))) ∧
    (∀ (K : Type v) [TopologicalSpace K] [CompactSpace K] [T2Space K] (f : X → K),
      (∃! g : C(UF X, K), ∀ x, g (e x) = f x) ∧
      ∀ g : C(UF X, K), (∀ x, g (e x) = f x) → ∀ (U : UF X) (y : K),
        g U = y ↔ ∀ V : Set K, IsOpen V → y ∈ V → U ∈ hat (f ⁻¹' V)) ∧
    ∀ [TopologicalSpace X] [DiscreteTopology X],
      ∃! h : StoneCech.Beta X ≃ₜ UF X, ∀ x, h (StoneCech.unit x) = e x :=
  ⟨⟨basis, clopen, inferInstance, inferInstance⟩,
    ⟨e_injective, e_dense, e_open, e_embedding⟩,
    fun _ _ _ _ f => ⟨extension f, extension_value f⟩,
    StoneCech.unique ⟨e, continuous_of_discreteTopology⟩
      (fun _ _ _ _ f => extension f) (fun _ _ _ _ f => extension f)⟩

end Arche.Lessons.Metrisation.Ultrafilters
