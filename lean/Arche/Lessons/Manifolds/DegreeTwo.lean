import Arche.Lessons.Manifolds.SegmentParity
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-! The degree modulo two of a proper smooth map between manifolds of the same dimension. Step 1
of the proof is in `CurveParity`, step 2 in `SegmentParity`. -/

open Set Filter Topology TauCeti Metric
open scoped Manifold ContDiff

namespace Arche.Lessons.Manifolds.DegreeTwo

/-- The preimage of each compact set is compact. -/
def Proper {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y) : Prop :=
  ∀ K : Set Y, IsCompact K → IsCompact (f ⁻¹' K)

variable {E H M E' H' N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SecondCountableTopology M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J ∞ N] [T2Space N] [SecondCountableTopology N]
  {f : M → N}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [SecondCountableTopology M]
  [IsManifold I ∞ M] [IsManifold J ∞ N] [SecondCountableTopology N] [J.Boundaryless] in
theorem isProperMap (hf : ContMDiff I J ∞ f) (hp : Proper f) : IsProperMap f := by
  have : LocallyCompactSpace N := Manifold.locallyCompact_of_finiteDimensional J
  exact isProperMap_iff_isCompact_preimage.mpr ⟨hf.continuous, fun K hK => hp K hK⟩

omit [SecondCountableTopology M] [SecondCountableTopology N] [J.Boundaryless] in
/-- The stack of records: near a regular value all values are regular, with equally many
solutions. -/
theorem records (hdim : Module.finrank ℝ E = Module.finrank ℝ E') (hf : ContMDiff I J ∞ f)
    (hp : Proper f) {y : N} (hy : IsRegularValue I J f y) :
    ∀ᶠ y' in 𝓝 y, IsRegularValue I J f y' ∧ (f ⁻¹' {y'}).ncard = (f ⁻¹' {y}).ncard := by
  have pf := isProperMap hf hp
  by_cases hr : y ∈ range f
  · obtain ⟨t, ht, sub, -, -⟩ :=
      hy.exists_trivialization_contMDiffOn_symm hdim hf (by simp) pf hr
    filter_upwards [t.open_baseSet.mem_nhds ht] with y' hy'
    refine ⟨sub hy', ?_⟩
    exact Nat.card_congr (t.preimageSingletonHomeomorph hy').toEquiv
  · filter_upwards [pf.isClosedMap.isClosed_range.isOpen_compl.mem_nhds hr] with y' hy'
    refine ⟨isRegularValue_of_notMem_range hy', ?_⟩
    rw [preimage_singleton_eq_empty.mpr hy', preimage_singleton_eq_empty.mpr hr]

omit [SecondCountableTopology N] in
/-- Step 2: around each point of `N` there is the domain `V` of a chart whose image is a ball, and
the parity of the number of solutions is the same for all regular values in `V`. -/
theorem local_parity (hdim : Module.finrank ℝ E = Module.finrank ℝ E') (hf : ContMDiff I J ∞ f)
    (hp : Proper f) (p : N) : ∃ V, IsOpen V ∧ p ∈ V ∧ ∀ y₀ ∈ V, ∀ y₁ ∈ V,
      IsRegularValue I J f y₀ → IsRegularValue I J f y₁ →
        (Even (f ⁻¹' {y₀}).ncard ↔ Even (f ⁻¹' {y₁}).ncard) := by
  let A : E' ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E')) := toEuclidean
  let φ : N → EuclideanSpace ℝ (Fin (Module.finrank ℝ E')) := A ∘ extChartAt J p
  let ψ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E')) → N := (extChartAt J p).symm ∘ A.symm
  have nh : A.symm ⁻¹' (extChartAt J p).target ∈ 𝓝 (φ p) :=
    A.symm.continuous.continuousAt.preimage_mem_nhds (by
      simp only [φ, Function.comp, A.symm_apply_apply]
      exact extChartAt_target_mem_nhds p)
  obtain ⟨ρ, hρ, hB⟩ := Metric.mem_nhds_iff.mp nh
  set B := ball (φ p) ρ
  have src : (extChartAt J p).source = (chartAt H' p).source := extChartAt_source J p
  have cφ : ContMDiffOn J 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E'))) ∞ φ
      (chartAt H' p).source := A.contDiff.contMDiff.comp_contMDiffOn contMDiffOn_extChartAt
  have cψ : ContinuousOn ψ B := (continuousOn_extChartAt_symm p).comp A.symm.continuous.continuousOn hB
  let V : Set N := (chartAt H' p).source ∩ φ ⁻¹' B
  have oV : IsOpen V :=
    cφ.continuousOn.isOpen_inter_preimage (chartAt H' p).open_source isOpen_ball
  have l : LeftInvOn ψ φ V := fun y hy => by
    simp only [φ, ψ, Function.comp, A.symm_apply_apply]
    exact (extChartAt J p).left_inv (src ▸ hy.1)
  have r : LeftInvOn φ ψ B := fun y hy => by
    simp only [φ, ψ, Function.comp, (extChartAt J p).right_inv (hB hy), A.apply_symm_apply]
  have mψ : MapsTo ψ B V := fun y hy =>
    ⟨src ▸ (extChartAt J p).map_target (hB hy), mem_preimage.mpr ((r hy).symm ▸ hy)⟩
  have rφ : ∀ y ∈ V, IsRegularPoint J 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E'))) φ y := by
    intro y hy
    have : IsManifold J 1 N := .of_le (n := ∞) (by simp)
    refine (A.isRegularPoint _).comp (isRegularPoint_iff.mpr ?_)
    exact (isInvertible_mfderiv_extChartAt (src.symm ▸ hy.1)).surjective
  refine ⟨V, oV, ⟨mem_chart_source H' p, mem_preimage.mpr (mem_ball_self hρ)⟩,
    fun y₀ h₀ y₁ h₁ r₀ r₁ => ?_⟩
  -- replace `M` by the preimage of `V` and use the chart
  let M' : TopologicalSpace.Opens M := ⟨f ⁻¹' V, oV.preimage hf.continuous⟩
  let F : M' → EuclideanSpace ℝ (Fin (Module.finrank ℝ E')) := fun x => φ (f x)
  have sF : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E'))) ∞ F := fun x =>
    ContMDiffAt.comp (g := φ) (I' := J) x ((cφ _ x.2.1).contMDiffAt ((chartAt H' p).open_source.mem_nhds x.2.1))
      ((hf.comp contMDiff_subtypeVal) x)
  have fib {y : N} (hy : y ∈ V) : (Subtype.val '' (F ⁻¹' {φ y}) : Set M) = f ⁻¹' {y} := by
    ext x
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact l.injOn x.2 hy hx
    · intro hx
      exact ⟨⟨x, show f x ∈ V from (hx : f x = y) ▸ hy⟩, congrArg φ hx, rfl⟩
  have num {y : N} (hy : y ∈ V) : (F ⁻¹' {φ y}).ncard = (f ⁻¹' {y}).ncard := by
    rw [← fib hy, ncard_image_of_injective _ Subtype.val_injective]
  have rF {y : N} (hy : y ∈ V) (h : IsRegularValue I J f y) :
      IsRegularValue I 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E'))) F (φ y) := by
    intro x hx
    exact IsRegularPoint.comp (f := φ) (g := fun x : M' => f x) (rφ _ x.2)
      (IsRegularPoint.comp (f := f) (g := (Subtype.val : M' → M)) (h x (l.injOn x.2 hy hx))
        (isRegularPoint_subtype_val x))
  have pF : ∀ K ⊆ B, IsCompact K → IsCompact (F ⁻¹' K) := by
    intro K hK cK
    have c := hp _ (cK.image_of_continuousOn (cψ.mono hK))
    rw [Subtype.isCompact_iff]
    convert c using 1
    ext x
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, hx, l x.2⟩
    · rintro ⟨k, hk, hx⟩
      have hx' : f x ∈ V := hx ▸ mψ (hK hk)
      refine ⟨⟨x, hx'⟩, ?_, rfl⟩
      change φ (f x) ∈ K
      rw [← hx, r (hK hk)]; exact hk
  have near : ∀ᶠ y in 𝓝 (φ y₁),
      IsRegularValue I 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E'))) F y ∧
        (F ⁻¹' {y}).ncard = (F ⁻¹' {φ y₁}).ncard := by
    have ct : Tendsto ψ (𝓝 (φ y₁)) (𝓝 y₁) := by
      have := (cψ _ h₁.2).continuousAt (isOpen_ball.mem_nhds h₁.2)
      rwa [ContinuousAt, l h₁] at this
    filter_upwards [ct.eventually (records hdim hf hp r₁), isOpen_ball.mem_nhds h₁.2] with g hg gB
    have := rF (mψ gB) hg.1
    have e := num (mψ gB)
    rw [r gB] at this e
    exact ⟨this, by rw [e, hg.2, num h₁]⟩
  have := SegmentParity.ball_parity (I := I) (M := M') (F := F) finrank_euclideanSpace_fin hdim sF
    pF h₀.2 h₁.2 (rF h₀ r₀) near
  rwa [num h₀, num h₁] at this

omit [SecondCountableTopology N] in
/-- Step 3, part (a): the numbers of solutions for all regular values are all even or all odd. -/
theorem all_even_or_all_odd [PreconnectedSpace N] (hdim : Module.finrank ℝ E = Module.finrank ℝ E')
    (hf : ContMDiff I J ∞ f) (hp : Proper f) :
    (∀ y, IsRegularValue I J f y → Even (f ⁻¹' {y}).ncard) ∨
      ∀ y, IsRegularValue I J f y → Odd (f ⁻¹' {y}).ncard := by
  have dense : Dense {y | IsRegularValue I J f y} :=
    hf.dense_isRegularValue (by simp)
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  let P (Q : ℕ → Prop) : Set N := {p | ∃ V, IsOpen V ∧ p ∈ V ∧ ∀ y ∈ V, IsRegularValue I J f y →
    Q (f ⁻¹' {y}).ncard}
  have oP (Q) : IsOpen (P Q) := isOpen_iff_mem_nhds.mpr fun p ⟨V, oV, hV, h⟩ =>
    mem_of_superset (oV.mem_nhds hV) fun q hq => ⟨V, oV, hq, h⟩
  have cover : P Even ∪ P Odd = univ := by
    refine eq_univ_of_forall fun p => ?_
    obtain ⟨V, oV, hV, h⟩ := local_parity hdim hf hp p
    obtain ⟨y, hy, ry⟩ := dense.inter_open_nonempty V oV ⟨p, hV⟩
    rcases Nat.even_or_odd (f ⁻¹' {y}).ncard with e | o
    · exact .inl ⟨V, oV, hV, fun y' hy' ry' => (h y hy y' hy' ry ry').mp e⟩
    · exact .inr ⟨V, oV, hV, fun y' hy' ry' => Nat.not_even_iff_odd.mp fun e =>
        Nat.not_even_iff_odd.mpr o ((h y hy y' hy' ry ry').mpr e)⟩
  have disj : Disjoint (P Even) (P Odd) := by
    rw [Set.disjoint_left]
    rintro p ⟨V, oV, hV, h⟩ ⟨V', oV', hV', h'⟩
    obtain ⟨y, hy, ry⟩ := dense.inter_open_nonempty (V ∩ V') (oV.inter oV') ⟨p, hV, hV'⟩
    exact Nat.not_even_iff_odd.mpr (h' y hy.2 ry) (h y hy.1 ry)
  have cl : IsClopen (P Even) := by
    refine ⟨⟨?_⟩, oP _⟩
    rw [(isCompl_iff.mpr ⟨disj, codisjoint_iff.mpr cover⟩).compl_eq]
    exact oP _
  rcases isClopen_iff.mp cl with e | e
  · refine .inr fun y ry => ?_
    have : y ∈ P Even ∪ P Odd := cover ▸ mem_univ y
    rw [e, empty_union] at this
    obtain ⟨V, -, hV, h⟩ := this
    exact h y hV ry
  · refine .inl fun y ry => ?_
    obtain ⟨V, -, hV, h⟩ : y ∈ P Even := e ▸ mem_univ y
    exact h y hV ry

open Classical in
variable (I J f) in
/-- The degree modulo two: `0` if the numbers of solutions for the regular values are all even,
and `1` otherwise. -/
noncomputable def deg₂ : ℕ :=
  if ∀ y, IsRegularValue I J f y → Even (f ⁻¹' {y}).ncard then 0 else 1

omit [SecondCountableTopology N] in
/-- One regular value determines the degree. -/
theorem deg₂_eq [PreconnectedSpace N] (hdim : Module.finrank ℝ E = Module.finrank ℝ E')
    (hf : ContMDiff I J ∞ f) (hp : Proper f) {y : N} (hy : IsRegularValue I J f y) :
    deg₂ I J f = (f ⁻¹' {y}).ncard % 2 := by
  rcases all_even_or_all_odd hdim hf hp with h | h
  · rw [deg₂, ite_eq_left h, Nat.even_iff.mp (h y hy)]
  · rw [deg₂, ite_eq_right fun h' => Nat.not_even_iff_odd.mpr (h y hy) (h' y hy),
      Nat.odd_iff.mp (h y hy)]

omit [SecondCountableTopology N] in
/-- Step 4, part (b): a map of degree one is surjective. -/
theorem surjective [PreconnectedSpace N] (hdim : Module.finrank ℝ E = Module.finrank ℝ E')
    (hf : ContMDiff I J ∞ f) (hp : Proper f) (h : deg₂ I J f = 1) : Function.Surjective f := by
  intro y
  by_contra n
  have := deg₂_eq hdim hf hp (isRegularValue_of_notMem_range (I := I) (J := J) n)
  rw [preimage_singleton_eq_empty.mpr n, ncard_empty, h] at this
  norm_num at this

section family
variable {g : ℝ → M → N}

/-- The map `(t, p) ↦ (t, g t p)`. -/
def total (g : ℝ → M → N) (z : ℝ × M) : ℝ × N := (z.1, g z.1 z.2)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [SecondCountableTopology M]
  [FiniteDimensional ℝ E'] [J.Boundaryless] [T2Space N] [SecondCountableTopology N]
  [IsManifold I ∞ M] [IsManifold J ∞ N] in
theorem slice_smooth (hG : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod J) ∞ (total g)) (t : ℝ) :
    ContMDiff I J ∞ (g t) :=
  contMDiff_snd.comp (hG.comp (contMDiff_const.prodMk contMDiff_id : ContMDiff I _ ∞
    fun p : M => (t, p)))

omit [ChartedSpace H M] [ChartedSpace H' N] [SecondCountableTopology M]
  [SecondCountableTopology N] [T2Space M] [T2Space N] in
theorem slice_proper (hG : Proper (total g)) (t : ℝ) : Proper (g t) := by
  intro K hK
  have := (hG _ (isCompact_singleton (x := t) |>.prod hK)).image continuous_snd
  convert this using 1
  ext p
  constructor
  · exact fun hp => ⟨(t, p), ⟨rfl, hp⟩, rfl⟩
  · rintro ⟨⟨s, q⟩, ⟨hs, hq⟩, rfl⟩
    exact (hs : s = t) ▸ hq

omit [SecondCountableTopology M] [SecondCountableTopology N] [T2Space M] [T2Space N]
  [FiniteDimensional ℝ E] [I.Boundaryless] [FiniteDimensional ℝ E'] [J.Boundaryless]
  [IsManifold I ∞ M] [IsManifold J ∞ N] in
/-- The derivative of the total map is onto if the derivative of the slice is. -/
theorem total_regular (hG : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod J) ∞ (total g)) {t : ℝ}
    {p : M} (h : IsRegularPoint I J (g t) p) :
    IsRegularPoint (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod J) (total g) (t, p) := by
  have ss : ContMDiff (𝓘(ℝ, ℝ).prod I) J ∞ fun z : ℝ × M => g z.1 z.2 := contMDiff_snd.comp hG
  have ds := (ss (t, p)).mdifferentiableAt (by simp)
  have e : mfderiv (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod J) (total g) (t, p) =
      (mfderiv (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) Prod.fst (t, p)).prod
        (mfderiv (𝓘(ℝ, ℝ).prod I) J (fun z : ℝ × M => g z.1 z.2) (t, p)) :=
    mfderiv_prodMk mdifferentiableAt_fst ds
  have c := mfderiv_comp p (g := fun z : ℝ × M => g z.1 z.2) (f := fun q : M => (t, q)) ds
    ((contMDiff_const.prodMk contMDiff_id : ContMDiff I (𝓘(ℝ, ℝ).prod I) ∞
      fun q : M => (t, q)).contMDiffAt.mdifferentiableAt (by simp))
  let D : ℝ × E →L[ℝ] TangentSpace J (g t p) :=
    mfderiv (𝓘(ℝ, ℝ).prod I) J (fun z : ℝ × M => g z.1 z.2) (t, p)
  rw [mfderiv_prod_right] at c
  have c' (v : E) : D (0, v) = mfderiv I J (g t) p v := (DFunLike.congr_fun c v).symm
  rw [isRegularPoint_iff, e]
  intro b
  let a : ℝ := b.1
  let w : TangentSpace J (g t p) := b.2
  obtain ⟨v, hv⟩ : ∃ v : E, mfderiv I J (g t) p v = w - D (a, 0) := h _
  refine ⟨((a, v) : ℝ × E), Prod.ext ?_ ?_⟩
  · change mfderiv (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) Prod.fst (t, p) ((a, v) : ℝ × E) = a
    rw [mfderiv_fst]
    rfl
  · change D (a, v) = w
    have : ((a, v) : ℝ × E) = (a, 0) + (0, v) := by simp
    rw [this, map_add, c', hv, add_sub_cancel]

omit [SecondCountableTopology N] in
/-- Step 5, part (c): the degree does not change in a family. -/
theorem deg₂_slice [ConnectedSpace N] (hdim : Module.finrank ℝ E = Module.finrank ℝ E')
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod J) ∞ (total g)) (hp : Proper (total g)) (t : ℝ) :
    deg₂ I J (g t) = deg₂ (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod J) (total g) := by
  have sm := slice_smooth hG t
  obtain ⟨y, hy⟩ : ∃ y, IsRegularValue I J (g t) y := by
    have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
    exact (sm.dense_isRegularValue (by simp)).nonempty
  have reg : IsRegularValue (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod J) (total g) (t, y) := by
    rintro ⟨s, p⟩ h
    obtain ⟨rfl, h2⟩ := Prod.mk.inj h
    exact total_regular hG (hy p h2)
  rw [deg₂_eq hdim sm (slice_proper hp t) hy, deg₂_eq (by simp [hdim]) hG hp reg]
  congr 1
  rw [← ncard_image_of_injective (g t ⁻¹' {y}) (f := fun p => (t, p)) (Prod.mk_right_injective t)]
  congr 1
  ext ⟨s, p⟩
  constructor
  · rintro ⟨p, hp, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact Prod.ext rfl hp
  · intro h
    obtain ⟨rfl, h2⟩ := Prod.mk.inj h
    exact ⟨p, h2, rfl⟩

end family

omit [SecondCountableTopology N] in
/-- geo.manifolds.degree-two.proof. -/
theorem degreeTwo [ConnectedSpace N] (hdim : Module.finrank ℝ E = Module.finrank ℝ E') :
    (∀ f : M → N, ContMDiff I J ∞ f → Proper f →
      (∀ y, IsRegularValue I J f y → (f ⁻¹' {y}).Finite) ∧
      ((∀ y, IsRegularValue I J f y → Even (f ⁻¹' {y}).ncard) ∧ deg₂ I J f = 0 ∨
        (∀ y, IsRegularValue I J f y → Odd (f ⁻¹' {y}).ncard) ∧ deg₂ I J f = 1) ∧
      (deg₂ I J f = 1 → Function.Surjective f)) ∧
    ∀ g : ℝ → M → N, ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod J) ∞ (total g) →
      Proper (total g) → (∀ t, ContMDiff I J ∞ (g t) ∧ Proper (g t)) ∧
        ∀ s t, deg₂ I J (g s) = deg₂ I J (g t) := by
  refine ⟨fun f hf hp => ⟨fun y hy => ?_, ?_, surjective hdim hf hp⟩, fun g hG hp =>
    ⟨fun t => ⟨slice_smooth hG t, slice_proper hp t⟩, fun s t => ?_⟩⟩
  · exact hy.finite_preimage_of_isProperMap hdim (isProperMap hf hp)
  · have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
    obtain ⟨y, hy⟩ := (hf.dense_isRegularValue (by simp)).nonempty
    refine (all_even_or_all_odd hdim hf hp).imp (fun h => ⟨h, ?_⟩) fun h => ⟨h, ?_⟩
    · rw [deg₂_eq hdim hf hp hy, Nat.even_iff.mp (h y hy)]
    · rw [deg₂_eq hdim hf hp hy, Nat.odd_iff.mp (h y hy)]
  · rw [deg₂_slice hdim hG hp, deg₂_slice hdim hG hp]

end Arche.Lessons.Manifolds.DegreeTwo
