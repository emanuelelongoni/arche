import Arche.Lessons.Manifolds.OneManifolds
import Mathlib.Geometry.Manifold.Instances.Real

/-! Steps 1 and 2 of `geo.manifolds.one-manifolds-boundary.proof`: the inner part of a connected
manifold with boundary of dimension one is an open interval, and each boundary point sits at a
finite end of it. -/

open Set Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Arche.Lessons.Manifolds.BoundaryEnds
open UnitLength UnitCurves OneManifolds

/-- A unit chart on a smaller interval. -/
def restrict {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {L : Len M I}
    (C : UnitChart L) {K : Set ℝ} (oc : K.OrdConnected) (nt : K.Nontrivial) (sub : K ⊆ C.K)
    (o : IsOpen (C.U ∩ C.σ ⁻¹' K)) : UnitChart L where
  U := C.U ∩ C.σ ⁻¹' K
  K := K
  σ := C.σ
  τ := C.τ
  openU := o
  ocK := oc
  ntK := nt
  smooth := C.smooth.mono inter_subset_left
  smooth_inv := C.smooth_inv.mono sub
  maps := fun _ h => h.2
  maps_inv := fun t ht => ⟨C.maps_inv (sub ht), by rw [mem_preimage, C.right (sub ht)]; exact ht⟩
  left := C.left.mono inter_subset_left
  right := C.right.mono sub
  length := fun x hx => C.length x hx.1

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 1) M]
  [IsManifold (𝓡∂ 1) ∞ M] {L : Len M (𝓡∂ 1)}

/-- Around a boundary point `p` there is a unit chart onto an interval `[0, δ)` that sends `p` to
`0`. All other points of its domain are inner points. -/
theorem boundaryChart (L : Len M (𝓡∂ 1)) {p : M} (hp : p ∈ (𝓡∂ 1).boundary M) :
    ∃ (C : UnitChart L) (δ : ℝ), 0 < δ ∧ C.K = Ico 0 δ ∧ p ∈ C.U ∧ C.σ p = 0 ∧
      ∀ x ∈ C.U, x ≠ p → x ∈ (𝓡∂ 1).interior M := by
  let line : ℝ → EuclideanSpace ℝ (Fin 1) := fun t => EuclideanSpace.single 0 t
  have line0 (t : ℝ) : line t 0 = t := by simp [line]
  have line_eq (y : EuclideanSpace ℝ (Fin 1)) : line (y 0) = y := by
    ext i
    rw [Subsingleton.elim i 0, line0]
  have lineS : ContDiff ℝ ∞ line := by
    refine contDiff_euclidean.mpr fun i => ?_
    rw [Subsingleton.elim i 0]
    have e : (fun t => line t 0) = id := funext line0
    exact e ▸ contDiff_id
  let φ : M → ℝ := fun x => extChartAt (𝓡∂ 1) p x 0
  let ψ : ℝ → M := fun t => (extChartAt (𝓡∂ 1) p).symm (line t)
  have φp : φ p = 0 := by
    have h : extChartAt (𝓡∂ 1) p p ∈ frontier (range (𝓡∂ 1)) := hp
    rw [frontier_range_modelWithCornersEuclideanHalfSpace] at h
    exact h.symm
  have nn (x : M) : 0 ≤ φ x := by
    have h : extChartAt (𝓡∂ 1) p x ∈ range (𝓡∂ 1) := ⟨_, rfl⟩
    rwa [range_modelWithCornersEuclideanHalfSpace] at h
  obtain ⟨ε, hε, sub⟩ := Metric.mem_nhdsWithin_iff.mp
    (extChartAt_target_mem_nhdsWithin (I := 𝓡∂ 1) p)
  have tar : ∀ t ∈ Ico 0 ε, line t ∈ (extChartAt (𝓡∂ 1) p).target := by
    intro t ht
    refine sub ⟨?_, ?_⟩
    · rw [← line_eq (extChartAt (𝓡∂ 1) p p)]
      change dist (line t) (line (φ p)) < ε
      have h0 : dist (line t) (line 0) = dist t 0 := by simp [line]
      rw [φp, h0, dist_zero_right, Real.norm_of_nonneg ht.1]
      exact ht.2
    · rw [range_modelWithCornersEuclideanHalfSpace]
      change 0 ≤ line t 0
      rw [line0]
      exact ht.1
  let U : Set M := (extChartAt (𝓡∂ 1) p).source ∩ φ ⁻¹' Iio ε
  have φs : ContMDiffOn (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ φ (extChartAt (𝓡∂ 1) p).source := by
    have h0 : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 1) => y 0 := contDiff_euclidean.mp contDiff_id 0
    rw [extChartAt_source]
    exact h0.contMDiff.comp_contMDiffOn contMDiffOn_extChartAt
  have oU : IsOpen U := φs.continuousOn.isOpen_inter_preimage (isOpen_extChartAt_source p) isOpen_Iio
  have ntB : (Ico (0 : ℝ) ε).Nontrivial := ⟨0, ⟨le_rfl, hε⟩, ε / 2, ⟨by linarith, by linarith⟩,
    by linarith⟩
  have φψ : LeftInvOn φ ψ (Ico 0 ε) := fun t ht => by
    change extChartAt (𝓡∂ 1) p ((extChartAt (𝓡∂ 1) p).symm (line t)) 0 = t
    rw [(extChartAt (𝓡∂ 1) p).right_inv (tar t ht), line0]
  have pU : p ∈ U := ⟨mem_extChartAt_source p, by rw [mem_preimage, φp]; exact hε⟩
  obtain ⟨C, S, hU, hσ, hK, σp, mS, -⟩ := integrate L ordConnected_Ico ntB oU
    (φs.mono inter_subset_left)
    ((contMDiffOn_extChartAt_symm p).comp lineS.contMDiff.contMDiffOn tar)
    (fun x hx => ⟨nn x, hx.2⟩)
    (fun t ht => ⟨(extChartAt (𝓡∂ 1) p).map_target (tar t ht), by
      change φ (ψ t) ∈ Iio ε
      rw [φψ ht]; exact ht.2⟩)
    (fun x hx => by
      change (extChartAt (𝓡∂ 1) p).symm (line (extChartAt (𝓡∂ 1) p x 0)) = x
      rw [line_eq, (extChartAt (𝓡∂ 1) p).left_inv hx.1]) φψ pU
  have m0 : (0 : ℝ) ∈ Ico 0 ε := ⟨le_rfl, hε⟩
  have m1 : ε / 2 ∈ Ico 0 ε := ⟨by linarith, by linarith⟩
  have S0 : S 0 = 0 := by
    have := σp
    rwa [hσ, Function.comp, φp] at this
  have δ0 : 0 < S (ε / 2) := S0 ▸ mS m0 m1 (by linarith)
  have Kn : ∀ x ∈ C.U, 0 ≤ C.σ x := fun x hx => by
    obtain ⟨t, ht, e⟩ := hK ▸ C.maps hx
    rw [← e, ← S0]
    exact mS.monotoneOn m0 ht ht.1
  have sK : Ico 0 (S (ε / 2)) ⊆ C.K := by
    have := C.ocK.out (hK ▸ ⟨0, m0, S0⟩ : (0 : ℝ) ∈ C.K) (hK ▸ ⟨_, m1, rfl⟩ : S (ε / 2) ∈ C.K)
    exact Ico_subset_Icc_self.trans this
  have eq : C.U ∩ C.σ ⁻¹' Ico 0 (S (ε / 2)) = C.U ∩ C.σ ⁻¹' Iio (S (ε / 2)) := by
    ext x
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, Kn x h.1, h.2⟩⟩
  refine ⟨restrict C ordConnected_Ico ⟨0, ⟨le_rfl, δ0⟩, S (ε / 2) / 2, ⟨by linarith, by linarith⟩,
      by linarith⟩ sK (eq ▸ C.smooth.continuousOn.isOpen_inter_preimage C.openU isOpen_Iio),
    S (ε / 2), δ0, rfl, ⟨hU ▸ pU, by rw [mem_preimage, σp]; exact ⟨le_rfl, δ0⟩⟩, σp, ?_⟩
  rintro x ⟨hx, -⟩ ne
  rw [hU] at hx
  have pos : 0 < φ x := (nn x).lt_of_ne fun h => ne (by
    refine (extChartAt (𝓡∂ 1) p).injOn hx.1 (mem_extChartAt_source p) ?_
    rw [← line_eq (extChartAt (𝓡∂ 1) p x), ← line_eq (extChartAt (𝓡∂ 1) p p)]
    exact congrArg line (h.symm.trans φp.symm))
  have hx' : x ∈ (chartAt (EuclideanHalfSpace 1) p).source := by
    rw [← extChartAt_source (𝓡∂ 1)]; exact hx.1
  refine ((𝓡∂ 1).isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
    (chart_mem_atlas _ p) hx').mpr ?_
  refine (chartAt (EuclideanHalfSpace 1) p).mem_interior_extend_target
    ((chartAt (EuclideanHalfSpace 1) p).map_source hx') ?_
  rw [interior_range_modelWithCornersEuclideanHalfSpace]
  exact pos

/-! ### Step 1: the inner part is a line -/

omit [IsManifold (𝓡∂ 1) ∞ M] in
theorem not_both {p : M} (h : p ∈ (𝓡∂ 1).boundary M) (h' : p ∈ (𝓡∂ 1).interior M) : False :=
  disjoint_left.mp ((𝓡∂ 1).disjoint_interior_boundary (M := M)) h' h

omit [IsManifold (𝓡∂ 1) ∞ M] in
/-- The part `W \ {p}` of the domain of a boundary chart. -/
theorem punctured {p : M} {C : UnitChart L} {δ : ℝ} (hK : C.K = Ico 0 δ) (hp : p ∈ C.U)
    (h0 : C.σ p = 0) : C.U \ {p} = C.τ '' Ioo 0 δ := by
  ext x
  constructor
  · rintro ⟨hx, ne⟩
    have k : C.σ x ∈ Ico 0 δ := hK ▸ C.maps hx
    refine ⟨C.σ x, ⟨k.1.lt_of_ne fun h => ne ?_, k.2⟩, C.left hx⟩
    exact C.left.injOn hx hp (h.symm.trans h0.symm)
  · rintro ⟨r, hr, rfl⟩
    have k : r ∈ C.K := hK ▸ ⟨hr.1.le, hr.2⟩
    refine ⟨C.maps_inv k, fun h => hr.1.ne' ?_⟩
    rw [← C.right k, mem_singleton_iff.mp h, h0]

omit [IsManifold (𝓡∂ 1) ∞ M] in
/-- In a unit chart onto `[0, δ)` the points `τ r` tend to `p` for `r → 0`. -/
theorem chart_lim {p : M} {C : UnitChart L} {δ : ℝ} (hδ : 0 < δ) (hK : C.K = Ico 0 δ)
    (hp : p ∈ C.U) (h0 : C.σ p = 0) : Tendsto C.τ (𝓝[>] 0) (𝓝 p) := by
  have k : (0 : ℝ) ∈ C.K := hK ▸ ⟨le_rfl, hδ⟩
  have c := C.smooth_inv.continuousOn 0 k
  have e : C.τ 0 = p := by rw [← h0, C.left hp]
  rw [ContinuousWithinAt, e] at c
  refine c.mono_left (nhdsWithin_le_iff.mpr ?_)
  rw [hK]
  exact mem_of_superset (Ioo_mem_nhdsGT hδ) Ioo_subset_Ico_self

theorem inner_open : IsOpen ((𝓡∂ 1).interior M) := (𝓡∂ 1).isOpen_interior (n := ∞) (by simp)

/-- The inner part is connected: a decomposition of it into two open sets would extend to `M`. -/
theorem inner_preconnected [PreconnectedSpace M] (L : Len M (𝓡∂ 1)) :
    IsPreconnected ((𝓡∂ 1).interior M) := by
  rcases ((𝓡∂ 1).boundary M).eq_empty_or_nonempty with emp | ⟨p₀, hp₀⟩
  · rw [← (𝓡∂ 1).compl_boundary, emp, compl_empty]
    exact isPreconnected_univ
  have : Nonempty (UnitChart L) := ⟨(boundaryChart L hp₀).choose⟩
  choose! C δ hδ hK hp h0 inn using fun p (hp : p ∈ (𝓡∂ 1).boundary M) => boundaryChart L hp
  have sub (p : M) (h : p ∈ (𝓡∂ 1).boundary M) : (C p).U \ {p} ⊆ (𝓡∂ 1).interior M :=
    fun x hx => inn p h x hx.1 hx.2
  have pre (p : M) (h : p ∈ (𝓡∂ 1).boundary M) : IsPreconnected ((C p).U \ {p}) := by
    rw [punctured (hK p h) (hp p h) (h0 p h)]
    exact isPreconnected_Ioo.image _ ((C p).smooth_inv.continuousOn.mono (by
      rw [hK p h]; exact Ioo_subset_Ico_self))
  have ne (p : M) (h : p ∈ (𝓡∂ 1).boundary M) : ((C p).U \ {p}).Nonempty := by
    rw [punctured (hK p h) (hp p h) (h0 p h)]
    exact (nonempty_Ioo.mpr (hδ p h)).image _
  rw [isPreconnected_iff_subset_of_disjoint]
  intro A B oA oB cov dis
  -- add the boundary points
  let plus (A : Set M) : Set M := (A ∩ (𝓡∂ 1).interior M) ∪
    {p | p ∈ (𝓡∂ 1).boundary M ∧ (C p).U \ {p} ⊆ A}
  have o {A : Set M} (oA : IsOpen A) : IsOpen (plus A) := by
    rw [isOpen_iff_mem_nhds]
    rintro x (hx | ⟨hx, hA⟩)
    · exact mem_of_superset ((oA.inter inner_open).mem_nhds hx) subset_union_left
    · refine mem_of_superset ((C x).openU.mem_nhds (hp x hx)) fun y hy => ?_
      by_cases e : y = x
      · exact e ▸ .inr ⟨hx, hA⟩
      · exact .inl ⟨hA ⟨hy, e⟩, sub x hx ⟨hy, e⟩⟩
  have cov' : univ ⊆ plus A ∪ plus B := by
    intro x _
    rcases (𝓡∂ 1).isInteriorPoint_or_isBoundaryPoint x with h | h
    · exact (cov h).imp (fun a => .inl ⟨a, h⟩) fun b => .inl ⟨b, h⟩
    · refine (isPreconnected_iff_subset_of_disjoint.mp (pre x h) A B oA oB
        ((sub x h).trans cov) ?_).imp (fun a => .inr ⟨h, a⟩) fun b => .inr ⟨h, b⟩
      exact subset_empty_iff.mp ((inter_subset_inter_left _ (sub x h)).trans dis.subset)
  have dis' : univ ∩ (plus A ∩ plus B) = ∅ := by
    rw [univ_inter, eq_empty_iff_forall_notMem]
    rintro x ⟨a | a, b | b⟩
    · exact dis.subset (show x ∈ _ from ⟨a.2, a.1, b.1⟩)
    · exact not_both b.1 a.2
    · exact not_both a.1 b.2
    · obtain ⟨y, hy⟩ := ne x a.1
      exact dis.subset (show y ∈ _ from ⟨sub x a.1 hy, a.2 hy, b.2 hy⟩)
  refine (isPreconnected_iff_subset_of_disjoint.mp isPreconnected_univ _ _ (o oA) (o oB)
    cov' dis').imp ?_ ?_ <;>
  · intro h x hx
    rcases h (mem_univ x) with a | a
    · exact a.1
    · exact (not_both a.1 hx).elim

/-- The inner part is diffeomorphic to the line, and the length of the path is a parameter on it:
there is a unit chart from the inner part onto an open interval. -/
theorem innerChart [T2Space M] [SecondCountableTopology M] [ConnectedSpace M] (L : Len M (𝓡∂ 1))
    (hb : ((𝓡∂ 1).boundary M).Nonempty) :
    ∃ C : UnitChart L, C.U = (𝓡∂ 1).interior M ∧ IsOpen C.K := by
  obtain ⟨p, hp⟩ := hb
  obtain ⟨C, δ, hδ, hK, pC, p0, inn⟩ := boundaryChart L hp
  have ev : ∀ᶠ r in 𝓝[>] (0 : ℝ), C.τ r ∈ (𝓡∂ 1).interior M := by
    filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
    have : C.τ r ∈ C.U \ {p} := punctured hK pC p0 ▸ mem_image_of_mem _ hr
    exact inn _ this.1 this.2
  have pcl : p ∈ closure ((𝓡∂ 1).interior M) :=
    mem_closure_of_tendsto (chart_lim hδ hK pC p0) ev
  let U : Opens M := ⟨(𝓡∂ 1).interior M, inner_open⟩
  have : BoundarylessManifold (𝓡∂ 1) U :=
    ⟨fun x => (𝓡∂ 1).isInteriorPoint_iff_isInteriorPoint_val.mpr x.2⟩
  have : ConnectedSpace U := isConnected_iff_connectedSpace.mp
    ⟨closure_nonempty_iff.mp ⟨p, pcl⟩, inner_preconnected L⟩
  have nc : ¬ CompactSpace U := fun h => by
    have c : IsCompact ((𝓡∂ 1).interior M) := isCompact_iff_compactSpace.mpr h
    exact not_both hp (c.isClosed.closure_eq ▸ pcl)
  obtain ⟨Φ⟩ := (classification (I := 𝓡∂ 1) (M := U) (by simp)).1 nc
  let ψ : ℝ → M := fun t => Φ.symm t
  classical
  let φ : M → ℝ := fun x => if h : x ∈ U then Φ ⟨x, h⟩ else 0
  have φU (x : U) : φ x = Φ x := dite_eq_left x.2
  have sφ : ContMDiffOn (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ φ U := fun x hx => by
    refine (contMDiffAt_subtype_iff (x := ⟨x, hx⟩)).mp ?_ |>.contMDiffWithinAt
    exact (Φ.contMDiff.congr φU) _
  have sψ : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ ψ := contMDiff_subtypeVal.comp Φ.symm.contMDiff
  have r : LeftInvOn φ ψ univ := fun t _ => (φU (Φ.symm t)).trans (Φ.apply_symm_apply t)
  have l : LeftInvOn ψ φ U := fun x hx => by
    change ((Φ.symm (φ x) : U) : M) = x
    rw [φU ⟨x, hx⟩, Φ.symm_apply_apply]
  obtain ⟨C, S, hU, -, hK', -, mS, -⟩ := integrate L ordConnected_univ
    ⟨0, mem_univ _, 1, mem_univ _, zero_ne_one⟩ U.isOpen sφ sψ.contMDiffOn (fun _ _ => mem_univ _)
    (fun t _ => (Φ.symm t).2) l r (Φ.symm 0).2
  refine ⟨C, hU, isOpen_iff_mem_nhds.mpr fun s hs => ?_⟩
  obtain ⟨u, -, rfl⟩ := hK' ▸ hs
  have k (u : ℝ) : S u ∈ C.K := hK' ▸ mem_image_of_mem _ (mem_univ u)
  exact mem_of_superset (Icc_mem_nhds (mS (mem_univ (u - 1)) (mem_univ u) (by linarith))
    (mS (mem_univ u) (mem_univ (u + 1)) (by linarith))) (C.ocK.out (k _) (k _))

/-! ### Step 2: each boundary point closes one end -/

/-- The boundary point `p` sits at the end `e` of the interval of the inner chart `C₀`: in a unit
chart `C` around `p` the inner chart is `t ↦ |t - e|`, that is `s (t - e)` with `s = 1` at the left
end and `s = -1` at the right end. -/
structure EndAt (C₀ : UnitChart L) (p : M) where
  C : UnitChart L
  δ : ℝ
  s : ℝ
  e : ℝ
  pos : 0 < δ
  K_eq : C.K = Ico 0 δ
  mem : p ∈ C.U
  zero : C.σ p = 0
  inner : ∀ x ∈ C.U, x ≠ p → x ∈ (𝓡∂ 1).interior M
  sign : s = 1 ∨ s = -1
  away : e ∉ C₀.K
  near : ∀ r ∈ Ioo 0 δ, s * r + e ∈ C₀.K ∧ C₀.τ (s * r + e) = C.τ r
  side : ∀ t ∈ C₀.K, 0 < s * (t - e)

theorem ends [T2Space M] {C₀ : UnitChart L} (hU : C₀.U = (𝓡∂ 1).interior M) (oK : IsOpen C₀.K)
    {p : M} (hp : p ∈ (𝓡∂ 1).boundary M) : Nonempty (EndAt C₀ p) := by
  obtain ⟨C, δ, hδ, hK, pC, p0, inn⟩ := boundaryChart L hp
  have c₀ : UnitCurve L C₀.τ C₀.K := by simpa using straight C₀ oK (.inl rfl) 0
  have pun {r : ℝ} (hr : r ∈ Ioo 0 δ) : C.τ r ∈ C.U ∧ C.τ r ∈ C₀.U := by
    have h : C.τ r ∈ C.U \ {p} := punctured hK pC p0 ▸ mem_image_of_mem _ hr
    exact ⟨h.1, hU ▸ inn _ h.1 h.2⟩
  let D : Set ℝ := C₀.K ∩ C₀.τ ⁻¹' C.U
  have oD : IsOpen D := C₀.smooth_inv.continuousOn.isOpen_inter_preimage oK C.openU
  have eD : D = (C₀.σ ∘ C.τ) '' Ioo 0 δ := by
    ext t
    constructor
    · rintro ⟨ht, htC⟩
      have : C₀.τ t ∈ C.U \ {p} := ⟨htC, fun h => not_both hp (hU ▸ h ▸ C₀.maps_inv ht)⟩
      rw [punctured hK pC p0] at this
      obtain ⟨r, hr, e⟩ := this
      exact ⟨r, hr, by rw [Function.comp, e, C₀.right ht]⟩
    · rintro ⟨r, hr, rfl⟩
      refine ⟨C₀.maps (pun hr).2, ?_⟩
      rw [mem_preimage, Function.comp, C₀.left (pun hr).2]
      exact (pun hr).1
  have pD : IsPreconnected D := by
    rw [eD]
    refine isPreconnected_Ioo.image _ (C₀.smooth.continuousOn.comp
      (C.smooth_inv.continuousOn.mono ?_) fun r hr => (pun hr).2)
    rw [hK]; exact Ioo_subset_Ico_self
  obtain ⟨s, hs, -, c, hc⟩ := form C oK c₀ oD pD inter_subset_left fun t ht => ht.2
  have ss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  let e := -(s * c)
  have near : ∀ r ∈ Ioo 0 δ, s * r + e ∈ C₀.K ∧ C₀.τ (s * r + e) = C.τ r := by
    intro r hr
    have tD : C₀.σ (C.τ r) ∈ D := eD ▸ ⟨r, hr, rfl⟩
    have h := hc _ tD
    rw [C₀.left (pun hr).2, C.right (hK ▸ ⟨hr.1.le, hr.2⟩)] at h
    have t : s * r + e = C₀.σ (C.τ r) := by
      simp only [e]; linear_combination s * h + C₀.σ (C.τ r) * ss
    rw [t]
    exact ⟨tD.1, C₀.left (pun hr).2⟩
  have away : e ∉ C₀.K := fun he => by
    have a : Tendsto (fun r => s * r + e) (𝓝[>] 0) (𝓝 e) := by
      have : Continuous fun r => s * r + e := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    have b := (C₀.smooth_inv.continuousOn.continuousAt (oK.mem_nhds he)).tendsto.comp a
    have b' := b.congr' (f₂ := C.τ) (by
      filter_upwards [Ioo_mem_nhdsGT hδ] with r hr using (near r hr).2)
    have := tendsto_nhds_unique b' (chart_lim hδ hK pC p0)
    exact not_both hp (hU ▸ this ▸ C₀.maps_inv he)
  refine ⟨⟨C, δ, s, e, hδ, hK, pC, p0, inn, hs, away, near, fun t ht => ?_⟩⟩
  by_contra! n
  have A := affine_interval C₀.ocK s e
  have m1 : s * (t - e) ∈ (fun u => s * u + e) ⁻¹' C₀.K := by
    have : s * (s * (t - e)) + e = t := by linear_combination (t - e) * ss
    rw [mem_preimage, this]; exact ht
  have m2 : δ / 2 ∈ (fun u => s * u + e) ⁻¹' C₀.K := (near _ ⟨by linarith, by linarith⟩).1
  have := A.out m1 m2 ⟨n, by linarith⟩
  rw [mem_preimage, mul_zero, zero_add] at this
  exact away this

namespace EndAt
variable {C₀ : UnitChart L} {p q : M} (X : EndAt C₀ p)

omit [IsManifold (𝓡∂ 1) ∞ M] in
theorem ss : X.s * X.s = 1 := by rcases X.sign with h | h <;> rw [h] <;> norm_num

omit [IsManifold (𝓡∂ 1) ∞ M] in
/-- The end belongs to `p`, since `p` is the limit there. -/
theorem lim : Tendsto (fun r => C₀.τ (X.s * r + X.e)) (𝓝[>] 0) (𝓝 p) := by
  refine (chart_lim X.pos X.K_eq X.mem X.zero).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT X.pos] with r hr using (X.near r hr).2.symm

omit [IsManifold (𝓡∂ 1) ∞ M] in
/-- The end is a limit of parameters of inner points. -/
theorem side_end (Y : EndAt C₀ q) : 0 ≤ X.s * (Y.e - X.e) := by
  have c : Continuous fun r => X.s * (Y.s * r + Y.e - X.e) := by fun_prop
  have := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  rw [mul_zero, zero_add] at this
  refine ge_of_tendsto this ?_
  filter_upwards [Ioo_mem_nhdsGT Y.pos] with r hr using (X.side _ (Y.near r hr).1).le

omit [IsManifold (𝓡∂ 1) ∞ M] in
/-- Different boundary points belong to different ends. -/
theorem unique [T2Space M] (Y : EndAt C₀ q) (h : X.s = Y.s) : p = q := by
  have e : X.e = Y.e := by
    have a := X.side_end Y
    have b := Y.side_end X
    rw [← h] at b
    rcases X.sign with s | s <;> rw [s] at a b <;> linarith
  have l := X.lim
  rw [h, e] at l
  exact tendsto_nhds_unique l Y.lim

end EndAt

end Arche.Lessons.Manifolds.BoundaryEnds
