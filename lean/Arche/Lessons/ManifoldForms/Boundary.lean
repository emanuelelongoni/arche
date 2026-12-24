import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Arche.Lessons.ManifoldForms.HalfSpace
import Arche.Lessons.ManifoldForms.Orient

/-! The boundary of a manifold, its charts and one piece of Stokes' theorem: Step 2 of
`geo.manifolds.stokes.proof`. -/

set_option linter.unusedSectionVars false
noncomputable section
open Set Filter Function IsManifold MeasureTheory
open scoped Manifold ContDiff Topology
namespace Arche.Lessons.ManifoldForms.Boundary
open Wedge Charts Space Integral HalfSpace Orient

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]

/-- The model of a manifold with boundary. -/
abbrev J (n : ℕ) := 𝓡∂ (n + 1)

lemma D_id (p : M) : D (J n) (J n) (id : M → M) p = .id ℝ (E (n + 1)) := mfderiv_id

lemma ic_dc_apply {φ : OpenPartialHomeomorph M (EuclideanHalfSpace (n + 1))}
    (h : φ ∈ maximalAtlas (J n) ∞ M) {p : M} (hp : p ∈ φ.source) (v : E (n + 1)) :
    ic (J n) φ (φ.extend (J n) p) (dc (J n) φ p v) = v := DFunLike.congr_fun (ic_dc h hp) v
lemma dc_ic_apply {φ : OpenPartialHomeomorph M (EuclideanHalfSpace (n + 1))}
    (h : φ ∈ maximalAtlas (J n) ∞ M) {p : M} (hp : p ∈ φ.source) (v : E (n + 1)) :
    dc (J n) φ p (ic (J n) φ (φ.extend (J n) p) v) = v := DFunLike.congr_fun (dc_ic h hp) v

section flat
variable [IsManifold (J n) ∞ M] {φ ψ : OpenPartialHomeomorph M (EuclideanHalfSpace (n + 1))} {p : M}

/-- The derivative of a change of charts of the half space. -/
lemma change_deriv (hφ : φ ∈ maximalAtlas (J n) ∞ M) (hψ : ψ ∈ maximalAtlas (J n) ∞ M)
    (h1 : p ∈ φ.source) (h2 : p ∈ ψ.source) :
    HasFDerivWithinAt (fun x => (loc (J n) (J n) φ ψ id x) 0)
      ((EuclideanSpace.proj 0 : E (n + 1) →L[ℝ] ℝ).comp
        ((dc (J n) ψ p).comp (ic (J n) φ (φ.extend (J n) p)))) (R n) (φ.extend (J n) p) := by
  have g := ((loc_smooth contMDiff_id hφ hψ h1 h2).differentiableWithinAt (by simp)).hasFDerivWithinAt
  rw [loc_deriv contMDiff_id hφ hψ h1 h2, D_id, ContinuousLinearMap.id_comp] at g
  exact (EuclideanSpace.proj 0 : E (n + 1) →L[ℝ] ℝ).hasFDerivAt.comp_hasFDerivWithinAt _ g

lemma change_val (h1 : p ∈ φ.source) : loc (J n) (J n) φ ψ id (φ.extend (J n) p) = ψ.extend (J n) p := by
  unfold loc; rw [leftInv h1]; rfl

lemma nonneg0 (x : E (n + 1)) : 0 ≤ (loc (J n) (J n) φ ψ id x) 0 := mem_R.1 in_range

lemma flat_zero (hφ : φ ∈ maximalAtlas (J n) ∞ M) (hψ : ψ ∈ maximalAtlas (J n) ∞ M)
    (h1 : p ∈ φ.source) (h2 : p ∈ ψ.source) (h0 : (φ.extend (J n) p) 0 = 0) :
    (ψ.extend (J n) p) 0 = 0 := by
  by_contra h
  have h3 : 0 < (ψ.extend (J n) p) 0 := lt_of_le_of_ne (mem_R.1 in_range) (Ne.symm h)
  have g := (change_deriv hψ hφ h2 h1).hasFDerivAt (R_int h3)
  have mn : IsLocalMin (fun x => (loc (J n) (J n) ψ φ id x) 0) (ψ.extend (J n) p) :=
    Eventually.of_forall fun x => by
      change (loc (J n) (J n) ψ φ id (ψ.extend (J n) p)) 0 ≤ _
      rw [change_val h2, h0]; exact nonneg0 x
  have z := mn.hasFDerivAt_eq_zero g
  have h4 := DFunLike.congr_fun z (dc (J n) ψ p (ic (J n) φ (φ.extend (J n) p) (e 0)))
  change (dc (J n) φ p (ic (J n) ψ _ (dc (J n) ψ p _))) 0 = 0 at h4
  rw [ic_dc_apply hψ h2, dc_ic_apply hφ h1] at h4
  simp [e] at h4

/-- At a boundary point the first coordinate of a tangent vector has the same sign in all charts. -/
lemma flat_sign (hφ : φ ∈ maximalAtlas (J n) ∞ M) (hψ : ψ ∈ maximalAtlas (J n) ∞ M)
    (h1 : p ∈ φ.source) (h2 : p ∈ ψ.source) (h0 : (φ.extend (J n) p) 0 = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ u, (dc (J n) ψ p u) 0 = c * (dc (J n) φ p u) 0 := by
  have g := change_deriv hφ hψ h1 h2
  set T := (dc (J n) ψ p).comp (ic (J n) φ (φ.extend (J n) p))
  have hT : ∀ u, T (dc (J n) φ p u) = dc (J n) ψ p u := fun u =>
    congrArg _ (DFunLike.congr_fun (ic_dc hφ h1) u)
  have mn : IsLocalMinOn (fun x => (loc (J n) (J n) φ ψ id x) 0) (R n) (φ.extend (J n) p) :=
    Eventually.of_forall fun x => by
      change (loc (J n) (J n) φ ψ id (φ.extend (J n) p)) 0 ≤ _
      rw [change_val h1, flat_zero hφ hψ h1 h2 h0]; exact nonneg0 x
  have pos (y : E (n + 1)) (hy : 0 ≤ y 0) : 0 ≤ (T y) 0 :=
    mn.hasFDerivWithinAt_nonneg g (mem_posTangentConeAt_of_segment_subset
      ((𝓡∂ (n + 1)).convex_range.segment_subset in_range (mem_R.2 (by
        change 0 ≤ (φ.extend (J n) p) 0 + y 0; rw [h0, zero_add]; exact hy))))
  have ker (y : E (n + 1)) (hy : y 0 = 0) : (T y) 0 = 0 := by
    refine le_antisymm ?_ (pos y hy.ge)
    have := pos (-y) (by change 0 ≤ -(y 0); rw [hy, neg_zero])
    rw [map_neg] at this
    change 0 ≤ -((T y) 0) at this; linarith
  have form (y : E (n + 1)) : (T y) 0 = (T (e 0)) 0 * y 0 := by
    have := ker (y - y 0 • e 0) (by simp [e])
    rw [map_sub, map_smul] at this
    change (T y) 0 - y 0 * (T (e 0)) 0 = 0 at this; linarith
  refine ⟨(T (e 0)) 0, lt_of_le_of_ne (pos _ (by simp [e])) fun h => ?_, fun u => by rw [← hT, form]⟩
  have h7 := form (dc (J n) φ p (ic (J n) ψ (ψ.extend (J n) p) (e 0)))
  rw [hT, ← h, zero_mul, dc_ic_apply hψ h2] at h7
  simp [e] at h7

lemma mem_bd (hφ : φ ∈ maximalAtlas (J n) ∞ M) (h1 : p ∈ φ.source) :
    p ∈ (J n).boundary M ↔ (φ.extend (J n) p) 0 = 0 := by
  have h2 : p ∈ (J n).boundary M ↔ ((chartAt (EuclideanHalfSpace (n + 1)) p).extend (J n) p) 0 = 0 := by
    change extChartAt (J n) p p ∈ frontier (range (J n)) ↔ _
    rw [frontier_range_modelWithCornersEuclideanHalfSpace]
    exact eq_comm
  rw [h2]
  exact ⟨flat_zero (chart_mem_maximalAtlas p) hφ (mem_chart_source _ p) h1,
    flat_zero hφ (chart_mem_maximalAtlas p) h1 (mem_chart_source _ p)⟩
end flat

/-- `N` with the map `f` is the boundary of `M`, as a manifold of dimension `n`: `f` is a smooth
embedding onto the set of the boundary points with injective derivatives. -/
structure IsBoundary {N : Type*} [TopologicalSpace N] [ChartedSpace (E n) N] (f : N → M) : Prop where
  smooth : ContMDiff (𝓡 n) (J n) ∞ f
  emb : Topology.IsEmbedding f
  imm : ∀ q, Injective (D (𝓡 n) (J n) f q)
  range : range f = (J n).boundary M

section side
variable [IsManifold (J n) ∞ M] {N : Type*} [TopologicalSpace N] [ChartedSpace (E n) N] {f : N → M}
  (hf : IsBoundary (n := n) f)
include hf

/-- The coordinates `x_2, …, x_m`. -/
def tail : E (n + 1) →L[ℝ] E n :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => EuclideanSpace.proj i.succ)

omit hf in
lemma tail_apply (x : E (n + 1)) (i : Fin n) : (tail x) i = x i.succ := rfl
omit hf in
lemma edge_tail {x : E (n + 1)} (h : x 0 = 0) : edge (tail x).ofLp = x := by
  ext i; refine Fin.cases h.symm (fun j => rfl) i
omit hf in
lemma tail_edge (y : E n) : tail (edge y.ofLp) = y := by ext i; rfl
omit hf in
lemma edge_cont : Continuous fun y : E n => edge y.ofLp := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  refine Fin.cases continuous_const (fun j => ?_) i
  exact (EuclideanSpace.proj (𝕜 := ℝ) j).continuous

lemma f_zero (κ : SChart (J n) M) {q : N} (hq : f q ∈ κ.φ.source) : (κ.f (f q)) 0 = 0 := by
  have h : f q ∈ (J n).boundary M := hf.range ▸ mem_range_self q
  change κ.ε * (κ.φ.extend (J n) (f q)) 0 = 0
  rw [(mem_bd κ.mem hq).1 h, mul_zero]

/-- The derivative of the inclusion in a chart. -/
def Dκ (_ : IsBoundary (n := n) f) (κ : SChart (J n) M) (q : N) : E n →L[ℝ] E (n + 1) :=
  (κ.Df (f q)).comp (D (𝓡 n) (J n) f q)

lemma Dκ_deriv (κ : SChart (J n) M) {q : N} (hq : f q ∈ κ.φ.source) :
    HasMFDerivAt (𝓡 n) 𝓘(ℝ, E (n + 1)) (κ.f ∘ f) q (Dκ hf κ q) :=
  (κ.f_deriv hq).comp q ((hf.smooth q).mdifferentiableAt (by simp)).hasMFDerivAt

lemma D_zero (κ : SChart (J n) M) {q : N} (hq : f q ∈ κ.φ.source) (v : E n) : (Dκ hf κ q v) 0 = 0 := by
  have h1 := (EuclideanSpace.proj 0 : E (n + 1) →L[ℝ] ℝ).hasFDerivAt.hasMFDerivAt.comp q (Dκ_deriv hf κ hq)
  have h2 : (EuclideanSpace.proj 0 : E (n + 1) →L[ℝ] ℝ) ∘ (κ.f ∘ f) =ᶠ[𝓝 q] fun _ => 0 := by
    filter_upwards [(κ.φ.open_source.preimage hf.smooth.continuous).mem_nhds hq] with r hr
    exact f_zero hf κ hr
  have h3 := (h1.congr_of_eventuallyEq h2.symm).mfderiv
  rw [mfderiv_const] at h3
  exact (DFunLike.congr_fun h3 v).symm

lemma side_inj (κ : SChart (J n) M) {q : N} (hq : f q ∈ κ.φ.source) :
    Injective (tail.comp (Dκ hf κ q)) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have h1 : Dκ hf κ q v = 0 := by
    rw [← edge_tail (D_zero hf κ hq v)]
    change edge (tail.comp (Dκ hf κ q) v).ofLp = 0
    rw [hv]; ext i; exact Fin.cases rfl (fun j => rfl) i
  have h2 := DFunLike.congr_fun (κ.Di_Df hq) (D (𝓡 n) (J n) f q v)
  change κ.Di (f q) (Dκ hf κ q v) = D (𝓡 n) (J n) f q v at h2
  rw [h1, map_zero] at h2
  exact (injective_iff_map_eq_zero _).1 (hf.imm q) v h2.symm

open Classical in
/-- The inverse derivative. -/
def sideD (κ : SChart (J n) M) (q : N) : E n →L[ℝ] E n :=
  if hq : f q ∈ κ.φ.source then
    (LinearEquiv.ofInjectiveEndo (tail.comp (Dκ hf κ q) : E n →ₗ[ℝ] E n)
      (side_inj hf κ hq)).symm.toContinuousLinearEquiv
  else 0

lemma edge_src (κ : SChart (J n) M) {y : E n} (hy : edge y.ofLp ∈ κ.img) :
    ∃ q, f q ∈ κ.φ.source ∧ κ.f (f q) = edge y.ofLp := by
  have h1 := κ.inv_mem hy
  have h2 : κ.inv (edge y.ofLp) ∈ range f := by
    rw [hf.range, mem_bd κ.mem h1]
    have h3 : (κ.f (κ.inv (edge y.ofLp))) 0 = 0 := by rw [κ.f_inv hy]; rfl
    exact (mul_eq_zero.1 (h3 : κ.ε * _ = 0)).resolve_left fun h => by
      have := κ.sq; rw [h] at this; simp at this
  obtain ⟨q, hq⟩ := h2
  exact ⟨q, by rw [hq]; exact h1, by rw [hq, κ.f_inv hy]⟩

lemma side_image (κ : SChart (J n) M) :
    (fun q => tail (κ.f (f q))) '' (f ⁻¹' κ.φ.source) = (fun y : E n => edge y.ofLp) ⁻¹' κ.img := by
  ext y
  constructor
  · rintro ⟨q, hq, rfl⟩
    change edge (tail (κ.f (f q))).ofLp ∈ κ.img
    rw [edge_tail (f_zero hf κ hq)]; exact κ.f_mem hq
  · intro hy
    obtain ⟨q, h1, h2⟩ := edge_src hf κ hy
    exact ⟨q, h1, by change tail (κ.f (f q)) = y; rw [h2, tail_edge]⟩

/-- The coordinates `x_2, …, x_m` on the boundary. -/
def side (κ : SChart (J n) M) : WChart (𝓡 n) N where
  U := f ⁻¹' κ.φ.source
  isOpen := κ.φ.open_source.preimage hf.smooth.continuous
  f := fun q => tail (κ.f (f q))
  Df := fun q => tail.comp (Dκ hf κ q)
  Di := sideD hf κ
  inj := fun q hq r hr h => by
    refine hf.emb.injective ?_
    rw [← κ.inv_f hq, ← κ.inv_f hr, ← edge_tail (f_zero hf κ hq), ← edge_tail (f_zero hf κ hr)]
    exact congrArg (fun y : E n => κ.inv (edge y.ofLp)) h
  deriv := fun q hq => tail.hasFDerivAt.hasMFDerivAt.comp q (Dκ_deriv hf κ hq)
  Df_Di := fun q hq => by
    unfold sideD; rw [dite_eq_left (show f q ∈ κ.φ.source from hq)]
    ext1 v
    exact LinearEquiv.apply_symm_apply (LinearEquiv.ofInjectiveEndo
      (tail.comp (Dκ hf κ q) : E n →ₗ[ℝ] E n) (side_inj hf κ hq)) v
  Di_Df := fun q hq => by
    unfold sideD; rw [dite_eq_left (show f q ∈ κ.φ.source from hq)]
    ext1 v
    exact LinearEquiv.symm_apply_apply (LinearEquiv.ofInjectiveEndo
      (tail.comp (Dκ hf κ q) : E n →ₗ[ℝ] E n) (side_inj hf κ hq)) v
  measurable := by
    rw [side_image hf κ]
    exact edge_cont.measurable (img_meas κ)

/-- The tangent vectors of the coordinates on the boundary. -/
lemma side_vec (κ : SChart (J n) M) {q : N} (hq : f q ∈ κ.φ.source) (i : Fin n) :
    D (𝓡 n) (J n) f q ((side hf κ).Di q (e i)) = κ.Di (f q) (e i.succ) := by
  have h1 := DFunLike.congr_fun ((side hf κ).Df_Di q hq) (e i)
  change tail (Dκ hf κ q ((side hf κ).Di q (e i))) = e i at h1
  have h2 := edge_tail (D_zero hf κ hq ((side hf κ).Di q (e i)))
  rw [h1] at h2
  have h3 := DFunLike.congr_fun (κ.Di_Df hq) (D (𝓡 n) (J n) f q ((side hf κ).Di q (e i)))
  change κ.Di (f q) (Dκ hf κ q _) = _ at h3
  rw [← h2] at h3
  refine h3.symm.trans (congrArg _ ?_)
  ext j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [e, edge]
  · simp [e, edge, Pi.single_apply]

/-! ### One piece -/

open Classical in
/-- The expression of a form in a chart, extended by `0`. -/
def ext0 (φ : OpenPartialHomeomorph M (EuclideanHalfSpace (n + 1))) (w : M → Λ (E (n + 1)) n)
    (x : E (n + 1)) : Λ (E (n + 1)) n := if x ∈ (φ.extend (J n)).target then read (J n) φ w x else 0

omit hf in
/-- Step 2 for a form with support in one chart onto a subset of `{0 ≤ x_1}`. -/
theorem piece (κ : SChart (J n) M) (hκ : κ.ε = 1) {w : M → Λ (E (n + 1)) n} (hw : Smooth (J n) w)
    (hc : HasCompactSupport w) (hs : tsupport w ⊆ κ.φ.source) :
    κ.int (d (J n) w) = -∫ y : E n, ext0 κ.φ w (edge y.ofLp) (fun i : Fin n => e i.succ) := by
  have im : κ.img = (κ.φ.extend (J n)).target := by
    ext x; change κ.ε • x ∈ (κ.φ.extend (J n)).target ↔ _; rw [hκ, one_smul]
  let K := κ.φ.extend (J n) '' tsupport w
  have cK : IsCompact K := hc.isCompact.image_of_continuousOn
    ((by simpa using κ.φ.continuousOn_extend (I := J n) :
      ContinuousOn (κ.φ.extend (J n)) κ.φ.source).mono hs)
  have zK : ∀ x ∉ K, ext0 κ.φ w x = 0 := by
    intro x hx
    unfold ext0
    split_ifs with h
    · have h1 : w ((κ.φ.extend (J n)).symm x) = 0 := by
        by_contra h2
        exact hx ⟨_, subset_tsupport w h2, rightInv h⟩
      unfold Charts.read; rw [h1]; rfl
    · rfl
  have near0 {x} (hx : x ∈ (κ.φ.extend (J n)).target) :
      ext0 κ.φ w =ᶠ[𝓝[R n] x] read (J n) κ.φ w := by
    obtain ⟨p, hp, rfl⟩ : ∃ p, p ∈ κ.φ.source ∧ κ.φ.extend (J n) p = x := ⟨_, symm_mem hx, rightInv hx⟩
    filter_upwards [κ.φ.extend_target_mem_nhdsWithin hp] with y hy
    exact ite_eq_left hy
  have off {x} (hx : x ∉ (κ.φ.extend (J n)).target) : ext0 κ.φ w =ᶠ[𝓝[R n] x] fun _ => 0 := by
    refine nhdsWithin_le_nhds ?_
    filter_upwards [cK.isClosed.isOpen_compl.mem_nhds fun h => hx (by
      obtain ⟨p, hp, rfl⟩ := h; exact image_mem (hs hp))] with y hy using zK y hy
  have sW : ∀ x ∈ R n, ContDiffWithinAt ℝ ∞ (ext0 κ.φ w) (R n) x := by
    intro x hx
    by_cases h : x ∈ (κ.φ.extend (J n)).target
    · exact (hw κ.φ κ.mem x h).congr_of_eventuallyEq_of_mem (near0 h) hx
    · exact contDiffWithinAt_const.congr_of_eventuallyEq_of_mem (off h) hx
  rw [← half sW cK zK]
  unfold SChart.int
  rw [setIntegral_congr_fun (g := fun x => extDerivWithin (ext0 κ.φ w) (R n) x e) (img_meas κ) fun x hx => ?_]
  · symm
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (𝓡∂ (n + 1)).isClosed_range.measurableSet
      (by rw [im]; exact κ.φ.extend_target_subset_range) fun x hx => ?_
    have h3 := off (fun h => hx.2 (im ▸ h))
    have h4 : extDerivWithin (fun _ => (0 : Λ (E (n + 1)) n)) (R n) x =
        ContinuousAlternatingMap.alternatizeUncurryFin
          (fderivWithin ℝ (fun _ => (0 : Λ (E (n + 1)) n)) (R n) x) := rfl
    rw [h3.extDerivWithin_eq_of_mem hx.1, h4, fderivWithin_const_apply,
      show ContinuousAlternatingMap.alternatizeUncurryFin (0 : E (n + 1) →L[ℝ] Λ (E (n + 1)) n) = 0 from
        map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (E (n + 1)) ℝ)]
    rfl
  · have hx' : x ∈ (κ.φ.extend (J n)).target := im ▸ hx
    have h1 : κ.coeff (d (J n) w) x = read (J n) κ.φ (d (J n) w) x e := by
      have e1 : κ.inv x = (κ.φ.extend (J n)).symm x := by unfold SChart.inv; rw [hκ, one_smul]
      unfold SChart.coeff SChart.Di
      rw [e1, rightInv hx', hκ, one_smul]; rfl
    change κ.coeff _ x = extDerivWithin (ext0 κ.φ w) (R n) x e
    rw [h1, read_d κ.mem hw hx', (near0 hx').extDerivWithin_eq_of_mem (κ.φ.extend_target_subset_range hx')]

/-- The value of the extended form at a boundary point. -/
lemma ext0_edge (κ : SChart (J n) M) (hκ : κ.ε = 1) (w : M → Λ (E (n + 1)) n) {q : N}
    (hq : f q ∈ κ.φ.source) :
    ext0 κ.φ w (κ.f (f q)) (fun i : Fin n => e i.succ) =
      pull (𝓡 n) (J n) f w q fun i => (side hf κ).Di q (e i) := by
  have h1 : κ.f (f q) = κ.φ.extend (J n) (f q) := by unfold SChart.f; rw [hκ, one_smul]
  unfold ext0
  rw [h1, ite_eq_left (image_mem hq)]
  change w _ (fun i => ic (J n) κ.φ _ (e i.succ)) = w (f q) fun i => D (𝓡 n) (J n) f q _
  rw [leftInv hq]
  congr 1; funext i
  rw [side_vec hf κ hq]
  unfold SChart.Di; rw [hκ, one_smul]

omit hf in
lemma ext0_out (κ : SChart (J n) M) (hκ : κ.ε = 1) (w : M → Λ (E (n + 1)) n) {x : E (n + 1)}
    (hx : x ∉ κ.img) : ext0 κ.φ w x = 0 :=
  ite_eq_right fun h => hx (by change κ.ε • x ∈ (κ.φ.extend (J n)).target; rw [hκ, one_smul]; exact h)

lemma side_int [Nonempty N] (κ : SChart (J n) M) (hκ : κ.ε = 1) (w : M → Λ (E (n + 1)) n) :
    (side hf κ).int (pull (𝓡 n) (J n) f w) =
      ∫ y : E n, ext0 κ.φ w (edge y.ofLp) (fun i : Fin n => e i.succ) := by
  have im : (side hf κ).f '' (side hf κ).U = (fun y : E n => edge y.ofLp) ⁻¹' κ.img := side_image hf κ
  unfold WChart.int
  rw [setIntegral_congr_fun (g := fun y : E n => ext0 κ.φ w (edge y.ofLp) fun i : Fin n => e i.succ)
    (side hf κ).measurable, setIntegral_eq_integral_of_forall_compl_eq_zero]
  · intro y hy
    rw [im] at hy
    rw [ext0_out κ hκ w hy]; rfl
  · rintro _ ⟨q, hq, rfl⟩
    change (side hf κ).coeff _ _ = ext0 κ.φ w (edge (tail (κ.f (f q))).ofLp) _
    rw [edge_tail (f_zero hf κ hq), ext0_edge hf κ hκ w hq]
    unfold WChart.coeff; rw [(side hf κ).inv_f hq]
end side

end Arche.Lessons.ManifoldForms.Boundary
