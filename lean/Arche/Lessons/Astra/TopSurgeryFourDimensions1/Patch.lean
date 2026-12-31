import Arche.Lessons.Astra.TopSurgeryFourDimensions1.Polynomials
import Arche.Lessons.Manifolds.ChartFields
import Mathlib.Topology.Homotopy.Basic

namespace Arche.Lessons.Astra.TopSurgeryFourDimensions1.Patch
noncomputable section


open Set Metric Filter Function MeasureTheory Module
open scoped Manifold ContDiff Topology
open Arche.Lessons.Manifolds

open Arche.Lessons.Astra.TopSurgeryFourDimensions1 Arche.Lessons.Astra.TopSurgeryFourDimensions1.Shared

open Polynomials ChartFields


variable {E H Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y]


variable {K : Set X} {F : X → Y} {χ : X → ℝ} {S : Set (X × Y)}
  {φ : Chart I Y E}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ Y] in
/-- A uniform error tolerance for a single patch. S is the open
condition that all the other charts must still be usable. -/
lemma tolerance (k : IsCompact K) (cf : Continuous F)
    (hφ : MapsTo F K φ.source) (cχ : Continuous χ)
    (o : IsOpen S) (good : ∀ x, (x,F x) ∈ S) :
    ∃ ε > (0:ℝ), ∀ x ∈ K, ∀ u : E, ‖u‖ < ε →
      φ (F x) + χ x • u ∈ φ.target ∧ (x,φ.symm (φ (F x) + χ x • u)) ∈ S := by
  let v : X × E → E := fun z => φ (F z.1) + χ z.1 • z.2
  let T := {z : X × E | v z ∈ φ.target ∧ (z.1,φ.symm (v z)) ∈ S}
  have sub : K ×ˢ ({0} : Set E) ⊆ interior T := by
    rintro ⟨x,u⟩ ⟨hx,(hu : u = 0)⟩
    subst u
    change x ∈ K at hx
    have e : v (x,0) = φ (F x) := by simp [v]
    have w : v (x,0) ∈ φ.target := e.symm ▸ φ.map_source (hφ hx)
    have ca : ContinuousAt (φ ∘ F) x := (φ.contMDiffOn.continuousOn.continuousAt
      (φ.open_source.mem_nhds (hφ hx))).comp cf.continuousAt
    have cv : ContinuousAt v (x,0) :=
      (ca.fst' (y := (0:E))).add
        (((cχ.continuousAt (x := x)).fst' (y := (0:E))).smul continuousAt_snd)
    have cs := (φ.symm.contMDiffOn.continuousOn.continuousAt
      (φ.open_target.mem_nhds w)).comp cv
    have p : (x,φ.symm (v (x,0))) ∈ S := by
      have inv : φ.symm (v (x,0)) = F x := (congrArg φ.symm e).trans (φ.left_inv (hφ hx))
      rw [inv]; exact good x
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [cv (φ.open_target.mem_nhds w),
      (continuousAt_fst.prodMk cs) (o.mem_nhds p)] with z hz hd using ⟨hz,hd⟩
  obtain ⟨_,_,_,ov,hk,hz,h⟩ := generalized_tube_lemma k isCompact_singleton isOpen_interior sub
  obtain ⟨ε,pos,b⟩ := Metric.mem_nhds_iff.mp (ov.mem_nhds (hz rfl))
  exact ⟨ε,pos,fun x hx u hu => @interior_subset _ _ T (x,u) (h ⟨hk hx,b (by simpa using hu)⟩)⟩

omit [I.Boundaryless] [IsManifold I ∞ Y] in
/-- Smooth one more region without losing any earlier smoothness. -/
theorem patch (k : IsCompact K) (cf : Continuous F)
    (hφ : MapsTo F K φ.source) (cχ : ContMDiff J 𝓘(ℝ,ℝ) ∞ χ)
    (off : ∀ x ∉ K, χ x = 0) (o : IsOpen S) (good : ∀ x, (x,F x) ∈ S) :
    ∃ G : X → Y, Continuous G ∧ (∀ x, (x,G x) ∈ S) ∧ (∀ x ∉ K, G x = F x) ∧
      ∀ x, (ContMDiffAt J I ∞ F x ∨ (∀ᶠ z in 𝓝 x, χ z = 1)) → ContMDiffAt J I ∞ G x := by
  classical
  obtain ⟨ε,pε,tol⟩ := tolerance k cf hφ cχ.continuous o good
  obtain ⟨p,cp,hp⟩ := approximate k (φ.contMDiffOn.continuousOn.comp cf.continuousOn hφ) pε
  let a := fun x => φ (F x)
  let q := fun x => a x + χ x • (p x - a x)
  let G := fun x => if F x ∈ φ.source then φ.symm (q x) else F x
  have inside (x) (hx : x ∈ K) : q x ∈ φ.target ∧ (x,φ.symm (q x)) ∈ S :=
    tol x hx _ (hp x hx)
  have ex (x) (hx : x ∉ K) : G x = F x := by
    by_cases h : F x ∈ φ.source
    · simp [G,q,off x hx,h,a,φ.left_inv h]
    simp [G,h]
  have far (x) (hx : x ∉ K) : G =ᶠ[𝓝 x] F :=
    eventually_of_mem (k.isClosed.isOpen_compl.mem_nhds hx) fun z hz => ex z hz
  have near (x) (hx : x ∈ K) : G =ᶠ[𝓝 x] φ.symm ∘ q := by
    filter_upwards [cf.continuousAt (φ.open_source.mem_nhds (hφ hx))] with z hz
    exact ite_eq_left hz
  refine ⟨G,continuous_iff_continuousAt.mpr ?_,?_,ex,?_⟩
  · intro x
    by_cases hx : x ∈ K
    · have ca : ContinuousAt a x := (φ.contMDiffOn.continuousOn.continuousAt
        (φ.open_source.mem_nhds (hφ hx))).comp cf.continuousAt
      have cq : ContinuousAt q x := ca.add
        (cχ.continuous.continuousAt.smul (cp.continuous.continuousAt.sub ca))
      exact ((φ.symm.contMDiffOn.continuousOn.continuousAt
        (φ.open_target.mem_nhds (inside x hx).1)).comp cq).congr (near x hx).symm
    exact cf.continuousAt.congr (far x hx).symm
  · intro x
    by_cases hx : x ∈ K
    · rw [(near x hx).self_of_nhds]; exact (inside x hx).2
    rw [ex x hx]; exact good x
  · intro x sm
    by_cases hx : x ∈ K
    · have cq : ContMDiffAt J 𝓘(ℝ,E) ∞ q x := by
        rcases sm with l|r
        · have ca : ContMDiffAt J 𝓘(ℝ,E) ∞ a x :=
            (φ.contMDiffOn.contMDiffAt (φ.open_source.mem_nhds (hφ hx))).comp x l
          exact ca.add ((cχ x).smul ((cp x).sub ca))
        apply (cp x).congr_of_eventuallyEq
        filter_upwards [r] with z hz
        simp [q,hz]
      exact ((φ.symm.contMDiffOn.contMDiffAt
        (φ.open_target.mem_nhds (inside x hx).1)).comp x cq).congr_of_eventuallyEq (near x hx)
    exact (sm.resolve_right fun h => zero_ne_one ((off x hx).symm.trans h.self_of_nhds)
      ).congr_of_eventuallyEq (far x hx)

/-- Cover a compact region L by finitely many smaller patches in U.
Keep the graph inside all the chart conditions throughout the induction. -/
theorem cover {L U : Set X} (k : IsCompact L) (o : IsOpen U) (l : L ⊆ U)
    (cf : Continuous F) (old : ∀ x ∉ L, ContMDiffAt J I ∞ F x) :
    ∃ G : X → Y, ContMDiff J I ∞ G ∧ ∀ x ∉ U, G x = F x := by
  classical
  let ψ := fun i : L => chart I (F i)
  have ex (i : L) : ∃ K : Set X, ∃ χ : X → ℝ, IsCompact K ∧ K ⊆ U ∧
      MapsTo F K (ψ i).source ∧ ContMDiff J 𝓘(ℝ,ℝ) ∞ χ ∧
      (∀ z ∉ K, χ z = 0) ∧ (∀ᶠ z in 𝓝 (i:X), χ z = 1) := by
    obtain ⟨K,hK,hi,sub⟩ := exists_compact_subset
      (o.inter ((ψ i).open_source.preimage cf)) (x := (i:X))
      ⟨l i.property,mem_chart _⟩
    obtain ⟨χ,e,h,_⟩ := exists_contMDiffMap_one_nhds_of_subset_interior J
      (n := ⊤) isClosed_singleton (singleton_subset_iff.mpr hi)
    rw [nhdsSet_singleton] at e
    exact ⟨K,χ,hK,fun _ hz => (sub hz).1,fun _ hz => (sub hz).2,χ.contMDiff,h,e⟩
  choose K χ hk into maps cχ off one using ex
  let D := fun i => interior {z | χ i z = 1}
  obtain ⟨s,cov⟩ := k.elim_finite_subcover D (fun _ => isOpen_interior) (by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,mem_interior_iff_mem_nhds.mpr (one ⟨x,hx⟩)⟩)
  let W : L → Set (X × Y) := fun i => Prod.fst ⁻¹' (K i)ᶜ ∪ Prod.snd ⁻¹' (ψ i).source
  let B : Set (X × Y) := ⋂ i ∈ s, W i
  have op : IsOpen B := isOpen_biInter_finset fun i _ =>
    ((hk i).isClosed.isOpen_compl.preimage continuous_fst).union
      ((ψ i).open_source.preimage continuous_snd)
  have init (x : X) : (x,F x) ∈ B := by
    refine mem_iInter₂.mpr fun i _ => ?_
    by_cases h : x ∈ K i
    · exact .inr (maps i h)
    · exact .inl h
  have go (r : Finset L) (sub : r ⊆ s) :
      ∃ G : X → Y, Continuous G ∧ (∀ x, (x,G x) ∈ B) ∧ (∀ x ∉ U, G x = F x) ∧
        ∀ x, (x ∉ L ∨ ∃ i ∈ r, x ∈ D i) → ContMDiffAt J I ∞ G x := by
    induction r using Finset.induction_on with
    | empty => exact ⟨F,cf,init,fun _ _ => rfl,fun x h => old x (by simpa using h)⟩
    | @insert i r _ ih =>
      have si := sub (Finset.mem_insert_self i r)
      obtain ⟨G,cg,g,e,d⟩ := ih (Finset.Subset.trans (Finset.subset_insert i r) sub)
      have good : MapsTo G (K i) (ψ i).source := by
        intro x hx
        have h : (x,G x) ∈ W i := mem_iInter₂.mp (g x) i si
        exact h.resolve_left fun z => z hx
      obtain ⟨G',c',g',e',d'⟩ := patch (hk i) cg good (cχ i) (off i) op g
      refine ⟨G',c',g',fun x h => (e' x (fun y => h (into i y))).trans (e x h),?_⟩
      rintro x (hx|⟨j,hj,hx⟩)
      · exact d' x (.inl (d x (.inl hx)))
      rcases Finset.mem_insert.mp hj with rfl|h
      · exact d' x (.inr (mem_interior_iff_mem_nhds.mp hx))
      · exact d' x (.inl (d x (.inr ⟨j,h,hx⟩)))
  obtain ⟨G,_,_,e,d⟩ := go s (Finset.Subset.refl _)
  refine ⟨G,fun x => d x ?_,e⟩
  by_cases hx : x ∈ L
  · obtain ⟨i,hi,hx'⟩ := mem_iUnion₂.mp (cov hx)
    exact .inr ⟨i,hi,hx'⟩
  · exact .inl hx

/-- Step 1. Run the homotopy in the middle third. Smooth in the
larger open strip, then change the clock to restore both collars. -/
theorem smooth_homotopy {f₀ f₁ : C(Circle,Y)} (h : f₀.Homotopic f₁)
    (c₀ : ContMDiff (𝓡 1) I ∞ f₀) (c₁ : ContMDiff (𝓡 1) I ∞ f₁) :
    ∃ B : X → Y, ContMDiff J I ∞ B ∧
      (∀ t : ℝ, t ≤ 1/3 → ∀ z, B (z,t) = f₀ z) ∧
      (∀ t : ℝ, 2/3 ≤ t → ∀ z, B (z,t) = f₁ z) := by
  obtain ⟨H⟩ := h
  let G : X → Y := fun x => H.extend (clock x.2) x.1
  let L : Set X := univ ×ˢ Icc (1/4:ℝ) (3/4)
  let U : Set X := univ ×ˢ Ioo (1/6:ℝ) (5/6)
  have cg : Continuous G := ((H.extend.continuous.comp
    (clock_smooth.continuous.comp continuous_snd)).eval continuous_fst)
  have left (t : ℝ) (ht : t ≤ 1/3) (z : Circle) : G (z,t) = f₀ z := by
    change H.extend (clock t) z = _
    rw [clock_zero ht,H.extend_zero]
  have right (t : ℝ) (ht : 2/3 ≤ t) (z : Circle) : G (z,t) = f₁ z := by
    change H.extend (clock t) z = _
    rw [clock_one ht,H.extend_one]
  have old (x : X) (hx : x ∉ L) : ContMDiffAt J I ∞ G x := by
    by_cases h : x.2 < 1/3
    · apply (c₀.comp contMDiff_fst x).congr_of_eventuallyEq
      filter_upwards [continuousAt_snd (gt_mem_nhds h)] with z hz using left z.2 (le_of_lt hz) z.1
    have r : 2/3 < x.2 := by
      by_contra! hr
      exact hx ⟨mem_univ _,by linarith,by linarith⟩
    apply (c₁.comp contMDiff_fst x).congr_of_eventuallyEq
    filter_upwards [continuousAt_snd (lt_mem_nhds r)] with z hz using right z.2 (le_of_lt hz) z.1
  have l : L ⊆ U := prod_mono Subset.rfl (Icc_subset_Ioo (by norm_num) (by norm_num))
  obtain ⟨B,cb,e⟩ := cover (isCompact_univ.prod isCompact_Icc) (isOpen_univ.prod isOpen_Ioo)
    l cg old
  refine ⟨_,cb.comp (contMDiff_fst.prodMk (clock_smooth.contMDiff.comp contMDiff_snd)),?_,?_⟩
  · intro t ht z
    change B (z,clock t) = _
    rw [clock_zero ht,e (z,0) (by simp),left _ (by norm_num)]
  · intro t ht z
    change B (z,clock t) = _
    rw [clock_one ht,e (z,1) (by norm_num [U]),right _ (by norm_num)]

end
end Arche.Lessons.Astra.TopSurgeryFourDimensions1.Patch
