import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.Gaps

/-! The two circle points bracket every regular fibre. Cover the open disc away from the cuts first, then take closures. Pull the resulting strips back through the chart. -/

noncomputable section
namespace Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.Pave

open Set Metric Filter Topology
open scoped Classical Manifold ContDiff RealInnerProductSpace
open Function Arche.Lessons.Manifolds Arche.Lessons.Manifolds.ChartFields
open Curves RoundCharts Assembly Windows Projection Shared Gaps MatchEdges SheetDisc RimCuts VerticalEdges Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1
set_option linter.unusedSectionVars false
set_option maxHeartbeats 950000


lemma along_vertical {z : ℂ} {l u r : ℝ} (a : ‖(⟨z.re,l⟩ : ℂ)‖ ≤ r)
    (b : ‖(⟨z.re,u⟩ : ℂ)‖ ≤ r) (y : z.im ∈ Icc l u) : ‖z‖ ≤ r := by
  have cmp (t) (h : z.im ^ 2 ≤ t ^ 2) : ‖z‖ ≤ ‖(⟨z.re,t⟩ : ℂ)‖ := by
    have e := Complex.sq_norm_sub_sq_re (⟨z.re,t⟩ : ℂ)
    change ‖(⟨z.re,t⟩ : ℂ)‖ ^ 2 - z.re ^ 2 = t ^ 2 at e
    nlinarith [Complex.sq_norm_sub_sq_re z,norm_nonneg (⟨z.re,t⟩ : ℂ)]
  rcases le_total z.im 0 with h|h
  · exact (cmp l (by nlinarith [y.1])).trans a
  · exact (cmp u (by nlinarith [y.2])).trans b

lemma extremal {x y r : ℝ} (hr : 0 < r) (e : y ^ 2 = r ^ 2 - x ^ 2) :
    ‖(⟨x,y⟩ : ℂ)‖ = r := by
  have a := Complex.sq_norm_sub_sq_re (⟨x,y⟩ : ℂ)
  change ‖(⟨x,y⟩ : ℂ)‖ ^ 2 - x ^ 2 = y ^ 2 at a
  nlinarith [norm_nonneg (⟨x,y⟩ : ℂ)]

variable {M : Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold (𝓡 2) ∞ M] [IsManifold (𝓡 2) 1 M] [T2Space M]

variable {G : Sketch M} {D : Round M} (P : Project G D)

lemma circle (w : Window P.X) {x y} (hx : x ∈ Ioo w.a w.b)
    (hy : y ^ 2 = D.r ^ 2 - x ^ 2) : y ∈ heights P w x := by
  let z : ℂ := ⟨x,y⟩
  have e : ‖z‖ = D.r := extremal D.pos hy
  have m : z ∈ closedBall (0:ℂ) D.r := mem_closedBall_zero_iff.mpr e.le
  exact P.hit m (P.rim ⟨mem_source _ (D.sub m),by rw [right_inv _ (D.sub m),e]⟩) hx

lemma regular {z : ℂ} (hz : z ∈ ball (0:ℂ) D.r) (n : z.re ∉ P.X) :
    ∃ s : Gap P, z ∈ s.band.region := by
  have r := mem_ball_zero_iff.mp hz
  have h := abs_lt.mp ((Complex.abs_re_le_norm z).trans_lt r)
  obtain ⟨w,hw,_⟩ := Window.find P.fx P.neg P.pos (neg_lt_self D.pos) ⟨h.1.le,h.2.le⟩
  have hx : z.re ∈ Ioo w.a w.b :=
    ⟨lt_of_le_of_ne hw.1 (fun e => n (e ▸ w.left)),lt_of_le_of_ne hw.2 (fun e => n (e.symm ▸ w.right))⟩
  let t := Real.sqrt (D.r ^ 2 - z.re ^ 2)
  have f : z.im ^ 2 < D.r ^ 2 - z.re ^ 2 := by
    nlinarith [norm_nonneg z,Complex.sq_norm_sub_sq_re z]
  have pos := (sq_nonneg _).trans_lt f
  have p : 0 < t := Real.sqrt_pos.mpr pos
  have sq : t ^ 2 = D.r ^ 2 - z.re ^ 2 := Real.sq_sqrt pos.le
  have a := circle P w hx (show (-t)^2 = _ from (neg_sq t).trans sq)
  have b := circle P w hx sq
  have y : z.im ∈ Icc (-t) t := ⟨by nlinarith,by nlinarith⟩
  obtain ⟨v,hv,_⟩ := Window.find (finite_range _) a b (neg_lt_self p) y
  obtain ⟨s,m⟩ := Gap.of_pair hx v
  exact ⟨s,m z.im hv⟩

theorem cover : closedBall (0:ℂ) D.r ⊆ ⋃ s : Gap P, s.band.region := by
  have dense : Dense (Complex.re ⁻¹' P.Xᶜ) :=
    (P.fx.countable.dense_compl ℝ).preimage Complex.isOpenMap_re
  have h : IsClosed (⋃ s : Gap P, s.band.region) := isClosed_iUnion_of_finite fun _ =>
    (SheetDisc.compact _).isClosed
  have incl : ball (0:ℂ) D.r ∩ Complex.re ⁻¹' P.Xᶜ ⊆ ⋃ s : Gap P, s.band.region :=
    fun _ m => mem_iUnion.mpr (regular P m.1 m.2)
  rw [← closure_ball _ D.pos.ne']
  exact closure_minimal ((dense.open_subset_closure_inter isOpen_ball).trans
    (closure_minimal incl h)) h

variable {P} (s : Gap P)

lemma region : s.band.region ⊆ closedBall (0:ℂ) D.r := fun _ h => mem_closedBall_zero_iff.mpr
  (along_vertical (P.bounds s.lo h.1) (P.bounds s.hi h.1) h.2)

def tile : Sheet M := ⟨s.band,D.c,(region s).trans D.sub⟩

lemma inside : (tile s).closed ⊆ D.disc := by
  rintro _ ⟨z,h,rfl⟩
  exact D.of_z (region s h)

lemma outside : Disjoint (tile s).interior G.lines := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨z,h,rfl⟩ m
  have d := region s (belongs _ h)
  exact s.clear z.re h.1 z.im h.2 (P.hit d m h.1)

lemma apart (u : Gap P) (ne : s ≠ u) : Disjoint (tile s).interior (tile u).interior := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨z,h,rfl⟩ ⟨v,k,e⟩
  have eq : v = z := D.c.symm.injOn ((tile u).target (belongs _ k)) ((tile s).target (belongs _ h)) e
  subst v
  exact ne (Gap.unique h k)


lemma corner (g : P.Graph s.w) {x} (hx : x ∈ Icc s.w.a s.w.b) (m : x ∈ P.X) :
    D.c.symm ⟨x,P.height g x⟩ ∈ P.vertices := by
  obtain ⟨p,hp,e⟩ := P.follows g
  have b := mem_closedBall_zero_iff.mpr (P.bounds g hx)
  exact ⟨⟨G.included hp (e _ hx),D.of_z b⟩,by rw [right_inv _ (D.sub b)]; exact m⟩

lemma tips : Tips (tile s) P.vertices := by
  have a := corner s s.lo (left_mem_Icc.mpr s.w.ab.le) s.w.left
  have b := corner s s.lo (right_mem_Icc.mpr s.w.ab.le) s.w.right
  have c := corner s s.hi (right_mem_Icc.mpr s.w.ab.le) s.w.right
  have d := corner s s.hi (left_mem_Icc.mpr s.w.ab.le) s.w.left
  intro j
  fin_cases j
  · exact ⟨a,b⟩
  · exact ⟨b,c⟩
  · simpa [mark,tile,Band.pt,Band.lo,Band.hi,Gap.band] using And.intro c d
  · simpa [mark,tile,Band.pt,Band.lo,Band.hi,Gap.band] using And.intro d a

lemma vertical (p : (tile s).s.Segment) (h : vert p) :
    (tile s).edge p ∩ G.lines ⊆ P.vertices := by
  rintro _ ⟨⟨t,ht,rfl⟩,m⟩
  have k := (p.on_rim ht).1
  refine ⟨⟨m,D.of_z (region s k)⟩,?_⟩
  change (D.c (D.c.symm (p.line t))).re ∈ _
  rw [right_inv _ (D.sub (region s k))]
  rcases h with a|a
  · rw [Band.Segment.line,a]
    exact s.w.right
  · rw [Band.Segment.line,a]
    exact s.w.left

lemma graph (p : (tile s).s.Segment) (n : ¬vert p) :
    ∃ q ∈ G.C, (tile s).edge p ⊆ q.trace := by
  have h : p.side = 0 ∨ p.side = 2 := by
    unfold vert at n
    omega
  rcases h with e|e
  · obtain ⟨q,hq,u⟩ := P.follows s.lo
    refine ⟨q,hq,?_⟩
    rintro _ ⟨t,ht,rfl⟩
    have d := p.sub ht
    rw [Sheet.trace,comp_apply,Band.Segment.line,e]
    rw [e] at d
    exact u t d
  · obtain ⟨q,hq,u⟩ := P.follows s.hi
    refine ⟨q,hq,?_⟩
    rintro _ ⟨t,ht,rfl⟩
    have d := p.sub ht
    rw [Sheet.trace,comp_apply,Band.Segment.line,e]
    rw [e] at d
    exact u (-t) ⟨le_neg.mp d.2,neg_le.mp d.1⟩

theorem all (P : Project G D) (x : M) (hx : x ∈ D.disc) :
    ∃ s : Gap P, x ∈ (tile s).closed := by
  obtain ⟨s,h⟩ := mem_iUnion.mp (cover P (mem_closedBall_zero_iff.mpr hx.2))
  exact ⟨s,D.c x,h,left_inv _ hx.1⟩

end Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.Pave
