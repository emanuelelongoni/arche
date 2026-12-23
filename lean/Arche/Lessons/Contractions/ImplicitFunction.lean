import Mathlib
open Set Filter Topology Metric
namespace Arche.Lessons.Contractions.ImplicitFunction
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

noncomputable def dx (F : E × G → G) (p : E × G) :=
  (fderiv ℝ F p).comp (ContinuousLinearMap.inl ℝ E G)
noncomputable def dy (F : E × G → G) (p : E × G) :=
  (fderiv ℝ F p).comp (ContinuousLinearMap.inr ℝ E G)

/-- ana.contract.implicit-function.proof -/
theorem graph {U : Set (E × G)} (ho : IsOpen U) {F : E × G → G}
    (hf : ContDiffOn ℝ 1 F U) {a : E} {b : G} (ha : (a,b) ∈ U)
    (hz : F (a,b) = 0) (hi : (dy F (a,b)).IsInvertible) :
    ∃ r s : ℝ, 0 < r ∧ 0 < s ∧ ball a r ×ˢ ball b s ⊆ U ∧
    ∃ g : E → G, g a = b ∧ ContDiffOn ℝ 1 g (ball a r) ∧
      ∀ x ∈ ball a r, g x ∈ ball b s ∧
        (∀ y ∈ ball b s, F (x,y) = 0 ↔ y = g x) ∧
        HasFDerivAt g (-((dy F (x,g x)).inverse.comp (dx F (x,g x)))) x := by
  let := FiniteDimensional.completeSpace ℝ E
  let := FiniteDimensional.completeSpace ℝ G
  let H := fun p : E × G => (p.1,F p)
  let L := (ContinuousLinearMap.fst ℝ E G).prod (fderiv ℝ F (a,b))
  have inj : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    rintro ⟨u,v⟩ h
    have hu : u = 0 := congrArg Prod.fst h
    subst u
    obtain ⟨B,hB⟩ := hi
    have hv : B v = 0 := by
      change B.toContinuousLinearMap v = 0
      rw [hB]
      exact congrArg Prod.snd h
    simp [B.injective (hv.trans (map_zero B).symm)]
  let A := ContinuousLinearEquiv.ofBijective L
    (LinearMap.ker_eq_bot.mpr inj) (LinearMap.range_eq_top.mpr
      (LinearMap.injective_iff_surjective.mp inj))
  have c := hf.contDiffAt (ho.mem_nhds ha)
  have ch : ContDiffAt ℝ 1 H (a,b) := contDiffAt_fst.prodMk c
  have dh : HasFDerivAt H A.toContinuousLinearMap (a,b) :=
    (ContinuousLinearMap.fst ℝ E G).hasFDerivAt.prodMk
      (c.differentiableAt one_ne_zero).hasFDerivAt
  let e := ch.toOpenPartialHomeomorph H dh one_ne_zero
  have hs : (a,b) ∈ e.source := ch.mem_toOpenPartialHomeomorph_source dh one_ne_zero
  have he : e (a,b) = (a,0) := Prod.ext rfl hz
  have ht : (a, (0 : G)) ∈ e.target := he ▸ e.map_source hs
  have ce : ContDiffAt ℝ 1 e.symm (a,0) := by
    rw [← he]
    exact ch.to_localInverse dh one_ne_zero
  let i := fun x : E => (x,(0:G))
  let g := fun x => (e.symm (i x)).2
  have ci : ContDiff ℝ 1 i := by unfold i; fun_prop
  have cg : ContDiffAt ℝ 1 g a := (ce.comp a ci.contDiffAt).snd
  have ga : g a = b := by unfold g i; rw [← he,e.left_inv hs]
  have cy : ContinuousAt (dy F) (a,b) :=
    (c.continuousAt_fderiv one_ne_zero).clm_comp continuousAt_const
  obtain ⟨s,sp,S⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (ho.mem_nhds ha) (inter_mem (e.open_source.mem_nhds hs)
      (cy.eventually hi.eventually_nhds)))
  obtain ⟨r,rp,R⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (ball_mem_nhds a sp) (inter_mem (ci.continuous.continuousAt (x := a)
      (e.open_target.mem_nhds ht)) (inter_mem (cg.continuousAt
      (show ball b s ∈ 𝓝 (g a) by rw [ga]; exact ball_mem_nhds _ sp))
      (cg.eventually (by simp)))))
  have box {x : E} {y : G} (hx : x ∈ ball a r) (hy : y ∈ ball b s) :=
    S (show (x,y) ∈ ball (a,b) s by
      rw [mem_ball,Prod.dist_eq]; exact max_lt (R hx).1 hy)
  have root {x : E} (hx : x ∈ ball a r) : F (x,g x) = 0 := by
    have h : H (e.symm (i x)) = i x := e.right_inv (R hx).2.1
    have h1 : (e.symm (i x)).1 = x := congrArg Prod.fst h
    have h2 : F (e.symm (i x)) = 0 := congrArg Prod.snd h
    unfold g
    conv => lhs; arg 1; arg 1; rw [← h1]
    exact h2
  refine ⟨r,s,rp,sp,fun ⟨_,_⟩ h => (box h.1 h.2).1,g,ga,
    fun x hx => (R hx).2.2.2.contDiffWithinAt,?_⟩
  intro x hx
  obtain ⟨hy,cx⟩ := (R hx).2.2
  refine ⟨hy,?_,?_⟩
  · intro y h
    refine ⟨fun z => ?_,fun eq => eq.symm ▸ root hx⟩
    have eq : e (x,y) = i x := Prod.ext rfl z
    exact congrArg Prod.snd ((e.left_inv (box hx h).2.1).symm.trans (congrArg e.symm eq))
  have df := ((hf.contDiffAt (ho.mem_nhds (box hx hy).1)).differentiableAt one_ne_zero).hasFDerivAt
  have dg := (cx.differentiableAt one_ne_zero).hasFDerivAt
  have d := df.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk dg)
  have eq := d.unique ((hasFDerivAt_const (𝕜 := ℝ) (0:G) x).congr_of_eventuallyEq
    (Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) fun _ h => root h))
  convert dg using 1
  apply ContinuousLinearMap.ext
  intro u
  change -((dy F (x,g x)).inverse (dx F (x,g x) u)) = _
  rw [neg_eq_iff_eq_neg, (box hx hy).2.2.inverse_apply_eq,map_neg,← add_eq_zero_iff_eq_neg]
  unfold dx dy
  simp only [ContinuousLinearMap.comp_apply,← map_add]
  simpa using DFunLike.congr_fun eq u
end Arche.Lessons.Contractions.ImplicitFunction



