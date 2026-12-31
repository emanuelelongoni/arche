import Arche.Lessons.Astra.AnaContractionOSmallGapsAnalysis1.Escape

namespace Arche.Lessons.Astra.AnaContractionOSmallGapsAnalysis1.Linear
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open Arche.Lessons.Contractions.Gronwall
open Arche.Lessons.Astra.AnaContractionOSmallGapsAnalysis1.Shared

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {a c s t : ℝ} {b ω : WithTop ℝ} {U K : Set E} {F : ℝ × E → E} {p : E}
  {x y : ℝ → E} {S : Set ℝ}

variable {A : ℝ → E →L[ℝ] E} {g : ℝ → E}

omit [FiniteDimensional ℝ E] in
lemma cont {D : Set E} (ca : ContinuousOn A S) (cg : ContinuousOn g S) :
    ContinuousOn (affine A g) (S ×ˢ D) :=
  ((ca.comp continuousOn_fst (show MapsTo Prod.fst (S ×ˢ D) S from fun _ hu => hu.1)).clm_apply continuousOn_snd).add
    (cg.comp continuousOn_fst (show MapsTo Prod.fst (S ×ˢ D) S from fun _ hu => hu.1))

omit [FiniteDimensional ℝ E] in
lemma affineLaw (ab : (a : WithTop ℝ) < b) (ca : ContinuousOn A (span a b))
    (cg : ContinuousOn g (span a b)) : Law a b univ (affine A g) := by
  refine ⟨ab,isOpen_univ,cont ca cg,?_⟩
  intro c _ cb z r _
  obtain ⟨L,bd⟩ := isCompact_Icc.exists_bound_of_continuousOn (ca.mono (toSpan (a := a) cb))
  refine ⟨L,fun t ht x _ y _ => ?_⟩
  rw [affine,affine,add_sub_add_right_eq_sub, ← map_sub]
  exact ((A t).le_opNorm _).trans (mul_le_mul_of_nonneg_right (bd t ht) (norm_nonneg _))

/-- The non-homogeneous term is bounded over the entire time window, even
when the trajectory is known only up to the evaluation time. -/
theorem growth {L m w : ℝ} (at' : a ≤ t) (tw : t ≤ w) (ca : ContinuousOn A (Icc a t))
    (cg : ContinuousOn g (Icc a t)) (hl : 0 ≤ L) (hm : 0 ≤ m)
    (bl : ∀ s ∈ Icc a t, ‖A s‖ ≤ L) (bm : ∀ s ∈ Icc a t, ‖g s‖ ≤ m)
    (hx : Solves (affine A g) univ (Icc a t) x) :
    ‖x t‖ ≤ (‖x a‖ + m * (w-a)) * Real.exp (L * (w-a)) := by
  have cf : ContinuousOn (fun u => A u (x u) + g u) (Icc a t) := (ca.clm_apply hx.cont).add cg
  have aw := at'.trans tw
  have nw : 0 ≤ w-a := sub_nonneg.mpr aw
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (sub_le_sub_right tw a) hl))
    (show 0 ≤ ‖x a‖ + m * (w-a) by positivity))
  apply gronwall hx.cont.norm hl _ (right_mem_Icc.mpr at')
  intro s hs
  have eq := recover (x := x) cf hx.deriv hs
  have bd := intervalIntegral.norm_integral_le_integral_norm
    (f := fun u => A u (x u) + g u) (μ := volume) hs.1
  have ig : IntervalIntegrable (fun z => L * ‖x z‖) volume a s :=
    integ (continuousOn_const (c := L) |>.mul hx.cont.norm) hs
  have le := bd.trans (intervalIntegral.integral_mono_on hs.1 (integ cf.norm hs)
    (ig.add (intervalIntegrable_const (c := m))) (fun u hu => by
      have mem : u ∈ Icc a t := ⟨hu.1,hu.2.trans hs.2⟩
      exact (norm_add_le _ _).trans (add_le_add
        (((A u).le_opNorm _).trans (mul_le_mul_of_nonneg_right (bl u mem) (norm_nonneg _)))
        (bm u mem))))
  rw [eq,intervalIntegral.integral_add ig intervalIntegrable_const,intervalIntegral.integral_const,
    smul_eq_mul,intervalIntegral.integral_const_mul] at le
  have add := norm_le_norm_add_norm_sub' (x s) (x a)
  have := mul_le_mul_of_nonneg_left (sub_le_sub_right (hs.2.trans tw) a) hm
  linarith

/-- Step 5. An early endpoint would trap the solution in a compact ball. -/
theorem global (ab : (a : WithTop ℝ) < b) (ca : ContinuousOn A (span a b))
    (cg : ContinuousOn g (span a b)) (p : E) : UniqueOn (affine A g) a p (span a b) := by
  have law := affineLaw ab ca cg
  obtain ⟨ω,x,m⟩ := Longest.longest law (mem_univ p)
  have eq : ω = b := by
    refine m.le.eq_or_lt.resolve_right fun early => ?_
    obtain ⟨w,rfl,wb⟩ := WithTop.lt_iff_exists_coe.mp early
    have aw := WithTop.coe_lt_coe.mp m.pos
    have sub : Icc a w ⊆ span a b := toSpan wb
    obtain ⟨L,bl⟩ := isCompact_Icc.exists_bound_of_continuousOn (ca.mono sub)
    obtain ⟨M,bm⟩ := isCompact_Icc.exists_bound_of_continuousOn (cg.mono sub)
    have hl := (norm_nonneg _).trans (bl _ (left_mem_Icc.mpr aw.le))
    have hm := (norm_nonneg _).trans (bm _ (left_mem_Icc.mpr aw.le))
    let R := (‖x a‖ + M * (w-a)) * Real.exp (L * (w-a))
    apply wb.ne
    refine Escape.stays law m (isCompact_closedBall (0:E) R) (subset_univ _) ?_
    intro t ht
    have tw := (WithTop.coe_lt_coe.mp ht.2).le
    have small : Icc a t ⊆ Icc a w := Icc_subset_Icc_right tw
    rw [mem_closedBall,dist_zero_right]
    exact growth ht.1 tw (ca.mono (small.trans sub)) (cg.mono (small.trans sub)) hl hm
      (fun r hr => bl r (small hr)) (fun r hr => bm r (small hr))
      (m.sol.mono (toSpan ht.2))
  subst ω
  exact ⟨x,m.sol,m.initial,fun y hy e => (m.restrict _ y (starts ab le_rfl) hy e).2⟩
end
end Arche.Lessons.Astra.AnaContractionOSmallGapsAnalysis1.Linear

