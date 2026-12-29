import Arche.Lessons.Astra.AnaContractionOSmallGapsAnalysis1.Shared

namespace Arche.Lessons.Astra.AnaContractionOSmallGapsAnalysis1.Partials
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open Arche.Lessons.Contractions.Gronwall
open Arche.Lessons.Astra.AnaContractionOSmallGapsAnalysis1.Shared

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {a c s t : ℝ} {b ω : WithTop ℝ} {U K : Set E} {F : ℝ × E → E} {p : E}
  {x y : ℝ → E} {S : Set ℝ}

variable {ι : Type*} [Fintype ι] {e : Module.Basis ι ℝ E}
  {D : ι → ℝ × E → E}

omit [FiniteDimensional ℝ E] in
lemma along {f : E → E} {u v d : E}
    (h : HasLineDerivAt ℝ f d (u + s • v) v) :
    HasDerivAt (fun t : ℝ => f (u + t • v)) d s := by
  rw [HasLineDerivAt, hasDerivAt_iff_tendsto_slope_zero] at h
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simpa only [zero_add,zero_smul,add_zero,add_smul,add_assoc] using h

omit [FiniteDimensional ℝ E] [Fintype ι] in
/-- Each coordinate segment stays in the same compact neighbourhood.
Bound the motion of the function by telescoping over a finite set of axes. -/
lemma increments {f : E → E} {u : E} {r : ℝ}
    (v : ι → E) (w : ι → ℝ) (M : ι → ℝ)
    (der : ∀ i, ∀ z ∈ closedBall u r, ∃ d, HasLineDerivAt ℝ f d z (v i) ∧ ‖d‖ ≤ M i)
    (I : Finset ι) (small : ∑ i ∈ I, ‖w i • v i‖ ≤ r) :
    ‖f (u + ∑ i ∈ I, w i • v i) - f u‖ ≤ ∑ i ∈ I, M i * ‖w i‖ := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi] at small
    have old := ih ((le_add_of_nonneg_left (norm_nonneg _)).trans small)
    let z := u + ∑ j ∈ I, w j • v j
    have h (t) (ht : t ∈ uIcc 0 (w i)) : z + t • v i ∈ closedBall u r := by
      have n : ‖t‖ ≤ ‖w i‖ := by
        rw [Real.norm_eq_abs, Real.norm_eq_abs]
        rcases mem_uIcc.mp ht with h|h
        · simpa using abs_le_max_abs_abs h.1 h.2
        · simpa using abs_le_max_abs_abs h.1 h.2
      rw [mem_closedBall, dist_eq_norm, show z + t • v i - u =
        t • v i + ∑ j ∈ I, w j • v j by dsimp [z]; abel]
      exact (norm_add_le _ _).trans ((add_le_add
        (show ‖t • v i‖ ≤ ‖w i • v i‖ by rw [norm_smul,norm_smul]; gcongr)
        (norm_sum_le _ _)).trans small)
    choose! d hd bd using (fun t ht => der i _ (h t ht))
    have step := (convex_uIcc (𝕜 := ℝ) 0 (w i)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht => (along (hd t ht)).hasDerivWithinAt) bd left_mem_uIcc right_mem_uIcc
    rw [zero_smul,add_zero,sub_zero] at step
    rw [Finset.sum_insert hi, Finset.sum_insert hi, add_comm (w i • v i),
      ← add_assoc]
    have tri := dist_triangle (f (z + w i • v i)) (f z) (f u)
    simp only [dist_eq_norm] at tri
    exact tri.trans (add_le_add step old)
/-- The example in the statement requires only the coordinate partials,
continuous jointly in time and state. No time derivative is assumed. -/
theorem ofPartials (ab : (a : WithTop ℝ) < b) (op : IsOpen U)
    (cf : ContinuousOn F (span a b ×ˢ U)) (e : Module.Basis ι ℝ E)
    (cd : ∀ i, ContinuousOn (D i) (span a b ×ˢ U))
    (der : ∀ i t, t ∈ span a b → ∀ u ∈ U,
      HasLineDerivAt ℝ (fun z => F (t,z)) (D i (t,u)) u (e i)) : Law a b U F := by
  refine ⟨ab,op,cf,?_⟩
  intro c _ cb z r sub
  let B := closedBall z r
  have k := isCompact_closedBall z r
  obtain ⟨δ,pδ,good⟩ := k.exists_cthickening_subset_open op sub
  have tc : Icc a c ⊆ span a b := toSpan cb
  have tube : IsCompact (Icc a c ×ˢ cthickening δ B) := isCompact_Icc.prod k.cthickening
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod k).exists_bound_of_continuousOn (cf.mono (prod_mono tc sub))
  choose M hM using fun i => tube.exists_bound_of_continuousOn ((cd i).mono (prod_mono tc good))
  let coord := fun i => (e.coord i).toContinuousLinearMap
  let P := ∑ i, ‖coord i‖ * ‖e i‖
  let Q := ∑ i, max (M i) 0 * ‖coord i‖
  refine ⟨max Q (2 * max C 0 / δ * P),?_⟩
  intro t ht x hx y hy
  let w := fun i => (e.repr (x-y)) i
  have bnd (i) : ‖w i‖ ≤ ‖coord i‖ * ‖x-y‖ := (coord i).le_opNorm _
  rcases le_or_gt (P * ‖x-y‖) δ with small|large
  · have fit : ∑ i, ‖w i • e i‖ ≤ δ := by
      apply le_trans _ small
      unfold P
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul, mul_right_comm ‖coord i‖]
      exact mul_le_mul_of_nonneg_right (bnd i) (norm_nonneg _)
    have inc := increments (f := fun u => F (t,u)) (u := y) e w (fun i => max (M i) 0)
      (fun i u hu => ⟨_,der i t (tc ht) u (good (closedBall_subset_cthickening hy δ hu)),
        (hM i (t,u) ⟨ht,closedBall_subset_cthickening hy δ hu⟩).trans (le_max_left _ _)⟩)
      Finset.univ fit
    dsimp only [w] at inc
    rw [e.sum_repr, add_sub_cancel] at inc
    refine inc.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left Q _) (norm_nonneg _)))
    unfold Q
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (bnd i) (le_max_right _ _)
  · refine (norm_sub_le _ _).trans (le_trans ?_
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))
    have q := (hC (t,x) ⟨ht,hx⟩).trans (le_max_left C 0)
    have q' := (hC (t,y) ⟨ht,hy⟩).trans (le_max_left C 0)
    rw [mul_assoc,div_mul_eq_mul_div,le_div_iff₀ pδ]
    exact (mul_le_mul_of_nonneg_right (show ‖F (t,x)‖ + ‖F (t,y)‖ ≤ 2 * max C 0 by linarith)
      pδ.le).trans (mul_le_mul_of_nonneg_left large.le (by positivity))

end
end Arche.Lessons.Astra.AnaContractionOSmallGapsAnalysis1.Partials

