import Arche.Lessons.Astra.AnaContractionOSmallGapsAnalysis1.Linear

namespace Arche.Lessons.Astra.AnaContractionOSmallGapsAnalysis1.Flow
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open Arche.Lessons.Contractions.Gronwall
open Arche.Lessons.Astra.AnaContractionOSmallGapsAnalysis1.Shared

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {a c s t : ℝ} {b ω : WithTop ℝ} {U K : Set E} {F : ℝ × E → E} {p : E}
  {x y : ℝ → E} {S : Set ℝ}

variable {A B X Y : ℝ → E →L[ℝ] E} {L ε : ℝ}


def Fundamental (A : ℝ → E →L[ℝ] E) (a c : ℝ) (X : ℝ → E →L[ℝ] E) : Prop :=
  X a = ContinuousLinearMap.id ℝ E ∧
  ∀ t ∈ Icc a c, HasDerivWithinAt X ((A t).comp (X t)) (Icc a c) t

omit [FiniteDimensional ℝ E] in
lemma apply (h : Fundamental A a c X) (v : E) :
    Solves (affine A 0) univ (Icc a c) (fun t => X t v) := by
  refine ⟨mapsTo_univ _ _,fun t ht => ?_⟩
  have d := (h.2 t ht).clm_apply (hasDerivWithinAt_const t (Icc a c) v)
  simpa [affine] using d

/-- On a finite dimensional space the operator norm is the largest
norm attained on the closed unit ball, also in dimension zero. -/
lemma largest (M : E →L[ℝ] E) : IsGreatest ((fun v => ‖M v‖) '' closedBall 0 1) ‖M‖ := by
  have ub (v : E) (hv : v ∈ closedBall (0:E) 1) : ‖M v‖ ≤ ‖M‖ := by
    rw [mem_closedBall,dist_zero_right] at hv
    exact (M.le_opNorm v).trans (mul_le_of_le_one_right (norm_nonneg _) hv)
  obtain ⟨x,hx,max⟩ := (isCompact_closedBall (0:E) 1).exists_isMaxOn
    ⟨_,mem_closedBall_self zero_le_one⟩ M.continuous.norm.continuousOn
  have le : ‖M‖ ≤ ‖M x‖ := ContinuousLinearMap.opNorm_le_of_unit_norm (norm_nonneg _)
    (fun v hv => max (by rw [mem_closedBall,dist_zero_right,hv]))
  refine ⟨⟨x,hx,le_antisymm (ub x hx) le⟩,?_⟩
  rintro _ ⟨v,hv,rfl⟩
  exact ub v hv

/-- Extend A constantly after the final time and solve for each column. -/
theorem existsFlow (ac : a ≤ c) (ca : ContinuousOn A (Icc a c)) :
    ∃ X, Fundamental A a c X := by
  let B := fun t => A (min t c)
  have cb : ContinuousOn B (span a ⊤) :=
    ca.comp (show ContinuousOn (fun t => min t c) (span a ⊤) by fun_prop)
      (fun t ht => ⟨le_min ht.1 ac,min_le_right _ _⟩)
  let e := Module.finBasis ℝ E
  let ι := Fin (Module.finrank ℝ E)
  have columns (i : ι) : ∃ x : ℝ → E, x a = e i ∧
      ∀ t ∈ Icc a c, HasDerivWithinAt x (A t (x t)) (Icc a c) t := by
    obtain ⟨x,hx,eq,_⟩ := Linear.global (WithTop.coe_lt_top a) cb
      (continuousOn_const (c := (0:E))) (e i)
    refine ⟨x,eq,fun t ht => ?_⟩
    have d := (hx.mono (toSpan (WithTop.coe_lt_top c))).deriv t ht
    simpa only [affine,B,min_eq_left ht.2,add_zero] using d
  choose x base dx using columns
  let C := fun i : ι => (e.coord i).toContinuousLinearMap
  let T := fun i : ι => ContinuousLinearMap.smulRightL ℝ ℝ ℝ E E (C i)
  let X := fun t => ∑ i : ι, T i (x i t)
  have acts (f : ι → E) (v : E) :
      (∑ i, T i (f i)) v = ∑ i, (e.repr v i) • f i := by
    change ContinuousLinearMap.apply ℝ E v (∑ i, T i (f i)) = _
    rw [map_sum]
    rfl
  refine ⟨X,?_,?_⟩
  · apply ContinuousLinearMap.ext
    intro v
    unfold X
    rw [acts (fun i => x i a)]
    simp_rw [base]
    exact e.sum_repr v
  · intro t ht
    have d (i : ι) : HasDerivWithinAt (fun s => T i (x i s))
        (T i (A t (x i t))) (Icc a c) t :=
      (T i).hasFDerivAt.comp_hasDerivWithinAt t (dx i t ht)
    refine (HasDerivWithinAt.fun_sum (u := Finset.univ) (fun i _ => d i)).congr_deriv ?_
    apply ContinuousLinearMap.ext
    intro v
    rw [ContinuousLinearMap.comp_apply,acts (fun i => A t (x i t))]
    unfold X
    rw [acts (fun i => x i t),map_sum]
    simp only [map_smul]
end
end Arche.Lessons.Astra.AnaContractionOSmallGapsAnalysis1.Flow

