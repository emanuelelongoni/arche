import Arche.Lessons.Astra.ClaimsDevProbFamiliesLogisticNoBestCurve2.Shared


namespace Arche.Lessons.Astra.ClaimsDevProbFamiliesLogisticNoBestCurve2.Criterion

open Shared Real Finset Metric
noncomputable section
variable {ι : Type*} [Fintype ι]

def penalty (v : ι → ℝ) : ℝ := ∑ i, min (v i) 0

lemma upper (v : ι → ℝ) : score v ≤ penalty v := by
  refine sum_le_sum fun i _ => le_min ?_ ?_
  · have := Real.log_le_log (exp_pos (-v i)) (show exp (-v i) ≤ 1 + exp (-v i) by linarith)
    rw [log_exp] at this
    linarith
  · exact neg_nonpos.mpr (log_nonneg (by linarith [exp_pos (-v i)]))

lemma scale (v : ι → ℝ) {a : ℝ} (ha : 0 ≤ a) : penalty (a • v) = a * penalty v := by
  simp [penalty, mul_sum, mul_min_of_nonneg _ _ ha]

def attained (S : Submodule ℝ (ι → ℝ)) :=
  ∃ v ∈ S, ∀ w ∈ S, score w ≤ score v

theorem criterion (S : Submodule ℝ (ι → ℝ)) :
    attained S ↔ ∀ v ∈ S, (∀ i, 0 ≤ v i) → v = 0 := by
  constructor
  · rintro ⟨x,hx,best⟩ v hv h
    by_contra hn
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    have pos := lt_of_le_of_ne (h i) (Ne.symm hi)
    apply (best (x+v) (S.add_mem hx hv)).not_gt
    unfold score
    refine sum_lt_sum (fun j _ => ?_) ⟨i,mem_univ _,?_⟩
    · apply neg_le_neg
      apply log_le_log (by positivity)
      exact add_le_add le_rfl (exp_le_exp.mpr (by simp; linarith [h j]))
    · apply neg_lt_neg
      apply log_lt_log (by positivity)
      simp [pos]
  · intro hn
    have cont : Continuous (score (ι := ι)) := by
      unfold score
      exact continuous_finsetSum _ fun i _ =>
        (Continuous.log (by fun_prop) (fun v => by positivity)).neg
    let B := sphere (0 : ι → ℝ) 1 ∩ (S : Set (ι → ℝ))
    by_cases ne : B.Nonempty
    · have cp : IsCompact B := (isCompact_sphere _ _).inter_right S.closed_of_finiteDimensional
      have pc : Continuous (penalty (ι := ι)) := by unfold penalty; fun_prop
      obtain ⟨y,⟨hy,ys⟩,maxy⟩ := cp.exists_isMaxOn ne pc.continuousOn
      have neg : penalty y < 0 := by
        by_contra! h
        have ey : y = 0 := by
          refine hn y ys fun i => ?_
          have h0 := sum_eq_zero_iff_of_nonpos (s := univ) (f := fun j => min (y j) 0)
            (fun j _ => min_le_right _ _)
          have he : penalty y = 0 := le_antisymm (sum_nonpos fun j _ => min_le_right _ _) h
          exact (le_min_iff.mp (h0.mp he i (mem_univ i)).ge).1
        simp [ey] at hy
      let r := score (0 : ι → ℝ) / penalty y
      have r0 : 0 ≤ r := div_nonneg_of_nonpos
        ((upper _).trans (sum_nonpos fun i _ => min_le_right _ _)) neg.le
      have cb := (isCompact_closedBall (0 : ι → ℝ) r).inter_right S.closed_of_finiteDimensional
      have z : (0 : ι → ℝ) ∈ closedBall (0 : ι → ℝ) r ∩ (S : Set (ι → ℝ)) :=
        ⟨mem_closedBall_self r0, S.zero_mem⟩
      obtain ⟨x,hx,best⟩ := cb.exists_isMaxOn ⟨0,z⟩ cont.continuousOn
      refine ⟨x,hx.2, fun v hv => ?_⟩
      by_cases small : ‖v‖ ≤ r
      · exact best ⟨by simpa using small, hv⟩
      have nv := lt_of_le_of_lt r0 (lt_of_not_ge small)
      have normed : ‖v‖⁻¹ • v ∈ B := by
        refine ⟨?_, S.smul_mem _ hv⟩
        simp [mem_sphere, norm_smul, Real.norm_of_nonneg nv.le, nv.ne']
      have h := maxy normed
      change penalty (‖v‖⁻¹ • v) ≤ penalty y at h
      rw [scale v (by positivity), inv_mul_le_iff₀ nv] at h
      exact (upper v).trans (h.trans (((div_le_iff_of_neg neg).mp
        (le_of_not_ge small : r ≤ ‖v‖)).trans (best z)))
    · refine ⟨0,S.zero_mem,fun v hv => ?_⟩
      by_cases h : v = 0
      · exact le_of_eq (congrArg score h)
      exact (ne ⟨‖v‖⁻¹ • v, by simp [mem_sphere, norm_smul, h], S.smul_mem _ hv⟩).elim

end

end Arche.Lessons.Astra.ClaimsDevProbFamiliesLogisticNoBestCurve2.Criterion
