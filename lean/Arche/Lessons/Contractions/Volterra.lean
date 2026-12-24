import Mathlib
import Arche.Lessons.Contractions.Picard
noncomputable section
open Set Filter MeasureTheory Metric Function Topology
namespace Arche.Lessons.Contractions.Volterra

open Gronwall

def triangle (a b : ℝ) := {q : ℝ × ℝ | a ≤ q.2 ∧ q.2 ≤ q.1 ∧ q.1 ≤ b}

lemma compactTriangle (a b : ℝ) : IsCompact (triangle a b) := by
  apply (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc a b ×ˢ Icc a b)).of_isClosed_subset
  · exact (isClosed_le continuous_const continuous_snd).inter
      ((isClosed_le continuous_snd continuous_fst).inter (isClosed_le continuous_fst continuous_const))
  · exact fun _ h => ⟨⟨h.1.trans h.2.1,h.2.2⟩,h.1,h.2.1.trans h.2.2⟩

/-- ana.contract.volterra.proof. The kernel is used only on the closed triangle. -/
theorem volterra {a b : ℝ} (hab : a < b) (g : C(Icc a b,ℝ)) {K : ℝ × ℝ → ℝ}
    (ck : ContinuousOn K (triangle a b)) :
    ∃! u : C(Icc a b,ℝ), ∀ t : Icc a b,
      u t = g t + ∫ s in a..t.val, K (t.val,s) * u (projIcc a b hab.le s) := by
  obtain ⟨M,bd⟩ := (compactTriangle a b).exists_bound_of_continuousOn ck
  have hm := (norm_nonneg _).trans (bd (a,a) ⟨le_rfl,le_rfl,hab.le⟩)
  have uc := Metric.uniformContinuousOn_iff.mp
    ((compactTriangle a b).uniformContinuousOn_of_continuous ck)
  let f := fun (u : C(Icc a b,ℝ)) (t : Icc a b) s => K (t.val,s) * u (projIcc a b hab.le s)
  have cf : ∀ u t, ContinuousOn (f u t) (Icc a t.val) := by
    intro u t
    exact (ck.comp (s := Icc a t.val) (continuousOn_const.prodMk continuousOn_id)
      (fun _ hs => ⟨hs.1,hs.2,t.property.2⟩)).mul
      (u.continuous.comp continuous_projIcc).continuousOn
  let G := fun u (t : Icc a b) => ∫ s in a..t.val, f u t s
  have cg : ∀ u, Continuous (G u) := by
    intro u
    apply UniformContinuous.continuous
    apply Metric.uniformContinuous_iff.mpr
    intro ε he
    have small : Tendsto (fun d : ℝ => d*‖u‖*(b-a) + M*‖u‖*d) (𝓝[>] 0) (𝓝 0) := by
      have c : Continuous (fun d : ℝ => d*‖u‖*(b-a) + M*‖u‖*d) := by fun_prop
      simpa [ContinuousWithinAt] using c.continuousWithinAt (x := 0) (s := Ioi 0)
    obtain ⟨d,hd,hsmall⟩ := ((eventually_mem_nhdsWithin).and (small.eventually (gt_mem_nhds he))).exists
    change 0 < d at hd
    obtain ⟨δ,hδ,hk⟩ := uc d hd
    have ordered : ∀ t v : Icc a b, t ≤ v → dist v t < min δ d → dist (G u v) (G u t) < ε := by
      intro t v h hdist
      have ht := t.property.1
      have hv : t.val ≤ v.val := h
      have short : |v.val-t.val| < min δ d := by rwa [← Real.dist_eq]
      have i := integ (cf u v) (show t.val ∈ Icc a v.val from ⟨ht,hv⟩)
      have j : IntervalIntegrable (f u v) volume t.val v.val := by
        apply ContinuousOn.intervalIntegrable
        rw [uIcc_of_le hv]
        exact (cf u v).mono (Icc_subset_Icc ht le_rfl)
      have main : ‖∫ s in a..t.val, f u v s - f u t s‖ ≤ d*‖u‖*(b-a) := by
        apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := d*‖u‖) ?_).trans
        · rw [abs_of_nonneg (sub_nonneg.mpr ht)]
          exact mul_le_mul_of_nonneg_left (sub_le_sub_right t.property.2 _) (by positivity)
        · rw [uIoc_of_le ht]
          intro s hs
          have diff := hk (v.val,s) ⟨hs.1.le,hs.2.trans hv,v.property.2⟩
            (t.val,s) ⟨hs.1.le,hs.2,t.property.2⟩
            (by simpa [Prod.dist_eq, Real.dist_eq, max_lt_iff,hδ] using
              (lt_min_iff.mp short).1)
          unfold f
          rw [← sub_mul,norm_mul]
          rw [dist_eq_norm] at diff
          exact mul_le_mul diff.le (u.norm_coe_le_norm _) (norm_nonneg _) hd.le
      have tail : ‖∫ s in t.val..v.val, f u v s‖ ≤ M*‖u‖*d := by
        apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := M*‖u‖) ?_).trans
        · exact mul_le_mul_of_nonneg_left (lt_min_iff.mp short).2.le (by positivity)
        · rw [uIoc_of_le hv]
          intro s hs
          unfold f
          rw [norm_mul]
          exact mul_le_mul (bd _ ⟨ht.trans hs.1.le,hs.2,v.property.2⟩)
            (u.norm_coe_le_norm _) (norm_nonneg _) hm
      rw [intervalIntegral.integral_sub i (integ (cf u t) (right_mem_Icc.mpr ht))] at main
      unfold G
      rw [dist_eq_norm, ← intervalIntegral.integral_add_adjacent_intervals i j, add_sub_right_comm]
      exact ((norm_add_le _ _).trans (add_le_add main tail)).trans_lt hsmall
    refine ⟨min δ d, lt_min hδ hd, fun t v h => ?_⟩
    rcases le_total t v with htv | hvt
    · rw [dist_comm] at h ⊢
      exact ordered t v htv h
    · exact ordered v t hvt h
  let T : C(Icc a b,ℝ) → C(Icc a b,ℝ) := fun u => g + ⟨G u,cg u⟩
  have step : ∀ u v t, dist (T u t) (T v t) ≤
      ∫ s in a..t.val, M * dist (u (projIcc a b hab.le s)) (v (projIcc a b hab.le s)) := by
    intro u v t
    change dist (g t + G u t) (g t + G v t) ≤ _
    unfold G
    have ht := right_mem_Icc.mpr t.property.1
    rw [dist_add_left, dist_eq_norm, ← intervalIntegral.integral_sub
      (integ (cf u t) ht) (integ (cf v t) ht)]
    apply (intervalIntegral.norm_integral_le_integral_norm t.property.1).trans
    apply intervalIntegral.integral_mono_on t.property.1
      (integ ((cf u t).sub (cf v t)).norm ht)
      ((continuous_const.mul ((u.continuous.comp continuous_projIcc).dist
        (v.continuous.comp continuous_projIcc))).intervalIntegrable _ _)
    intro s hs
    simp only [Pi.sub_apply, f, ← mul_sub, norm_mul, dist_eq_norm]
    exact mul_le_mul_of_nonneg_right (bd _ ⟨hs.1,hs.2,t.property.2⟩) (norm_nonneg _)
  obtain ⟨u,hu,uniq⟩ := Picard.power hab.le hm T step
  exact ⟨u,fun t => DFunLike.congr_fun hu.symm t,fun v hv =>
    uniq v (ContinuousMap.ext (fun t => (hv t).symm))⟩

end Arche.Lessons.Contractions.Volterra
