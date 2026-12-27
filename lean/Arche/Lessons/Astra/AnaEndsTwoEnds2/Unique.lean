import Arche.Lessons.Astra.AnaEndsTwoEnds2.Shared
open Filter Topology
namespace Arche.Lessons.Astra.AnaEndsTwoEnds2.Unique
open Set MeasureTheory Shared
noncomputable section
variable {P : Coeff} {q f g u v y z : F}

lemma unique (hq : ContinuousOn q P.I) {c : ℝ} (hc : c ∈ P.I)
    (h : Sol P q f u v) (k : Sol P q f y z) (eu : u c = y c) (ev : v c = z c) :
    EqOn u y P.I ∧ EqOn v z P.I := by
  have d := h.sub k
  rw [sub_self] at d
  obtain ⟨C,bd⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (P.cr.norm.add hq.norm)
  let V := fun t (x : ℂ × ℂ) => (P.r t*x.2, q t*x.1)
  let K := (1 + |C|).toNNReal
  have lip (t) (ht : t ∈ P.I) : LipschitzOnWith K (V t) univ := by
    apply LipschitzWith.lipschitzOnWith
    apply LipschitzWith.of_dist_le_mul
    intro x w
    have H := bd t ht
    simp only [Pi.add_apply,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ ‖P.r t‖ + ‖q t‖ by positivity)] at H
    have X : ‖x.1-w.1‖ ≤ dist x w := by rw [Prod.dist_eq,← dist_eq_norm]; exact le_max_left ..
    have Y : ‖x.2-w.2‖ ≤ dist x w := by rw [Prod.dist_eq,← dist_eq_norm]; exact le_max_right ..
    rw [Prod.dist_eq]
    simp only [V,dist_eq_norm,← mul_sub,norm_mul,K,Real.coe_toNNReal (1 + |C|) (by positivity)]
    rw [← dist_eq_norm x w]
    apply max_le
    · exact mul_le_mul (by linarith [norm_nonneg (q t),le_abs_self C]) Y (norm_nonneg _) (by positivity)
    · exact mul_le_mul (by linarith [norm_nonneg (P.r t),le_abs_self C]) X (norm_nonneg _) (by positivity)
  let U := fun t => ((u-y) t,(v-z) t)
  have df (t) (ht : t ∈ P.I) : HasDerivWithinAt U (V t (U t)) P.I t := by
    simpa only [V,U,Pi.zero_apply,sub_zero] using ((d t ht).1.prodMk (d t ht).2)
  have cf : ContinuousOn U P.I := fun t ht => (df t ht).continuousWithinAt
  have dz (t : ℝ) (s : Set ℝ) : HasDerivWithinAt (fun _ => (0,0)) (V t (0,0)) s t := by
    simpa [V] using! hasDerivWithinAt_const t s ((0,0) : ℂ × ℂ)
  have e : U c = (0,0) := by simp [U,eu,ev]
  have van (x) (hx : x ∈ P.I) : U x = (0,0) := by
    rcases le_total c x with l|l
    · have sub := Icc_subset_Icc hc.1 hx.2
      exact ODE_solution_unique_of_mem_Icc_right (fun t ht => lip t (sub (Ico_subset_Icc_self ht)))
        (cf.mono sub) (fun t ht => ((df t (sub (Ico_subset_Icc_self ht))).mono sub).mono_of_mem_nhdsWithin
          (Icc_mem_nhdsGE_of_mem ht)) (fun _ _ => mem_univ _) continuousOn_const (fun t _ => dz t _)
          (fun _ _ => mem_univ _) e (right_mem_Icc.mpr l)
    · have sub := Icc_subset_Icc hx.1 hc.2
      exact ODE_solution_unique_of_mem_Icc_left (fun t ht => lip t (sub (Ioc_subset_Icc_self ht)))
        (cf.mono sub) (fun t ht => ((df t (sub (Ioc_subset_Icc_self ht))).mono sub).mono_of_mem_nhdsWithin
          (Icc_mem_nhdsLE_of_mem ht)) (fun _ _ => mem_univ _) continuousOn_const (fun t _ => dz t _)
          (fun _ _ => mem_univ _) e (left_mem_Icc.mpr l)
  exact ⟨fun x hx => sub_eq_zero.mp (congrArg Prod.fst (van x hx)),
    fun x hx => sub_eq_zero.mp (congrArg Prod.snd (van x hx))⟩
end
end Arche.Lessons.Astra.AnaEndsTwoEnds2.Unique
