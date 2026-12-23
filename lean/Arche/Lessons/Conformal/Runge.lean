import Mathlib

open Complex Metric Set Filter Topology
noncomputable section
namespace Arche.Lessons.Conformal.Runge

variable {K : Set ℂ} [CompactSpace K]

def coord (K : Set ℂ) : C(K, ℂ) := ⟨Subtype.val,continuous_subtypeVal⟩
def polys (K : Set ℂ) : Subalgebra ℂ C(K, ℂ) := (Polynomial.aeval (R := ℂ) (coord K)).range

private lemma geometric {u : C(K, ℂ)} (hu : u ∈ (polys K).topologicalClosure)
    (h : ∀ z, ‖u z‖ < 1) :
    ∃ g ∈ (polys K).topologicalClosure, ∀ z, g z = (1-u z)⁻¹ := by
  have sm : Summable (fun n : ℕ => u^n) :=
    (summable_norm_geometric_of_norm_lt_one ((u.norm_lt_iff zero_lt_one).mpr h)).of_norm
  refine ⟨_,(polys K).isClosed_topologicalClosure.mem_of_tendsto sm.hasSum
    (Eventually.of_forall fun s => Subalgebra.sum_mem _ (fun n _ => Subalgebra.pow_mem _ hu n)),?_⟩
  intro z
  have ev := sm.hasSum.mapL (ContinuousMap.evalCLM ℂ z)
  simp only [ContinuousMap.evalCLM_apply,ContinuousMap.pow_apply] at ev
  exact ev.unique (hasSum_geometric_of_norm_lt_one (h z))

def W (K : Set ℂ) [CompactSpace K] := {w : ℂ | w ∉ K ∧
  ∃ g ∈ (polys K).topologicalClosure, ∀ z : K, g z = (w-z.val)⁻¹}

private lemma far {w : ℂ} (hw : ‖coord K‖ < ‖w‖) : w ∈ W K := by
  have ne := norm_pos_iff.mp ((norm_nonneg _).trans_lt hw)
  have small (z : K) : ‖z.val‖ < ‖w‖ := ((coord K).norm_coe_le_norm z).trans_lt hw
  have hx : coord K ∈ (polys K).topologicalClosure :=
    subset_closure (show coord K ∈ polys K from ⟨Polynomial.X,Polynomial.aeval_X _⟩)
  obtain ⟨g,hg,e⟩ := geometric ((polys K).topologicalClosure.smul_mem hx w⁻¹)
    (fun z => by
      change ‖w⁻¹ * z.val‖ < 1
      rw [norm_mul,norm_inv,inv_mul_lt_iff₀ (norm_pos_iff.mpr ne),mul_one]
      exact small z)
  refine ⟨fun h => (small ⟨w,h⟩).false,_,(polys K).topologicalClosure.smul_mem hg w⁻¹,?_⟩
  intro z
  change w⁻¹ * g z = _
  rw [e]
  change w⁻¹ * (1-w⁻¹*z.val)⁻¹ = _
  rw [← mul_inv]
  congr 1
  field_simp

private lemma move {w v : ℂ} (hw : w ∈ W K) (h : dist v w < infDist w K / 2) :
    v ∈ W K := by
  obtain ⟨out,g,hg,e⟩ := hw
  have d (z : K) : ‖w-v‖ < ‖w-z.val‖ := by
    rw [← dist_eq_norm,dist_comm,← dist_eq_norm]
    linarith [infDist_le_dist_of_mem (x := w) z.property,dist_nonneg (x := v) (y := w)]
  have nv : v ∉ K := fun hv => (d ⟨v,hv⟩).false
  obtain ⟨b,hb,eb⟩ := geometric ((polys K).topologicalClosure.smul_mem hg (w-v))
    (fun z => by
      change ‖(w-v) * g z‖ < 1
      rw [e,← div_eq_mul_inv,norm_div,div_lt_one ((norm_nonneg _).trans_lt (d z))]
      exact d z)
  refine ⟨nv,_,(polys K).topologicalClosure.mul_mem hg hb,?_⟩
  intro z
  rw [ContinuousMap.mul_apply,eb]
  change g z * (1-(w-v)*g z)⁻¹ = _
  rw [e,← mul_inv]
  have ne : w - z.val ≠ 0 := sub_ne_zero.mpr (fun eq => out (eq ▸ z.property))
  congr 1
  field_simp
  ring

/-- ana.conformal.runge.proof, step 2. Every exterior pole gives
a kernel in the uniform closure of the polynomial algebra. -/
theorem kernels (hc : IsConnected Kᶜ) : Kᶜ ⊆ W K := by
  rcases K.eq_empty_or_nonempty with h|h
  · intro w hw
    exact ⟨hw,0,Subalgebra.zero_mem _,fun z => (notMem_empty _ (show z.val ∈ (∅ : Set ℂ) from by simpa only [h] using z.property)).elim⟩
  have pos {x : ℂ} : x ∉ K ↔ 0 < infDist x K := (isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace K)).isClosed.notMem_iff_infDist_pos h
  have op : IsOpen (W K) := by
    apply Metric.isOpen_iff.mpr
    intro w hw
    exact ⟨_,half_pos (pos.mp hw.1),fun _ hv => move hw hv⟩
  apply hc.isPreconnected.subset_of_closure_inter_subset op
  · let w : ℂ := ↑(‖coord K‖ + 1)
    have hw : w ∈ W K := far (by
      unfold w
      rw [Complex.norm_real,Real.norm_of_nonneg (by positivity)]
      linarith)
    exact ⟨w,hw.1,hw⟩
  · rintro v ⟨hv,out⟩
    obtain ⟨w,hw,d⟩ := Metric.mem_closure_iff.mp hv (infDist v K / 3)
      (div_pos (pos.mp out) (by norm_num))
    exact move hw (by linarith [infDist_le_infDist_add_dist (x := v) (y := w) (s := K)])

end Arche.Lessons.Conformal.Runge
