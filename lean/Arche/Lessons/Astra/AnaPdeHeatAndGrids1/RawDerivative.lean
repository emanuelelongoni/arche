import Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Tail

namespace Arche.Lessons.Astra.AnaPdeHeatAndGrids1.RawDerivative
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real
open Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Shared
open scoped ContDiff RealInnerProductSpace
set_option maxHeartbeats 800000
open Arche.Lessons.Astra.AnaPdeHeatAndGrids1 Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Regular
open Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Tail


variable {n k j : ℕ} {a c B r s t z : ℝ} {m l : ℝ → ℝ}

theorem kerC (k) : ContinuousOn (uncurry (kernel k)) (Ioi B ×ˢ Icc 0 B) := by
  have sq : Continuous (fun z : ℝ × ℝ => z.1^2-z.2^2) := by fun_prop
  exact sq.continuousOn.rpow_const (fun _ hz => Or.inl (inside hz.1 hz.2).ne')

theorem rawD (k) (h : B < r) (hs : Sm m) :
    HasDerivAt (raw B k m) (-(2*(k:ℝ)+1)*r*raw B (k+1) m r) r := by
  let F (t s : ℝ) := m s * kernel k t s
  let T (t s : ℝ) := m s * (-(2*(k:ℝ)+1)*t*kernel (k+1) t s)
  let J := Icc ((B+r)/2) (r+1)
  have hj : J ∈ 𝓝 r := Icc_mem_nhds (by linarith) (by linarith)
  have sub : J ⊆ Ioi B := fun t ht => show B < t by linarith [ht.1]
  have f : ContinuousOn (uncurry F) (J ×ˢ Icc 0 B) :=
    ((hs.continuous.comp continuous_snd).continuousOn.mul (kerC k)).mono
      (Set.prod_mono_left sub)
  have t : ContinuousOn (uncurry T) (J ×ˢ Icc 0 B) :=
    ((hs.continuous.comp continuous_snd).continuousOn.mul
      ((continuousOn_const.mul continuousOn_fst).mul (kerC (k+1)))).mono (Set.prod_mono_left sub)
  have hr := mem_of_mem_nhds hj
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn t
  have est : IntegrableOn (fun _ : ℝ => C) (Icc 0 B) := integrableOn_const measure_Icc_lt_top.ne
  have d := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Icc 0 B)) (F := F) (F' := T)
    hj (Eventually.mono hj fun x hx => (f.uncurry_left x hx).aestronglyMeasurable measurableSet_Icc)
    ((f.uncurry_left r hr).integrableOn_compact isCompact_Icc)
    ((t.uncurry_left r hr).aestronglyMeasurable measurableSet_Icc)
    (by filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy x hx using
      hC (x,y) ⟨hx,hy⟩) est
    (by filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy x hx using
      (kerD k (sub hx) hy).const_mul (m y))
  refine HasDerivAt.congr_deriv d.2 ?_
  rw [raw,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Icc
  intro s hi
  dsimp only [T]
  ring
end
end Arche.Lessons.Astra.AnaPdeHeatAndGrids1.RawDerivative

