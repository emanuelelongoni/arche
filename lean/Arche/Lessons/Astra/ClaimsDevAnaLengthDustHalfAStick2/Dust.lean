import Mathlib

open MeasureTheory Set Filter Topology
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaLengthDustHalfAStick2.Dust

/-- Starting with [a,a+s], cut out the open middle interval of width w.
At the next level each half loses a quarter of that width. -/
def keep (a s w : ℝ) : ℕ → Set ℝ
  | 0 => Icc a (a+s)
  | n+1 => keep a ((s-w)/2) (w/4) n ∪ keep (a+(s-w)/2+w) ((s-w)/2) (w/4) n

lemma measurable (a s w : ℝ) (n : ℕ) : MeasurableSet (keep a s w n) := by
  induction n generalizing a s w with
  | zero => exact measurableSet_Icc
  | succ n ih => exact (ih _ _ _).union (ih _ _ _)

lemma inside (a s w : ℝ) (hw : 0 < w) (hs : 2*w ≤ s) (n : ℕ) :
    keep a s w n ⊆ Icc a (a+s) := by
  induction n generalizing a s w with
  | zero => exact Subset.rfl
  | succ n ih =>
    rw [keep]
    have h := fun u => ih u ((s-w)/2) (w/4) (by linarith) (by linarith)
    exact union_subset ((h a).trans (Icc_subset_Icc le_rfl (by linarith)))
      ((h _).trans (Icc_subset_Icc (by linarith) (by linarith)))

lemma decreasing (a s w : ℝ) (hw : 0 < w) (hs : 2*w ≤ s) : Antitone (keep a s w) := by
  apply antitone_nat_of_succ_le
  intro n
  induction n generalizing a s w with
  | zero => exact inside a s w hw hs 1
  | succ n ih =>
    change keep a s w (n+1+1) ⊆ keep a s w (n+1)
    rw [keep]
    conv_rhs => rw [keep]
    exact union_subset_union (ih _ _ _ (by linarith) (by linarith))
      (ih _ _ _ (by linarith) (by linarith))

lemma length (a s w : ℝ) (hw : 0 < w) (hs : 2*w ≤ s) (n : ℕ) :
    volume.real (keep a s w n) = s - 2*w*(1-(1/2:ℝ)^n) := by
  induction n generalizing a s w with
  | zero => rw [keep, Real.volume_real_Icc_of_le (by linarith)]; ring
  | succ n ih =>
    have h := fun u => inside u ((s-w)/2) (w/4) (by linarith) (by linarith) n
    have fin (u : ℝ) : volume (keep u ((s-w)/2) (w/4) n) ≠ ⊤ :=
      measure_ne_top_of_subset (h u) (by finiteness)
    have dis : Disjoint (keep a ((s-w)/2) (w/4) n) (keep (a+(s-w)/2+w) ((s-w)/2) (w/4) n) := by
      exact disjoint_left.mpr fun x hx hy => by linarith [(h _ hx).2,(h _ hy).1]
    rw [keep, measureReal_union dis (measurable _ _ _ _) (fin _) (fin _),
      ih _ _ _ (by linarith) (by linarith), ih _ _ _ (by linarith) (by linarith), pow_succ]
    ring

def dust (k : ℝ) := ⋂ n, keep 0 1 (1/k/4) n

lemma size {k : ℝ} (hk : 1/2 ≤ k) : volume.real (dust k) = 1 - 1/(2*k) := by
  have p : 0 < k := by linarith
  have hw : 0 < 1/k/4 := by positivity
  have hs : 2*(1/k/4) ≤ 1 := by field_simp; linarith
  have fin : volume (keep 0 1 (1/k/4) 0) ≠ ⊤ := by rw [keep]; finiteness
  have h := tendsto_measure_iInter_atTop (μ := volume)
    (fun n => (measurable 0 1 (1/k/4) n).nullMeasurableSet)
    (decreasing 0 1 _ hw hs) ⟨0,fin⟩
  have hf : volume (dust k) ≠ ⊤ := measure_ne_top_of_subset (iInter_subset _ 0) fin
  have t : Tendsto (fun n => volume.real (keep 0 1 (1/k/4) n)) atTop (𝓝 (volume.real (dust k))) :=
    (ENNReal.tendsto_toReal hf).comp h
  simp only [length 0 1 _ hw hs] at t
  have z := tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  have e := tendsto_nhds_unique t (((z.const_sub 1).const_mul (2*(1/k/4))).const_sub 1)
  rw [e]; ring

/-- The admissible range includes all positive integers. -/
theorem one_over_k (k : ℝ) (hk : 1/2 ≤ k) :
    volume.real (dust k) = 1 - 1/(2*k) ∧
    (volume.real (dust k) = 1/2 ↔ k = 1) ∧
    (volume.real (dust k) = 3/4 ↔ k = 2) ∧
    (volume.real (dust k) = 9/10 ↔ k = 5) ∧
    (volume.real (dust k) = 99/100 ↔ k = 50) := by
  have p : 0 < k := by linarith
  rw [size hk]
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;> constructor <;> intro e <;> field_simp at * <;> linarith

end Arche.Lessons.Astra.ClaimsDevAnaLengthDustHalfAStick2.Dust
