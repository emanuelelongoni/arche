import Arche.Lessons.Fractals.Box

namespace Arche.Lessons.Astra.ClaimsDevAnaFractalsProjectionsDustInTheLight1.Box

open Arche.Lessons.Fractals.Box
open Set Metric Filter MeasureTheory
open scoped Topology

noncomputable def point (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
noncomputable def E : Set ℝ := insert 0 (range point)

lemma upper_cover {δ : ℝ} (hd : 0 < δ) {n : ℕ} (ht : 1 / δ < ((n : ℝ) + 1)^2) :
    Covers δ E (n + (n + 1)) := by
  let U : Fin n ⊕ Fin (n+1) → Set ℝ := Sum.elim
    (fun i => {point i.val}) (fun i => Icc (i.val * δ) ((i.val + 1) * δ))
  suffices Covers δ E (Fintype.card (Fin n ⊕ Fin (n+1))) by simpa using this
  apply covers_of_index U
  · have tail (x : ℝ) (hx : 0 ≤ x) (he : x ≤ point n) : x ∈ ⋃ i, U i := by
      have bound : x / δ < (↑(n+1 : ℕ) : ℝ) := by
        push_cast
        have eq : point n / δ < (n : ℝ) + 1 := by
          rw [point, div_right_comm, div_lt_iff₀ (by positivity)]
          simpa only [sq] using ht
        exact (div_le_div_of_nonneg_right he hd.le).trans_lt eq
      have hx' := div_nonneg hx hd.le
      refine mem_iUnion.mpr ⟨Sum.inr ⟨⌊x / δ⌋₊,(Nat.floor_lt hx').mpr bound⟩, ?_, ?_⟩
      · exact (le_div_iff₀ hd).mp (Nat.floor_le hx')
      · exact ((div_lt_iff₀ hd).mp (Nat.lt_floor_add_one _)).le
    rintro x (rfl | ⟨j,rfl⟩)
    · exact tail 0 le_rfl (by unfold point; positivity)
    · by_cases hj : j < n
      · exact mem_iUnion.mpr ⟨Sum.inl ⟨j,hj⟩,rfl⟩
      · apply tail _ (by unfold point; positivity)
        unfold point
        gcongr
        omega
  · rintro (i|i)
    · simp [U]
    · simp only [U,Sum.elim_inr,Real.ediam_Icc]
      exact ENNReal.ofReal_le_ofReal (by linarith)

lemma gap {n : ℕ} {δ : ℝ} (hd : 0 < δ) (ht : (n : ℝ)^2 ≤ 1 / δ)
    {i j : Fin n} (hij : i < j) : δ < point i - point j := by
  have e : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val + 1 ≤ j.val from hij)
  have f : (j.val : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
  have bound : ((i.val : ℝ)+1)*(j.val+1) < 1/δ := by
    apply lt_of_lt_of_le _ ht
    rw [sq]
    apply mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (by linarith) f (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) j.val])
  have h := (lt_div_iff₀ hd).mp bound
  unfold point
  field_simp
  nlinarith

lemma lower_cover {δ : ℝ} (hd : 0 < δ) {n : ℕ} (ht : (n : ℝ)^2 ≤ 1 / δ)
    {k : ℕ} (cov : Covers δ E k) : n ≤ k := by
  obtain ⟨U,hU,dU⟩ := cov
  choose idx hidx using fun i : Fin n => mem_iUnion.mp (hU (show point i ∈ E from
    Or.inr ⟨i,rfl⟩))
  have sep (i j : Fin n) (hij : i < j) : idx i ≠ idx j := by
    intro e
    have h := (edist_le_ediam_of_mem (hidx i) (e.symm ▸ hidx j)).trans (dU (idx i))
    rw [edist_dist, ENNReal.ofReal_le_ofReal_iff hd.le,Real.dist_eq] at h
    exact (gap hd ht hij).not_ge ((le_abs_self _).trans h)
  have inj : Function.Injective idx := by
    intro i j e
    exact le_antisymm (not_lt.mp fun h => sep _ _ h e.symm) (not_lt.mp fun h => sep _ _ h e)
  simpa using Fintype.card_le_of_injective idx inj

lemma compare {δ : ℝ} (hd : 0 < δ) (hd' : δ < 1) :
    (1/2:ℝ) * Real.sqrt (1 / δ) ≤ N δ E ∧
    (N δ E : ℝ) ≤ 3 * Real.sqrt (1 / δ) := by
  let t := Real.sqrt (1 / δ)
  let n := ⌊t⌋₊
  have ht : t^2 = 1/δ := Real.sq_sqrt (by positivity)
  have hp : 0 ≤ t := Real.sqrt_nonneg _
  have h1 : 1 ≤ t := by nlinarith [(one_le_div hd).mpr hd'.le]
  have h2 : 1 ≤ n := Nat.le_floor (by simpa using h1)
  have h2' : (1:ℝ) ≤ n := by exact_mod_cast h2
  have h3 : (n : ℝ) ≤ t := Nat.floor_le hp
  have h4 : t < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  have cover := upper_cover hd (n := n) (by nlinarith)
  have high : (N δ E : ℝ) ≤ n + (n + 1 : ℝ) := by exact_mod_cast N_le cover
  have low : (n : ℝ) ≤ N δ E := by
    exact_mod_cast lower_cover hd (n := n) (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
      (covers_N ⟨_,cover⟩)
  change 1/2*t ≤ (N δ E:ℝ) ∧ (N δ E:ℝ) ≤ 3*t
  constructor <;> linarith

lemma limit : Tendsto (ratio E) (𝓝[>] 0) (𝓝 (((1:ℝ)/2 : ℝ) : EReal)) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (correction (1/2) (Real.log (1/2))) (correction (1/2) (Real.log 3))
  · filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds one_pos)] with δ hd hd'
    have hd : 0 < δ := hd
    have hl : 0 < -Real.log δ := neg_pos.mpr (Real.log_neg hd hd')
    have h := Real.log_le_log (by positivity) (compare hd hd').1
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_sqrt (by positivity), one_div δ,
      Real.log_inv] at h
    apply EReal.coe_le_coe_iff.mpr
    rw [le_div_iff₀ hl, add_mul, div_mul_cancel₀ _ hl.ne']
    linarith
  · filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds one_pos)] with δ hd hd'
    have hd : 0 < δ := hd
    have hl : 0 < -Real.log δ := neg_pos.mpr (Real.log_neg hd hd')
    have h := Real.log_le_log (lt_of_lt_of_le (by positivity) (compare hd hd').1) (compare hd hd').2
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_sqrt (by positivity), one_div δ,
      Real.log_inv] at h
    apply EReal.coe_le_coe_iff.mpr
    rw [div_le_iff₀ hl, add_mul, div_mul_cancel₀ _ hl.ne']
    linarith

theorem certificate : dimH E = 0 ∧
    lowerBox E = ((1/2 : ℝ) : EReal) ∧ upperBox E = ((1/2 : ℝ) : EReal) ∧
    Tendsto (ratio E) (𝓝[>] 0) (𝓝 ((1/2 : ℝ) : EReal)) :=
  ⟨((countable_range point).insert 0).dimH_zero, limit.liminf_eq, limit.limsup_eq, limit⟩

end Arche.Lessons.Astra.ClaimsDevAnaFractalsProjectionsDustInTheLight1.Box
