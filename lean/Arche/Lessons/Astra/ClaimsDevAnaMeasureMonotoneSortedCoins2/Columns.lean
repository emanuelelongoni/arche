import Arche.Lessons.SecondProofs.LebesgueCriterion

set_option autoImplicit false

noncomputable section

namespace Arche.Lessons.Astra.ClaimsDevAnaMeasureMonotoneSortedCoins2.Columns

open Set Filter Topology
open MeasureTheory (volume measure_mono measure_iUnion_le)
open Arche.Lessons.RiemannIntegral.Defs Arche.Lessons.SecondProofs.LebesgueCriterion

private lemma countable_null {S : Set ℝ} (h : S.Countable) : Null S := by
  obtain ⟨f, hf⟩ := (h.insert 0).exists_eq_range (insert_nonempty _ _)
  have pt (k : ℕ) : Null {f k} := by
    intro η hη
    refine ⟨Unit, inferInstance, fun _ => f k - η/2, fun _ => f k + η/2,
      fun _ => by linarith, ?_, Summable.of_finite, ?_⟩
    · rintro _ rfl
      exact mem_iUnion.mpr ⟨(), by linarith, by linarith⟩
    · simp
  refine (Null.iUnion pt).mono ?_
  intro x hx
  obtain ⟨k, rfl⟩ := show x ∈ range f by rw [← hf]; exact Or.inr hx
  exact mem_iUnion.mpr ⟨k, rfl⟩

private lemma no_interval {a b : ℝ} (ab : a < b) : ¬ Null (Ioo a b) := by
  intro h
  obtain ⟨ι, c, u, v, lt, cov, sm, le⟩ := h ((b-a)/2) (by linarith)
  have H := (measure_mono (μ := volume) cov).trans (measure_iUnion_le _)
  simp only [Real.volume_Ioo] at H
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => (sub_pos.mpr (lt i)).le) sm] at H
  exact (not_lt.mpr (H.trans (ENNReal.ofReal_le_ofReal le)))
    ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith))

/-- Enlarge each ternary prefix interval on both sides, then let its length shrink. -/
private lemma cantor_null : Null cantorSet := by
  intro η hη
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < η / 3 by positivity)
    (show (2 / 3 : ℝ) < 1 by norm_num)
  let D := {i : Fin 3 // i ≠ 1}
  let l (p : Fin n → D) : ℝ :=
    ∑ i : Fin n, ((p i).val.val : ℝ) * ((3 : ℝ) ^ (i.val + 1))⁻¹
  let w := ((3 : ℝ) ^ n)⁻¹
  have hw : 0 < w := by unfold w; positivity
  refine ⟨Fin n → D, inferInstance, fun p => l p - w, fun p => l p + 2*w,
    fun p => by linarith, ?_, Summable.of_finite, ?_⟩
  · rw [cantorSet_eq_zero_two_ofDigits]
    rintro x ⟨d, hd, rfl⟩
    refine mem_iUnion.mpr ⟨fun i => ⟨d i, hd i⟩, ?_⟩
    have h : l (fun i => ⟨d i, hd i⟩) = ∑ i ∈ Finset.range n, Real.ofDigitsTerm d i := by
      rw [← Fin.sum_univ_eq_sum_range]
      simp [l, Real.ofDigitsTerm]
    dsimp only
    rw [h, Real.ofDigits_eq_sum_add_ofDigits d n]
    norm_num only [Nat.cast_ofNat]
    have h₀ := mul_nonneg hw.le (Real.ofDigits_nonneg (fun i => d (i+n)))
    have h₁ := mul_le_of_le_one_right hw.le (Real.ofDigits_le_one (fun i => d (i+n)))
    constructor <;> unfold w at * <;> linarith
  · have card : Fintype.card D = 2 := by decide
    have e (p : Fin n → D) : l p + 2*w - (l p - w) = 3*w := by ring
    simp only [tsum_fintype, e, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, card, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [div_pow, div_eq_mul_inv] at hn
    unfold w
    linarith

private lemma local_interval {x δ : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hd : 0 < δ) :
    ∃ a b, a < b ∧ ∀ t ∈ Ioo a b, t ∈ Icc (0 : ℝ) 1 ∧ dist t x < δ := by
  refine ⟨max 0 (x - δ), min 1 (x + δ), ?_, ?_⟩
  · exact max_lt (lt_min zero_lt_one (by linarith [hx.1]))
      (lt_min (by linarith [hx.2]) (by linarith))
  · rintro t ⟨ht, ht'⟩
    obtain ⟨h₁, h₂⟩ := max_lt_iff.mp ht
    obtain ⟨h₃, h₄⟩ := lt_min_iff.mp ht'
    exact ⟨⟨h₁.le, h₃.le⟩, by rw [Real.dist_eq, abs_lt]; constructor <;> linarith⟩

open Classical in
def indicatorOne (S : Set ℝ) (x : ℝ) : ℝ := if x ∈ S then 1 else 0

private lemma bounded (S : Set ℝ) : Bounded (indicatorOne S) 0 1 := by
  refine ⟨1, fun x _ => ?_⟩
  unfold indicatorOne
  split <;> norm_num

/-- A null set cannot fill even a relative neighbourhood of an endpoint. -/
private lemma disc_indicatorOne {S : Set ℝ} (h : Null S) (sub : S ⊆ Icc (0 : ℝ) 1) :
    Disc (indicatorOne S) 0 1 = closure S := by
  ext x
  constructor
  · rintro ⟨_, d⟩
    by_contra e
    refine d (ContinuousAt.continuousWithinAt ((continuousAt_const (y := (0 : ℝ))).congr ?_))
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds e] with u hu
    exact (ite_eq_right (show u ∉ S from fun k => hu (subset_closure k))).symm
  · intro hx
    have xi := closure_minimal sub isClosed_Icc hx
    refine ⟨xi, fun c => ?_⟩
    obtain ⟨δ, hd, H⟩ := Metric.continuousWithinAt_iff.mp c 1 one_pos
    by_cases xs : x ∈ S
    · obtain ⟨a, b, ab, inside⟩ := local_interval xi hd
      refine no_interval ab (h.mono ?_)
      intro y hy
      by_contra ys
      have hy' := H (inside y hy).1 (inside y hy).2
      simp [indicatorOne, xs, ys, Real.dist_eq] at hy'
    · obtain ⟨y, ys, dy⟩ := Metric.mem_closure_iff.mp hx δ hd
      have hy' := H (sub ys) (by rwa [dist_comm])
      simp [indicatorOne, xs, ys] at hy'

def fractions : Set ℝ := Icc (0 : ℝ) 1 ∩ range ((↑) : ℚ → ℝ)
def spikes : Set ℝ := range fun n : ℕ => 1 / ((n : ℝ) + 1)

private lemma fractions_disc : Disc (indicatorOne fractions) 0 1 = Icc 0 1 := by
  have sub : fractions ⊆ Icc (0 : ℝ) 1 := inter_subset_left
  rw [disc_indicatorOne (S := fractions) (countable_null ((countable_range _).mono inter_subset_right)) sub]
  refine Subset.antisymm (closure_minimal sub isClosed_Icc) ?_
  intro x hx
  refine Metric.mem_closure_iff.mpr fun δ hd => ?_
  obtain ⟨a, b, ab, inside⟩ := local_interval hx hd
  obtain ⟨q, hq⟩ := exists_rat_btwn ab
  exact ⟨q, ⟨(inside q hq).1, q, rfl⟩, by rw [dist_comm]; exact (inside q hq).2⟩

private lemma spikes_disc : Disc (indicatorOne spikes) 0 1 = insert 0 spikes := by
  have sub : spikes ⊆ Icc (0 : ℝ) 1 := by
    rintro _ ⟨n, rfl⟩
    exact ⟨by positivity, div_le_one_of_le₀ (by simp) (by positivity)⟩
  have ht : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  rw [disc_indicatorOne (S := spikes) (countable_null (countable_range _)) sub]
  exact Subset.antisymm (closure_minimal (subset_insert _ _) ht.isCompact_insert_range.isClosed)
    (insert_subset (mem_closure_of_tendsto ht (Eventually.of_forall fun n => ⟨n, rfl⟩))
      subset_closure)

/-- On the unit interval this is x at fractions and x + 1 elsewhere. -/
def shifted (x : ℝ) : ℝ := x + 1 - indicatorOne fractions x

private lemma shifted_disc : Disc shifted 0 1 = Icc 0 1 := by
  refine Subset.antisymm (fun _ hx => hx.1) ?_
  intro x hx
  have d : x ∈ Disc (indicatorOne fractions) 0 1 := by rwa [fractions_disc]
  refine ⟨hx, fun c => d.2 ?_⟩
  have eq : indicatorOne fractions = fun y => y + 1 - shifted y := by
    funext y
    simp [shifted]
  rw [eq]
  exact (continuousWithinAt_id.add continuousWithinAt_const).sub c

private lemma not_all {f : ℝ → ℝ} (h : Disc f 0 1 = Icc 0 1) : ¬ Integrable f 0 1 := by
  intro hi
  have d := forward hi
  rw [h] at d
  exact no_interval zero_lt_one (d.mono Ioo_subset_Icc_self)

/-- Options two, three and five admit arbitrarily close lower and upper sums. -/
theorem reached_by_columns :
    (¬ Integrable (indicatorOne fractions) 0 1) ∧
    Integrable (indicatorOne spikes) 0 1 ∧
    Integrable (indicatorOne cantorSet) 0 1 ∧
    (¬ Integrable shifted 0 1) ∧
    (∀ f : ℝ → ℝ, MonotoneOn f (Icc 0 1) → Integrable f 0 1) ∧
    Disc (indicatorOne fractions) 0 1 = Icc 0 1 ∧
    Disc (indicatorOne spikes) 0 1 = insert 0 spikes ∧
    Disc (indicatorOne cantorSet) 0 1 = cantorSet ∧ Null cantorSet ∧
    Disc shifted 0 1 = Icc 0 1 ∧
    ∀ f : ℝ → ℝ, MonotoneOn f (Icc 0 1) → (Disc f 0 1).Countable := by
  have cd := (disc_indicatorOne cantor_null cantorSet_subset_unitInterval).trans
    isClosed_cantorSet.closure_eq
  refine ⟨not_all fractions_disc, backward one_pos (bounded _) ?_,
    backward one_pos (bounded _) ?_, not_all shifted_disc, ?_, fractions_disc, spikes_disc,
    cd, cantor_null, shifted_disc, fun _ h => h.countable_not_continuousWithinAt⟩
  · rw [spikes_disc]
    exact countable_null ((countable_range _).insert _)
  · rw [cd]; exact cantor_null
  · intro f h
    refine backward one_pos ⟨max (-f 0) (f 1), fun x hx => abs_le.mpr ⟨?_, ?_⟩⟩
      (countable_null h.countable_not_continuousWithinAt)
    · exact (neg_le.mpr (le_max_left _ _)).trans (h (left_mem_Icc.mpr zero_le_one) hx hx.1)
    · exact (h hx (right_mem_Icc.mpr zero_le_one) hx.2).trans (le_max_right _ _)

end Arche.Lessons.Astra.ClaimsDevAnaMeasureMonotoneSortedCoins2.Columns
