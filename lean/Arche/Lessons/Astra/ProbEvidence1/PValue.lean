import Mathlib
open MeasureTheory Set ProbabilityTheory Filter Topology
namespace Arche.Lessons.Astra.ProbEvidence1.PValue

noncomputable def G (μ : Measure ℝ) (t : ℝ) := μ.real (Ici t)

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

lemma anti : Antitone (G μ) := fun _ _ hab => measureReal_mono (Ici_subset_Ici.mpr hab)

lemma bound {u : ℝ} (hu : 0 ≤ u) : μ.real {t | G μ t ≤ u} ≤ u := by
  let D := {t | G μ t ≤ u}
  by_cases hmin : ∃ t, IsLeast D t
  · obtain ⟨t, ht, hlow⟩ := hmin
    exact (measureReal_mono (μ := μ) (show D ⊆ Ici t from fun _ hx => hlow hx)).trans ht
  -- With no left endpoint, the rational closed tails in D exhaust D from within.
  let J := {q : ℚ // (q : ℝ) ∈ D}
  let A (q : J) := Ici (q.val : ℝ)
  have he : D = ⋃ q, A q := by
    ext x
    constructor
    · intro hx
      have h : ∃ y ∈ D, y < x := by
        by_contra! h
        exact hmin ⟨x, hx, fun y hy => h y hy⟩
      obtain ⟨y, hy, hyx⟩ := h
      obtain ⟨q,hq,hxq⟩ := exists_rat_btwn hyx
      exact mem_iUnion.mpr ⟨⟨q, (anti μ hq.le).trans hy⟩, hxq.le⟩
    · intro hx
      obtain ⟨q, hq⟩ := mem_iUnion.mp hx
      exact (anti μ (show (q.val : ℝ) ≤ x from hq)).trans q.property
  have hd : Directed (· ⊆ ·) A := by
    intro i j
    rcases le_total (i.val : ℝ) j.val with h|h
    · exact ⟨i, Subset.rfl, Ici_subset_Ici.mpr h⟩
    · exact ⟨j, Ici_subset_Ici.mpr h, Subset.rfl⟩
  change (μ D).toReal ≤ u
  rw [← ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ D) hu, he, hd.measure_iUnion]
  exact iSup_le fun q => (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ _) hu).mpr q.property

lemma exact_tail (hc : Continuous (cdf μ)) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    μ.real {t | G μ t ≤ u} = u := by
  refine le_antisymm (bound μ hu.1) ?_
  rcases hu.1.eq_or_lt with h|h
  · rw [← h]
    exact measureReal_nonneg
  rcases hu.2.eq_or_lt with e|e
  · rw [e, show {t | G μ t ≤ 1} = univ from eq_univ_of_forall (fun _ => measureReal_le_one)]
    simp
  have ht (x : ℝ) : G μ x = 1 - cdf μ x := by
    have hz : μ {x} = 0 := by
      conv_lhs => rw [← measure_cdf μ]
      rw [StieltjesFunction.measure_singleton, hc.continuousAt.continuousWithinAt.leftLim_eq]
      simp
    rw [G, ← measureReal_congr (Ioi_ae_eq_Ici' hz), ← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, cdf_eq_real]
  obtain ⟨a,ha⟩ := ((tendsto_cdf_atBot μ).eventually (gt_mem_nhds (show 0 < 1-u by linarith))).exists
  obtain ⟨b,hb⟩ := ((tendsto_cdf_atTop μ).eventually (lt_mem_nhds (show 1-u < 1 by linarith))).exists
  obtain ⟨c,hc'⟩ := intermediate_value_univ a b hc (show 1-u ∈ Icc (cdf μ a) (cdf μ b) from
    ⟨le_of_lt ha,le_of_lt hb⟩)
  have he : G μ c = u := by rw [ht, hc']; ring
  exact he.ge.trans (measureReal_mono (show Ici c ⊆ {t | G μ t ≤ u} from
    fun _ hx => (anti μ hx).trans he.le))

theorem p_value {X : Type*} [MeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P]
    {T : X → ℝ} (hT : Measurable T) :
    let p := fun x => P.real {y | T x ≤ T y}
    Measurable p ∧ (∀ x, p x ∈ Icc (0:ℝ) 1) ∧
      (∀ u ∈ Icc (0:ℝ) 1, P.real {x | p x ≤ u} ≤ u) ∧
      (Continuous (cdf (P.map T)) → ∀ u ∈ Icc (0:ℝ) 1, P.real {x | p x ≤ u} = u) := by
  have hp : (fun x => P.real {y | T x ≤ T y}) = G (P.map T) ∘ T := by
    ext x
    rw [Function.comp_apply, G, map_measureReal_apply hT measurableSet_Ici]
    rfl
  intro p
  have hp' : p = G (P.map T) ∘ T := hp
  rw [hp']
  have hm := (anti (P.map T)).measurable
  have he (u : ℝ) : P.real {x | (G (P.map T) ∘ T) x ≤ u} =
      (P.map T).real {t | G (P.map T) t ≤ u} :=
    (map_measureReal_apply hT (measurableSet_le hm measurable_const)).symm
  refine ⟨hm.comp hT, fun _ => ⟨measureReal_nonneg,measureReal_le_one⟩, ?_, ?_⟩
  · intro u hu
    rw [he]
    exact bound _ hu.1
  · intro hc u hu
    rw [he]
    exact exact_tail _ hc hu

end Arche.Lessons.Astra.ProbEvidence1.PValue
