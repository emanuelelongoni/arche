import Mathlib

open MeasureTheory ProbabilityTheory Finset Set
namespace Arche.Lessons.Astra.ClaimsDevProbEvidenceDualityBehindACurtain1.Median

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure ℝ} [NullSingletonClass μ] {m : ℝ} {n : ℕ}

private def low (n k : ℕ) := Finset.univ.filter (fun s : Finset (Fin n) => s.card < k)

private def bad (n k : ℕ) := low n k ∪ (low n k).image (fun s => sᶜ)

private lemma bad_mem (s : Finset (Fin n)) (k : ℕ) :
    s ∈ bad n k ↔ s.card < k ∨ sᶜ.card < k := by
  simp only [bad, Finset.mem_union, Finset.mem_image, low, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro (h | ⟨t, ht, rfl⟩)
    · exact Or.inl h
    · exact Or.inr (by simpa using ht)
  · exact Or.imp_right fun h => ⟨sᶜ,h,compl_compl _⟩

private lemma bad_card {k : ℕ} (h : 2 * k ≤ n) : (bad n k).card = 2 * (low n k).card := by
  have dis : Disjoint (low n k) ((low n k).image (fun s => sᶜ)) := by
    apply Finset.disjoint_left.mpr
    intro s hs ht
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp ht
    simp [low, Finset.card_compl] at hs ht
    omega
  rw [bad, Finset.card_union_of_disjoint dis, Finset.card_image_of_injective _ compl_injective,
    two_mul]

private lemma low_two (n : ℕ) : (low n 2).card = 1 + n := by
  let U := (Finset.univ : Finset (Fin n))
  have eq : low n 2 = U.powersetCard 0 ∪ U.powersetCard 1 := by
    ext s
    simp only [low,U,Finset.mem_union,Finset.mem_filter,Finset.mem_powersetCard, Finset.mem_univ,Finset.subset_univ,true_and]
    omega
  have dis : Disjoint (U.powersetCard 0) (U.powersetCard 1) := by
    apply Finset.disjoint_left.mpr
    intro s h g
    simp only [Finset.mem_powersetCard] at h g
    omega
  rw [eq, Finset.card_union_of_disjoint dis]
  simp [U]

private def signs (X : Fin n → Ω → ℝ) (m : ℝ) (s : Finset (Fin n)) :=
  ⋂ i ∈ Finset.univ, X i ⁻¹' (if i ∈ s then Iio m else Ioi m)

omit [MeasurableSpace Ω] in
private lemma read_signs {X : Fin n → Ω → ℝ} {s : Finset (Fin n)} {ω : Ω}
    (h : ω ∈ signs X m s) :
    (Finset.univ.filter fun i => X i ω < m) = s ∧
    (Finset.univ.filter fun i => m < X i ω) = sᶜ := by
  simp only [signs, Set.mem_iInter, Finset.mem_univ, forall_true_left, Set.mem_preimage] at h
  constructor <;> ext i <;> specialize h i <;> split at h
  all_goals simp_all [Set.mem_Iio,Set.mem_Ioi]
  all_goals exact h.le

private lemma chance (X : Fin n → Ω → ℝ) (meas : ∀ i, Measurable (X i))
    (law : ∀ i, P.map (X i) = μ) (ind : iIndepFun X P)
    (left : μ.real (Iio m) = 1/2) (right : μ.real (Ioi m) = 1/2)
    (k : ℕ) (hk : 2 * k ≤ n) :
    P.real {ω | k ≤ (Finset.univ.filter fun i => X i ω < m).card ∧
                k ≤ (Finset.univ.filter fun i => m < X i ω).card} =
      1 - 2 * (low n k).card / 2 ^ n := by
  have ms (s : Finset (Fin n)) (i : Fin n) :
      MeasurableSet (if i ∈ s then Iio m else Ioi m) := by
    split <;> measurability
  have measurable (s : Finset (Fin n)) : MeasurableSet (signs X m s) :=
    MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => (meas i) (ms s i)
  have fair (s : Finset (Fin n)) : P.real (signs X m s) = (1/2 : ℝ) ^ n := by
    rw [measureReal_def, signs, ind.measure_inter_preimage_eq_mul Finset.univ (fun i _ => ms s i),
      ENNReal.toReal_prod]
    have eq (i : Fin n) : (P (X i ⁻¹' (if i ∈ s then Iio m else Ioi m))).toReal = 1/2 := by
      rw [← Measure.map_apply (meas i) (ms s i), law]
      split
      · exact left
      · exact right
    simp [eq]
  have dis : Set.PairwiseDisjoint (↑(bad n k)) (signs X m) := by
    intro s _ t _ ne
    exact Set.disjoint_left.mpr fun _ hs ht =>
      ne ((read_signs hs).1.symm.trans (read_signs ht).1)
  have sure : ∀ᵐ ω ∂P, ∀ i, X i ω ≠ m := by
    apply ae_all_iff.mpr
    intro i
    rw [ae_iff]
    simp only [not_ne_iff]
    change P (X i ⁻¹' {m}) = 0
    rw [← Measure.map_apply (meas i) (measurableSet_singleton m), law, measure_singleton]
  let fail := ⋃ s ∈ bad n k, signs X m s
  have eq : {ω | k ≤ (Finset.univ.filter fun i => X i ω < m).card ∧
                 k ≤ (Finset.univ.filter fun i => m < X i ω).card} =ᵐ[P] failᶜ := by
    filter_upwards [sure] with ω h
    let s := Finset.univ.filter fun i => X i ω < m
    have mem : ω ∈ signs X m s := by
      apply Set.mem_iInter₂.mpr
      intro i _
      simp only [Set.mem_preimage, s, Finset.mem_filter, Finset.mem_univ, true_and]
      split
      · exact ‹X i ω < m›
      · exact lt_of_le_of_ne (le_of_not_gt ‹¬ X i ω < m›) (h i).symm
    have iff : ω ∈ fail ↔ s ∈ bad n k := by
      constructor
      · intro hw
        obtain ⟨t, ht, wt⟩ := Set.mem_iUnion₂.mp hw
        rwa [show s = t from (read_signs wt).1]
      · exact fun hs => Set.mem_iUnion₂.mpr ⟨s,hs,mem⟩
    rw [Set.mem_compl_iff, iff, bad_mem, (read_signs mem).2]
    simp [s]
  have mf : MeasurableSet fail :=
    MeasurableSet.iUnion fun s => MeasurableSet.iUnion fun _ => measurable s
  rw [measureReal_congr eq, probReal_compl_eq_one_sub mf,
    measureReal_biUnion_finset dis (fun s _ => measurable s)]
  simp only [fair, Finset.sum_const, nsmul_eq_mul, bad_card hk, Nat.cast_mul, Nat.cast_ofNat]
  rw [show (1/2 : ℝ)^n = 1 / 2^n by rw [div_pow, one_pow]]
  ring

theorem six (X : Fin 6 → Ω → ℝ) (meas : ∀ i, Measurable (X i))
    (law : ∀ i, P.map (X i) = μ) (ind : iIndepFun X P)
    (left : μ.real (Iio m) = 1/2) (right : μ.real (Ioi m) = 1/2) :
    P.real {ω | Finset.univ.inf' Finset.univ_nonempty (fun i => X i ω) < m ∧
      m < Finset.univ.sup' Finset.univ_nonempty (fun i => X i ω)} = 31/32 := by
  have one : low 6 1 = {∅} := by
    ext s
    simp [low]
  have h := chance X meas law ind left right 1 (by decide)
  rw [one,Finset.card_singleton] at h
  norm_num at h
  simpa [Finset.inf'_lt_iff, Finset.lt_sup'_iff, Nat.one_le_iff_ne_zero,
    Finset.ne_empty_iff_nonempty, Finset.filter_nonempty_iff] using h

theorem two (hn : 4 ≤ n) (X : Fin n → Ω → ℝ) (meas : ∀ i, Measurable (X i))
    (law : ∀ i, P.map (X i) = μ) (ind : iIndepFun X P)
    (left : μ.real (Iio m) = 1/2) (right : μ.real (Ioi m) = 1/2) :
    P.real {ω | 2 ≤ (Finset.univ.filter fun i => X i ω < m).card ∧
                2 ≤ (Finset.univ.filter fun i => m < X i ω).card} =
      1 - 2 * (1 + (n : ℝ)) / 2 ^ n := by
  simpa only [low_two, Nat.cast_add, Nat.cast_one] using chance X meas law ind left right 2 hn

/-- The two strict coverage probabilities for independent samples from a
common atomless real law. The median is specified by its two half-lines. -/
theorem certificate (left : μ.real (Iio m) = 1/2) (right : μ.real (Ioi m) = 1/2) :
    (∀ X : Fin 6 → Ω → ℝ, (∀ i, Measurable (X i)) → (∀ i, P.map (X i) = μ) →
      iIndepFun X P →
      P.real {ω | Finset.univ.inf' Finset.univ_nonempty (fun i => X i ω) < m ∧
        m < Finset.univ.sup' Finset.univ_nonempty (fun i => X i ω)} = 31/32) ∧
    (∀ n : ℕ, 4 ≤ n → ∀ X : Fin n → Ω → ℝ, (∀ i, Measurable (X i)) →
      (∀ i, P.map (X i) = μ) → iIndepFun X P →
      P.real {ω | 2 ≤ (Finset.univ.filter fun i => X i ω < m).card ∧
                  2 ≤ (Finset.univ.filter fun i => m < X i ω).card} =
        1 - 2 * (1 + (n : ℝ)) / 2 ^ n) :=
  ⟨fun X h l i => six X h l i left right,
    fun _ hn X h l i => two hn X h l i left right⟩

end Arche.Lessons.Astra.ClaimsDevProbEvidenceDualityBehindACurtain1.Median
