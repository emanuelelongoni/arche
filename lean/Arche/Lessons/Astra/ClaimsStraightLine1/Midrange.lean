import Mathlib

namespace Arche.Lessons.Astra.ClaimsStraightLine1.Midrange
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter

private abbrev I := Icc (0:ℝ) 1
private abbrev m := (volume : Measure ℝ).restrict I

private theorem clipped (n : ℕ) (hn : 0 < n) (a : ℝ) (ha : a ∈ I) :
    (∫ t, (max (a-t) 0)^n ∂m) = a^(n+1)/(n+1 : ℝ) := by
  have he : (fun t : ℝ => (max (a-t) 0)^n) =
      (Iic a).indicator (fun t => (a-t)^n) := by
    funext t
    by_cases h : t ≤ a
    · simp [Set.indicator_of_mem, h]
    · simp [h, max_eq_right (sub_nonpos.mpr (le_of_not_ge h)), zero_pow hn.ne']
  have hi : I ∩ Iic a = Icc 0 a := by
    ext x
    simp only [mem_inter_iff, mem_Icc, mem_Iic, I]
    exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,h.2.trans ha.2⟩,h.2⟩⟩
  rw [he, setIntegral_indicator measurableSet_Iic, hi, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le ha.1, intervalIntegral.integral_comp_sub_left (fun x => x^n),
    sub_self, sub_zero, integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]

private theorem memI : ∀ᵐ z ∂m.prod m, z.1 ∈ I ∧ z.2 ∈ I := by
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.prod measurableSet_Icc)).mpr
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact ⟨hs,ht⟩

private theorem common (n : ℕ) (hn : 0 < n) :
    (∫ z, (max (1-z.1-z.2) 0)^n ∂(m.prod m)) = 1 / (((n:ℝ)+1)*(n+2)) := by
  have hi : Integrable (fun z : ℝ × ℝ => (max (1-z.1-z.2) 0)^n) (m.prod m) := by
    apply (integrable_const (1:ℝ)).mono' (by fun_prop)
    filter_upwards [memI] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact pow_le_one₀ (by positivity) (max_le (by linarith [hz.1.1,hz.2.1]) zero_le_one)
  rw [integral_prod _ hi]
  trans ∫ s, (max (1-s) 0)^(n+1) / ((n:ℝ)+1) ∂m
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hs' : 1-s ∈ I := ⟨sub_nonneg.mpr hs.2, sub_le_self _ hs.1⟩
    rw [max_eq_left hs'.1]
    exact clipped n hn _ hs'
  rw [integral_div, clipped (n+1) (by omega) _ ⟨zero_le_one, le_rfl⟩, one_pow, Nat.cast_add,
    Nat.cast_one, div_div]
  ring

private theorem len (a : ℝ) (ha : a ≤ 1) :
    m.real (Iic a) = max a 0 := by
  have hi : Iic a ∩ I = Icc 0 a := by
    ext x
    simp only [mem_inter_iff, mem_Icc, mem_Iic, I]
    exact ⟨fun h => ⟨h.2.1,h.1⟩, fun h => ⟨h.2,h.1,h.2.trans ha⟩⟩
  rw [measureReal_def, Measure.restrict_apply measurableSet_Iic, hi, Real.volume_Icc,
    sub_zero, ENNReal.toReal_ofReal']

private theorem triangle (a : ℝ) (ha : a ∈ I) :
    (m.prod m).real {z | z.1 + z.2 ≤ a} = a^2/2 := by
  have hm : MeasurableSet {z : ℝ × ℝ | z.1 + z.2 ≤ a} := measurableSet_le (by fun_prop) measurable_const
  rw [← integral_indicator_one hm, integral_prod _ (show Integrable ({z : ℝ × ℝ | z.1 + z.2 ≤ a}.indicator (1 : ℝ × ℝ → ℝ)) (m.prod m) from (integrable_const (1:ℝ)).indicator hm)]
  trans ∫ s, (max (a-s) 0)^1 ∂m
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [pow_one, ← len _ ((sub_le_self a hs.1).trans ha.2), ← integral_indicator_one measurableSet_Iic]
    apply integral_congr_ae
    filter_upwards with t
    simp [Set.indicator, le_sub_iff_add_le']
  simpa [one_add_one_eq_two] using clipped 1 (by decide) a ha

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {U : Fin n → Ω → ℝ}

omit [IsProbabilityMeasure P] in
private theorem tail (hu : ∀ i, pdf.IsUniform (U i) (Icc (-1) 1) P volume)
    (hi : iIndepFun U P) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    P.real {ω | ∀ i, U i ω ∈ Icc (2*a-1) (1-2*b)} = (max (1-a-b) 0)^n := by
  let S := Icc (2*a-1) (1-2*b)
  have he : {ω | ∀ i, U i ω ∈ S} = ⋂ i ∈ (Finset.univ : Finset (Fin n)), U i ⁻¹' S := by
    ext; simp
  have hs : Icc (-1) 1 ∩ S = S := inter_eq_right.mpr
    (Icc_subset_Icc (by linarith) (by linarith))
  rw [measureReal_def, he, hi.measure_inter_preimage_eq_mul Finset.univ
    (sets := fun _ => S) (fun _ _ => measurableSet_Icc), ENNReal.toReal_prod]
  have h (i : Fin n) : (P (U i ⁻¹' S)).toReal = max (1-a-b) 0 := by
    rw [(hu i).measure_preimage measurableSet_Icc, hs, ENNReal.toReal_div, Real.volume_Icc,
      Real.volume_Icc, ENNReal.toReal_ofReal', ENNReal.toReal_ofReal']
    norm_num
    rcases le_total (1-a-b) 0 with h|h
    · rw [max_eq_right h, max_eq_right (by linarith)]; ring
    · rw [max_eq_left h, max_eq_left (by linarith)]; ring
  simp [h]

-- Integrate the probability that all observations lie in the shrunken interval.
-- Only the total cut from the two ends matters, so three choices give the same value.
private theorem moment (hn : 0 < n) (hu : ∀ i, pdf.IsUniform (U i) (Icc (-1) 1) P volume)
    (hi : iIndepFun U P) (hm : ∀ i, Measurable (U i))
    (a b : ℝ × ℝ → ℝ) (ma : Measurable a) (mb : Measurable b)
    (hab : ∀ z, z.1 ∈ I → z.2 ∈ I → 0 ≤ a z ∧ 0 ≤ b z ∧ a z + b z = z.1+z.2)
    (g : Ω → ℝ)
    (hg : ∀ᵐ ω ∂P, (m.prod m).real {z | ∀ i, U i ω ∈ Icc (2*a z-1) (1-2*b z)} = g ω) :
    Integrable g P ∧ (∫ ω, g ω ∂P) = 1 / (((n:ℝ)+1)*(n+2)) := by
  let S := {p : Ω × ℝ × ℝ | ∀ i, U i p.1 ∈ Icc (2*a p.2-1) (1-2*b p.2)}
  have ms : MeasurableSet S := by
    simp only [S, Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro i
    have h1 : Measurable (fun p : Ω × ℝ × ℝ => 2 * a p.2 - 1) := by fun_prop
    have h2 : Measurable (fun p : Ω × ℝ × ℝ => 1 - 2 * b p.2) := by fun_prop
    have h3 : Measurable (fun p : Ω × ℝ × ℝ => U i p.1) := (hm i).comp measurable_fst
    exact (measurableSet_le h1 h3).inter (measurableSet_le h3 h2)
  have he : (fun ω => (m.prod m).real (Prod.mk ω ⁻¹' S)) =ᵐ[P] g := hg
  refine ⟨(Measure.integrable_measure_prodMk_left ms (measure_ne_top (P.prod (m.prod m)) S)).congr he, ?_⟩
  rw [← integral_congr_ae he, ← common n hn]
  simp only [measureReal_def]
  rw [integral_toReal (measurable_measure_prodMk_left (ν := m.prod m) ms).aemeasurable
    (Eventually.of_forall fun _ => measure_lt_top _ _), ← Measure.prod_apply ms,
    Measure.prod_apply_symm ms,
    ← integral_toReal (measurable_measure_prodMk_right (μ := P) ms).aemeasurable
      (Eventually.of_forall fun _ => measure_lt_top _ _)]
  apply integral_congr_ae
  filter_upwards [memI] with z hz
  obtain ⟨ha,hb,hs⟩ := hab z hz.1 hz.2
  rw [← sub_add_eq_sub_sub, ← hs, sub_add_eq_sub_sub]
  exact tail hu hi (a := a z) (b := b z) ha hb

private theorem compare (hn : 0 < n) :
    2 / (((n:ℝ)+1)*(n+2)) < 1 / (3*n) ↔ 3 ≤ n := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  constructor
  · intro h
    by_contra hb
    have hc : n = 1 ∨ n = 2 := by omega
    rcases hc with rfl | rfl <;> norm_num at h
  · intro h
    have hh : (3:ℝ) ≤ n := by exact_mod_cast h
    nlinarith [mul_nonneg hn'.le (sub_nonneg.mpr hh)]

theorem certificate [NeZero n] (hu : ∀ i, pdf.IsUniform (U i) (Icc (-1) 1) P volume)
    (hi : iIndepFun U P) (hm : ∀ i, Measurable (U i)) :
    (∫ ω, ((Finset.univ.inf' Finset.univ_nonempty (fun i => U i ω) +
      Finset.univ.sup' Finset.univ_nonempty (fun i => U i ω)) / 2)^2 ∂P) =
      2 / (((n:ℝ)+1)*(n+2)) ∧
    (2 / (((n:ℝ)+1)*(n+2)) < 1 / (3*n) ↔ 3 ≤ n) := by
  have hn : 0 < n := NeZero.pos n
  refine ⟨?_, compare hn⟩
  -- L and R are the distances from the endpoints after scaling to [0,1].
  -- L²/2 and R²/2 are triangle areas, and LR is a rectangle area.
  let L (ω : Ω) := (Finset.univ.inf' Finset.univ_nonempty (fun i => U i ω) + 1)/2
  let R (ω : Ω) := (1 - Finset.univ.sup' Finset.univ_nonempty (fun i => U i ω))/2
  have hiff (ω : Ω) (a b : ℝ) :
      (∀ i, U i ω ∈ Icc (2*a-1) (1-2*b)) ↔ a ≤ L ω ∧ b ≤ R ω := by
    simp only [Set.mem_Icc, forall_and, L, R]
    have ea (x : ℝ) : a ≤ (x+1)/2 ↔ 2*a-1 ≤ x := by constructor <;> intro h <;> linarith
    have eb (x : ℝ) : b ≤ (1-x)/2 ↔ x ≤ 1-2*b := by constructor <;> intro h <;> linarith
    rw [ea, eb, Finset.le_inf'_iff, Finset.sup'_le_iff]
    simp
  have hbounds : ∀ᵐ ω ∂P, L ω ∈ I ∧ R ω ∈ I := by
    have hs : ∀ᵐ ω ∂P, ∀ i, U i ω ∈ Icc (-1) 1 := by
      rw [ae_all_iff]
      intro i
      rw [ae_iff]
      change P (U i ⁻¹' (Icc (-1) 1)ᶜ) = 0
      rw [(hu i).measure_preimage measurableSet_Icc.compl]
      simp
    filter_upwards [hs] with ω h
    have ha := (hiff ω 0 0).mp (by simpa using h)
    have hle := Finset.inf'_le (s := Finset.univ) (fun i => U i ω) (Finset.mem_univ (0 : Fin n))
    have hge := Finset.le_sup' (s := Finset.univ) (fun i => U i ω) (Finset.mem_univ (0 : Fin n))
    exact ⟨⟨ha.1,by unfold L; linarith [(h 0).2]⟩, ⟨ha.2, by unfold R; linarith [(h 0).1]⟩⟩
  obtain ⟨il,hl⟩ := moment hn hu hi hm (fun z => z.1+z.2) (fun _ => 0)
    (by fun_prop) measurable_const
    (fun z h k => ⟨add_nonneg h.1 k.1, le_rfl, add_zero _⟩) (fun ω => (L ω)^2/2) (by
      filter_upwards [hbounds] with ω h
      simp only [hiff, h.2.1, and_true]
      exact triangle _ h.1)
  obtain ⟨ir,hr⟩ := moment hn hu hi hm (fun _ => 0) (fun z => z.1+z.2)
    measurable_const (by fun_prop)
    (fun z h k => ⟨le_rfl, add_nonneg h.1 k.1, zero_add _⟩) (fun ω => (R ω)^2/2) (by
      filter_upwards [hbounds] with ω h
      simp only [hiff, h.1.1, true_and]
      exact triangle _ h.2)
  obtain ⟨ib,hb⟩ := moment hn hu hi hm Prod.fst Prod.snd measurable_fst measurable_snd
    (fun _ h k => ⟨h.1,k.1,rfl⟩) (fun ω => L ω * R ω) (by
      filter_upwards [hbounds] with ω h
      simp only [hiff]
      change (m.prod m).real (Iic (L ω) ×ˢ Iic (R ω)) = _
      rw [measureReal_prod_prod, len _ h.1.2, len _ h.2.2, max_eq_left h.1.1, max_eq_left h.2.1])
  trans ∫ ω, 2 * ((L ω)^2/2 + (R ω)^2/2 - L ω * R ω) ∂P
  · apply integral_congr_ae
    filter_upwards with ω
    unfold L R
    ring
  rw [integral_const_mul, integral_sub (show Integrable (fun ω => (L ω)^2/2 + (R ω)^2/2) P from il.add ir) ib, integral_add il ir, hl, hr, hb]
  ring

end
end Arche.Lessons.Astra.ClaimsStraightLine1.Midrange
