import Arche.Lessons.Curves.Crofton
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Arche.Lessons.IntegralGeometry.Lines

namespace Arche.Lessons.IntegralGeometry.SharedB
open Set Real MeasureTheory Filter
open scoped ENNReal Topology RealInnerProductSpace
open Curves.Crofton (cells count recover refinement)
noncomputable section

variable {E : Type*} [PseudoEMetricSpace E]

/-- The `i`-th point of the division of `[a,b]` into `2^k` equal intervals. -/
def pt (k : ℕ) (a b : ℝ) (i : ℕ) : ℝ := a + (b-a) * (i / 2^k)

/-- The sum `V_k(g)` over the division `T_k`. -/
def V (k : ℕ) (a b : ℝ) (g : ℝ → E) : ℝ≥0∞ :=
  ∑ i ∈ Finset.range (2^k), edist (g (pt k a b i)) (g (pt k a b (i+1)))

lemma V_zero (a b : ℝ) (g : ℝ → E) : V 0 a b g = edist (g a) (g b) := by simp [V,pt]

lemma V_succ (k : ℕ) (a b : ℝ) (g : ℝ → E) :
    V (k+1) a b g = V k a ((a+b)/2) g + V k ((a+b)/2) b g := by
  unfold V
  rw [pow_succ,mul_two,Finset.sum_range_add]
  have l (i : ℕ) : pt (k+1) a b i = pt k a ((a+b)/2) i := by
    unfold pt; field_simp; ring
  have r (i : ℕ) : pt (k+1) a b (2^k+i) = pt k ((a+b)/2) b i := by
    unfold pt; push_cast; field_simp; ring
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by rw [l,l]
  · exact Finset.sum_congr rfl fun i _ => by rw [r,add_assoc,r]

/-- geo.integral.crofton.proof, step 1, first claim. -/
lemma V_mono (a b : ℝ) (g : ℝ → E) : Monotone (fun k => V k a b g) := by
  apply monotone_nat_of_le_succ
  intro k
  induction k generalizing a b with
  | zero =>
    rw [V_succ]; simp only [V_zero]
    exact edist_triangle _ _ _
  | succ k ih =>
    rw [V_succ,V_succ (k+1)]
    exact add_le_add (ih _ _) (ih _ _)

lemma pt_mem {a b : ℝ} (hab : a ≤ b) (k i : ℕ) (hi : i ≤ 2^k) : pt k a b i ∈ Icc a b := by
  have h : (i:ℝ) ≤ 2^k := by exact_mod_cast hi
  have h1 : (i:ℝ)/2^k ≤ 1 := (div_le_one (by positivity)).mpr h
  have h0 : 0 ≤ (i:ℝ)/2^k := by positivity
  unfold pt
  constructor <;> nlinarith [sub_nonneg.mpr hab]

lemma V_le {a b : ℝ} (hab : a ≤ b) (k : ℕ) (g : ℝ → E) : V k a b g ≤ eVariationOn g (Icc a b) := by
  unfold V
  rw [Finset.sum_congr rfl fun i _ => edist_comm (g (pt k a b i)) (g (pt k a b (i+1)))]
  apply eVariationOn.sum_le_of_monotoneOn_Iic
  · intro i _ j _ h
    unfold pt
    have : (i:ℝ) ≤ j := by exact_mod_cast h
    have := sub_nonneg.mpr hab
    gcongr
  · exact fun i hi => pt_mem hab k i hi

/-- The number of the point of `T_k` next to `t` on the left. -/
def idx (k : ℕ) (a b t : ℝ) : ℕ := ⌊(t-a)/(b-a) * 2^k⌋₊

lemma idx_mono {a b : ℝ} (hab : a < b) (k : ℕ) : Monotone (idx k a b) := by
  intro s t h
  have := sub_pos.mpr hab
  unfold idx
  gcongr

lemma idx_le {a b t : ℝ} (hab : a < b) (ht : t ≤ b) (k : ℕ) : idx k a b t ≤ 2^k := by
  have := sub_pos.mpr hab
  apply Nat.floor_le_of_le
  push_cast
  have h : (t-a)/(b-a) ≤ 1 := (div_le_one this).mpr (by linarith)
  nlinarith [pow_pos (two_pos : (0:ℝ)<2) k]

lemma idx_tendsto {a b t : ℝ} (hab : a < b) (ht : a ≤ t) :
    Tendsto (fun k => pt k a b (idx k a b t)) atTop (𝓝 t) := by
  have hp := sub_pos.mpr hab
  have h0 : 0 ≤ (t-a)/(b-a) := div_nonneg (sub_nonneg.mpr ht) hp.le
  have hh := (tendsto_nat_floor_mul_div_atTop h0).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))
  have := (hh.const_mul (b-a)).const_add a
  rw [mul_div_cancel₀ _ hp.ne',add_sub_cancel] at this
  exact this

lemma sum_idx {a b : ℝ} (k m : ℕ) (g : ℝ → E) (j : ℕ → ℕ) (hj : Monotone j) (hb : ∀ i, j i ≤ 2^k) :
    ∑ i ∈ Finset.range m, edist (g (pt k a b (j (i+1)))) (g (pt k a b (j i))) ≤ V k a b g := by
  have h (m : ℕ) : ∑ i ∈ Finset.range m, edist (g (pt k a b (j (i+1)))) (g (pt k a b (j i))) ≤
      ∑ i ∈ Finset.Ico (j 0) (j m), edist (g (pt k a b i)) (g (pt k a b (i+1))) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ,← Finset.sum_Ico_consecutive _ (hj (Nat.zero_le m)) (hj m.le_succ),
        edist_comm]
      exact add_le_add ih (edist_le_Ico_sum_edist (fun i => g (pt k a b i)) (hj m.le_succ))
  apply (h m).trans
  apply Finset.sum_le_sum_of_subset
  intro i hi
  simp only [Finset.mem_Ico,Finset.mem_range] at hi ⊢
  exact hi.2.trans_le (hb m)

/-- geo.integral.crofton.proof, step 1, second claim: halving is enough for a continuous map. -/
theorem iSup_V {a b : ℝ} (hab : a < b) (g : ℝ → E) (hg : ContinuousOn g (Icc a b)) :
    (⨆ k, V k a b g) = eVariationOn g (Icc a b) := by
  apply le_antisymm (iSup_le fun k => V_le hab.le k g)
  unfold eVariationOn
  apply iSup_le
  rintro ⟨m,⟨u,hu,hm⟩⟩
  have lim (i : ℕ) : Tendsto (fun k => g (pt k a b (idx k a b (u i)))) atTop (𝓝 (g (u i))) := by
    apply (hg _ (hm i)).tendsto.comp
    apply tendsto_nhdsWithin_iff.mpr ⟨idx_tendsto hab (hm i).1,?_⟩
    exact Eventually.of_forall fun k => pt_mem hab.le k _ (idx_le hab (hm i).2 k)
  have ls : Tendsto (fun k => ∑ i ∈ Finset.range m, edist (g (pt k a b (idx k a b (u (i+1)))))
      (g (pt k a b (idx k a b (u i))))) atTop
      (𝓝 (∑ i ∈ Finset.range m, edist (g (u (i+1))) (g (u i)))) :=
    tendsto_finsetSum _ fun i _ => (lim (i+1)).edist (lim i)
  apply le_of_tendsto' ls
  intro k
  exact (sum_idx k m g (fun i => idx k a b (u i)) (fun i j h => idx_mono hab k (hu h))
    (fun i => idx_le hab (hm i).2 k)).trans (le_iSup (fun k => V k a b g) k)

/-- geo.integral.crofton.proof, step 2, the two bounds for `n_k`. -/
lemma bounds (k : ℕ) {a b : ℝ} {g : ℝ → ℝ} (hab : a < b) (hc : ContinuousOn g (Icc a b))
    (J : Set ℝ) (hj : J = Ico a b ∨ J = Icc a b) :
    Measurable (count g k a b J) ∧ V k a b g ≤ (∫⁻ p, count g k a b J p) ∧
    (∫⁻ p, count g k a b J p) ≤ eVariationOn g J := by
  induction k generalizing a b J with
  | zero =>
    have sub : J ⊆ Icc a b := by rcases hj with rfl|rfl; exact Ico_subset_Icc_self; exact Subset.rfl
    have ins : Ioo a b ⊆ J := by rcases hj with rfl|rfl; exact Ioo_subset_Ico_self; exact Ioo_subset_Icc_self
    have conn : IsPreconnected J := by rcases hj with rfl|rfl; exact isPreconnected_Ico; exact isPreconnected_Icc
    have meas := (conn.image g (hc.mono sub)).measurableSet
    have eq : count g 0 a b J = (g '' J).indicator 1 := by
      funext p
      have e : {x ∈ J | g x = p}.Nonempty ↔ p ∈ g '' J := Iff.rfl
      by_cases h : p ∈ g '' J <;> simp [count,cells,e,h,indicator]
    rw [eq,lintegral_indicator_one meas,V_zero]
    refine ⟨measurable_const.indicator meas,?_,?_⟩
    · rw [edist_dist,Real.dist_eq]
      rcases le_total (g a) (g b) with h|h
      · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h),← volume_Ioo]
        exact measure_mono ((intermediate_value_Ioo hab.le hc).trans (image_mono ins))
      rw [abs_of_nonneg (sub_nonneg.mpr h),← volume_Ioo]
      exact measure_mono ((intermediate_value_Ioo' hab.le hc).trans (image_mono ins))
    · apply (Real.volume_le_diam _).trans
      apply Metric.ediam_le
      rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
      exact eVariationOn.edist_le g hx hy
  | succ n ih =>
    let m := (a+b)/2
    have l : a < m := by unfold m; linarith
    have r : m < b := by unfold m; linarith
    have jl : J ∩ Iio m = Ico a m := by rcases hj with rfl|rfl <;> ext <;> simp <;> grind
    have jr : J ∩ Ici m = Ico m b ∨ J ∩ Ici m = Icc m b := by
      rcases hj with rfl|rfl
      · left; ext; simp; grind
      right; ext; simp; grind
    obtain ⟨ml,ul,dl⟩ := ih l (hc.mono (Icc_subset_Icc le_rfl r.le)) _ (Or.inl jl)
    obtain ⟨mr,ur,dr⟩ := ih r (hc.mono (Icc_subset_Icc l.le le_rfl)) _ jr
    have eq : count g (n+1) a b J = fun p => count g n a m (J ∩ Iio m) p +
        count g n m b (J ∩ Ici m) p := by
      funext p
      unfold count
      rw [cells,ENat.toENNReal_add]
      congr 3 <;> ext <;> simp [m] <;> grind
    rw [eq,lintegral_add_left ml,V_succ]
    refine ⟨ml.add mr,add_le_add ul ur,(add_le_add dl dr).trans ?_⟩
    apply (eVariationOn.add_le_union g ?_).trans
    · apply eVariationOn.mono
      rintro x (h|h) <;> exact h.1
    · intro x hx y hy
      exact (le_of_lt hx.2).trans hy.2

/-- geo.integral.crofton.proof, step 2: the integral of the number of solutions is the variation. -/
theorem banach {a b : ℝ} {g : ℝ → ℝ} (hab : a < b) (hc : ContinuousOn g (Icc a b)) :
    (∫⁻ p, Curves.Crofton.multiplicity g a b p) = eVariationOn g (Icc a b) := by
  let f := fun n => count g n a b (Icc a b)
  have he : Curves.Crofton.multiplicity g a b = fun p => ⨆ n, f n p := by
    funext p
    unfold Curves.Crofton.multiplicity
    rw [← recover hab {x ∈ Icc a b | g x = p} (fun x hx => hx.1), ENat.toENNReal_iSup]
    rfl
  have B (n) := bounds n hab hc (Icc a b) (Or.inr rfl)
  have hm : Monotone f := fun _ _ h _ => ENat.toENNReal_mono (refinement _ _ _ h)
  rw [he,lintegral_iSup (fun n => (B n).1) hm]
  apply le_antisymm (iSup_le fun n => (B n).2.2)
  rw [← iSup_V hab g hc]
  exact iSup_mono fun n => (B n).2.1

/-! ### Composition, periods, and coordinates in the plane -/

lemma mcomp {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {f : β → γ} {g : α → β} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x => f (g x) := hf.comp hg

/-- The integral of a periodic function over a period does not depend on the period. -/
lemma period {T : ℝ} (hT : 0 < T) {G : ℝ → ℝ≥0∞} (hf : Function.Periodic G T) (t s : ℝ) :
    (∫⁻ x in Ioc t (t+T), G x) = ∫⁻ x in Ioc s (s+T), G x := by
  have : VAddInvariantMeasure (AddSubgroup.zmultiples T) ℝ volume :=
    ⟨fun c s _ => measure_preimage_add _ _ _⟩
  apply IsAddFundamentalDomain.setLIntegral_eq (G := AddSubgroup.zmultiples T)
  exacts [isAddFundamentalDomain_Ioc hT t, isAddFundamentalDomain_Ioc hT s, hf.map_vadd_zmultiples]

open Lines

/-- The plane as pairs of numbers, with the area. -/
lemma mp_pair : MeasurePreserving (fun q : ℝ × ℝ => (!₂[q.1,q.2] : Plane)) volume volume := by
  have h1 := (volume_preserving_finTwoArrow ℝ).symm
  have h2 := PiLp.volume_preserving_toLp (Fin 2)
  exact h2.comp h1

/-- The point with the coordinates `p` along `u θ` and `t` along `u (θ+π/2)`. -/
def chart (θ p t : ℝ) : Plane := p • u θ + t • u (θ+π/2)

lemma chart_eq (θ p t : ℝ) : chart θ p t = rot θ !₂[p,t] := by
  apply plane_ext <;> simp [chart,cos_add_pi_div_two,sin_add_pi_div_two] <;> ring

lemma mp_chart (θ : ℝ) : MeasurePreserving (fun q : ℝ × ℝ => chart θ q.1 q.2) volume volume := by
  simp_rw [chart_eq]
  exact (rot θ).measurePreserving.comp mp_pair

lemma continuous_chart : Continuous fun q : ℝ × ℝ × ℝ => chart q.1 q.2.1 q.2.2 := by
  have := continuous_u
  unfold chart; fun_prop

lemma inner_chart (θ p t : ℝ) : ⟪chart θ p t,u θ⟫ = p := by
  have h := sin_sq_add_cos_sq θ
  rw [inner_u]
  simp [chart,cos_add_pi_div_two,sin_add_pi_div_two]
  linear_combination p*h

lemma inner_chart' (θ p t : ℝ) : ⟪chart θ p t,u (θ+π/2)⟫ = t := by
  have h := sin_sq_add_cos_sq θ
  rw [inner_u]
  simp [chart,cos_add_pi_div_two,sin_add_pi_div_two]
  linear_combination t*h

lemma chart_add (θ p t r : ℝ) : chart θ p t + r • u (θ+π/2) = chart θ p (t+r) := by
  unfold chart; module

/-- Fubini in coordinates along `u θ` and orthogonal to it. -/
lemma lintegral_chart (θ : ℝ) {f : Plane → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x = ∫⁻ p, ∫⁻ t, f (chart θ p t) := by
  rw [← (mp_chart θ).lintegral_comp hf,Measure.volume_eq_prod,
    lintegral_prod _ (mcomp hf (mp_chart θ).measurable).aemeasurable]

/-- Polar coordinates in the plane. The function has to be measurable in these coordinates. -/
lemma lintegral_polar {g : Plane → ℝ≥0∞} {G : ℝ → ℝ → ℝ≥0∞}
    (hG : Measurable fun q : ℝ × ℝ => G q.1 q.2) (hp : ∀ φ r, G (φ+2*π) r = G φ r)
    (h : ∀ φ r, 0 < r → g (r • u φ) = G φ r) :
    ∫⁻ z, g z = ∫⁻ φ in Ico 0 (2*π), ∫⁻ r in Ioi 0, ENNReal.ofReal r * G φ r := by
  have hm : Measurable fun q : ℝ × ℝ => ENNReal.ofReal q.2 * G q.1 q.2 :=
    (by fun_prop : Measurable fun q : ℝ × ℝ => ENNReal.ofReal q.2).mul hG
  have hsw : Measurable fun q : ℝ × ℝ => ENNReal.ofReal q.1 * G q.2 q.1 := mcomp hm measurable_swap
  have hemb : MeasurableEmbedding (fun q : ℝ × ℝ => (!₂[q.1,q.2] : Plane)) :=
    ((MeasurableEquiv.finTwoArrow (α := ℝ)).symm.trans
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))).measurableEmbedding
  rw [← mp_pair.lintegral_comp_emb hemb,← lintegral_comp_polarCoord_symm]
  have e1 : ∫⁻ q in polarCoord.target, ENNReal.ofReal q.1 •
      g (!₂[(polarCoord.symm q).1,(polarCoord.symm q).2] : Plane) =
      ∫⁻ q in polarCoord.target, ENNReal.ofReal q.1 * G q.2 q.1 := by
    apply setLIntegral_congr_fun polarCoord.open_target.measurableSet
    intro q hq
    have hq1 : 0 < q.1 := hq.1
    simp only [smul_eq_mul,polarCoord_symm_apply]
    rw [← h _ _ hq1]
    congr 2
    apply plane_ext <;> simp
  rw [e1,polarCoord_target,Measure.volume_eq_prod,← Measure.prod_restrict,
    lintegral_prod_symm _ hsw.aemeasurable]
  have hper : Function.Periodic (fun φ => ∫⁻ r in Ioi 0, ENNReal.ofReal r * G φ r) (2*π) :=
    fun φ => by simp only [hp]
  have h2 : 0 < 2*π := by positivity
  have := period h2 hper (-π) 0
  rw [zero_add,show -π+2*π = π by ring] at this
  rw [setLIntegral_congr Ioo_ae_eq_Ioc,this,setLIntegral_congr Ico_ae_eq_Ioc]

/-! ### The length of a chord -/

/-- `σ(ℓ)`: the length of `K ∩ ℓ`. -/
def σ (K : Set Plane) (l : Line) : ℝ≥0∞ := μH[1] (K ∩ l.1)

/-- The places on the line `ℓ_{θ,p}` that belong to `K`. -/
def slice (K : Set Plane) (θ p : ℝ) : Set ℝ := {t | chart θ p t ∈ K}

lemma isometry_chart (θ p : ℝ) : Isometry (chart θ p) := by
  apply Isometry.of_dist_eq
  intro s t
  rw [dist_eq_norm]
  unfold chart
  rw [add_sub_add_left_eq_sub,← sub_smul,norm_smul,norm_u,mul_one]; rfl

lemma σ_mk (K : Set Plane) (θ p : ℝ) : σ K (mk θ p) = volume (slice K θ p) := by
  have e : K ∩ (mk θ p).1 = chart θ p '' slice K θ p := by
    change K ∩ lineSet θ p = _
    rw [lineSet_eq_range]
    ext x; constructor
    · rintro ⟨h,t,rfl⟩; exact ⟨t,h,rfl⟩
    · rintro ⟨t,h,rfl⟩; exact ⟨h,t,rfl⟩
  rw [σ,e,(isometry_chart θ p).hausdorffMeasure_image (Or.inl zero_le_one),hausdorffMeasure_real]

lemma measurable_σ {K : Set Plane} (hK : MeasurableSet K) : Measurable (σ K) := by
  intro S hS
  rw [measurableSet_iff]
  have hm : Measurable fun q : ℝ × ℝ => σ K (mk q.1 q.2) := by
    simp_rw [σ_mk]
    have hs : MeasurableSet {q : (ℝ × ℝ) × ℝ | chart q.1.1 q.1.2 q.2 ∈ K} :=
      (mcomp continuous_chart.measurable (by fun_prop :
        Measurable fun q : (ℝ × ℝ) × ℝ => (q.1.1,q.1.2,q.2))) hK
    exact measurable_measure_prodMk_left hs
  exact (measurable_fst measurableSet_Ico).inter (hm hS)

/-- Parallel chords fill the area. -/
lemma lintegral_slice {K : Set Plane} (hK : MeasurableSet K) (θ : ℝ) :
    ∫⁻ p, σ K (mk θ p) = volume K := by
  rw [← lintegral_indicator_one hK,lintegral_chart θ (measurable_one.indicator hK)]
  apply lintegral_congr
  intro p
  have hs : MeasurableSet (slice K θ p) := (isometry_chart θ p).continuous.measurable hK
  rw [σ_mk,← lintegral_indicator_one hs]
  rfl

end
end Arche.Lessons.IntegralGeometry.SharedB
