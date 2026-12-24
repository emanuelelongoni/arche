import Arche.Lessons.HardySpaces.Poisson

/-! # Blaschke products: steps 1 and 2 of `ana.hardy.blaschke.proof` -/

open MeasureTheory Filter Topology Set Metric Complex ComplexConjugate
open scoped ENNReal NNReal Real

namespace Arche.Lessons.HardySpaces.BlaschkeProduct
noncomputable section
open Series Kernel Approach Zeros

/-- The factor `b_a`. -/
def b (a z : ℂ) : ℂ := if a = 0 then z else (‖a‖ : ℂ) / a * ((a - z) / (1 - conj a * z))

variable {ι : Type*} {a : ι → ℂ}

/-- The product `∏ b_{a_k}`. -/
def B (a : ι → ℂ) (z : ℂ) : ℂ := ∏' i, b (a i) z

lemma den_ne {a z : ℂ} (ha : a ∈ D) (hz : ‖z‖ ≤ 1) : 1 - conj a * z ≠ 0 := by
  intro h
  have := congrArg norm (sub_eq_zero.mp h)
  rw [norm_one, norm_mul, RCLike.norm_conj] at this
  nlinarith [mem_D.mp ha, norm_nonneg a, norm_nonneg z]

lemma norm_b {a : ℂ} (z : ℂ) (h : a ≠ 0) : ‖b a z‖ = ‖z - a‖ / ‖1 - conj a * z‖ := by
  rw [b, ite_eq_right h, norm_mul, norm_div, norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr h),
    one_mul, norm_div, norm_sub_rev]

lemma b_le {a z : ℂ} (ha : a ∈ D) (hz : ‖z‖ ≤ 1) : ‖b a z‖ ≤ 1 := by
  by_cases h : a = 0
  · simpa [b, h] using hz
  rw [norm_b z h, div_le_one (norm_pos_iff.mpr (den_ne ha hz))]
  simpa using Means.factor_le (a := a) (z := z) one_pos (mem_D.mp ha).le hz

lemma b_circ (a : ℂ) (ha : a ∈ D) {z : ℂ} (hz : ‖z‖ = 1) : ‖b a z‖ = 1 := by
  by_cases h : a = 0
  · simpa [b, h] using hz
  rw [norm_b z h, div_eq_one_iff_eq (norm_ne_zero_iff.mpr (den_ne ha hz.le))]
  simpa using Means.factor_eq (a := a) (z := z) one_pos hz

lemma b_cont {a : ℂ} (ha : a ∈ D) : ContinuousOn (b a) (closedBall 0 1) := by
  by_cases h : a = 0
  · have : b a = id := by ext z; simp [b, h]
    rw [this]; exact continuousOn_id
  · have : b a = fun z => (‖a‖ : ℂ) / a * ((a - z) / (1 - conj a * z)) := by ext z; simp [b, h]
    rw [this]
    have h1 : Continuous fun z : ℂ => a - z := continuous_const.sub continuous_id
    have h2 : Continuous fun z : ℂ => 1 - conj a * z :=
      continuous_const.sub (continuous_const.mul continuous_id)
    exact continuousOn_const.mul (h1.continuousOn.div h2.continuousOn
      fun z hz => den_ne ha (by simpa using hz))

lemma den_diff (a : ℂ) : Differentiable ℂ fun z : ℂ => 1 - conj a * z :=
  (differentiable_const _).sub (differentiable_id.const_mul _)

lemma b_diff {a : ℂ} (ha : a ∈ D) : DifferentiableOn ℂ (b a) D := by
  by_cases h : a = 0
  · have : b a = id := by ext z; simp [b, h]
    rw [this]; exact differentiableOn_id
  · have : b a = fun z => (‖a‖ : ℂ) / a * ((a - z) / (1 - conj a * z)) := by ext z; simp [b, h]
    rw [this]
    have h1 : Differentiable ℂ fun z : ℂ => a - z := (differentiable_const _).sub differentiable_id
    exact (h1.differentiableOn.div (den_diff a).differentiableOn
      fun z hz => den_ne ha (mem_D.mp hz).le).const_mul _

/-- `b_a` is a unit times `z - a`. -/
lemma b_split {a : ℂ} (ha : a ∈ D) : ∃ u : ℂ → ℂ, DifferentiableOn ℂ u D ∧ (∀ z ∈ D, u z ≠ 0) ∧
    ∀ z, b a z = (z - a) * u z := by
  by_cases h : a = 0
  · exact ⟨fun _ => 1, by fun_prop, by simp, fun z => by simp [b, h]⟩
  · refine ⟨fun z => -((‖a‖ : ℂ) / a) / (1 - conj a * z), ?_, fun z hz => ?_, fun z => ?_⟩
    · generalize -((‖a‖ : ℂ) / a) = c
      have h1 : DifferentiableOn ℂ (fun _ : ℂ => c) D := differentiableOn_const _
      exact h1.div (den_diff a).differentiableOn fun z hz => den_ne ha (mem_D.mp hz).le
    · refine div_ne_zero (neg_ne_zero.mpr (div_ne_zero ?_ h)) (den_ne ha (mem_D.mp hz).le)
      exact_mod_cast norm_ne_zero_iff.mpr h
    · simp only [b, h, ite_false]; ring

lemma b_order {a z : ℂ} (ha : a ∈ D) (hz : z ∈ D) :
    analyticOrderAt (b a) z = if a = z then 1 else 0 := by
  obtain ⟨u, du, un, eq⟩ := b_split ha
  rw [show b a = (fun w => w - a) * u from funext eq, analyticOrderAt_mul (by fun_prop)
    (anal du z hz), order_linear, (anal du z hz).analyticOrderAt_eq_zero.mpr (un z hz), add_zero]

/-- `|1 - b_a(z)| ≤ 2/(1-r) (1 - |a|)`. -/
lemma b_near {a z : ℂ} (ha : a ∈ D) {r : ℝ} (hr : r < 1) (hz : ‖z‖ ≤ r) (h : a ≠ 0) :
    ‖b a z - 1‖ ≤ 2 / (1 - r) * (1 - ‖a‖) := by
  have a1 := mem_D.mp ha
  have d := den_ne ha (hz.trans hr.le)
  have sq : (‖a‖ : ℂ) ^ 2 = conj a * a := (conj_mul' a).symm
  have e : b a z - 1 = -((1 - ‖a‖) * ((a + ‖a‖ * z) / (a * (1 - conj a * z)))) := by
    rw [b, ite_eq_right h]
    generalize conj a = w at d sq
    generalize hq : 1 - w * z = q at d
    field_simp
    linear_combination -z * sq + a * hq
  have n1 : ‖a + ‖a‖ * z‖ ≤ 2 * ‖a‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_real, norm_norm]
    nlinarith [norm_nonneg a]
  have n2 : 1 - r ≤ ‖1 - conj a * z‖ := by
    have := norm_sub_norm_le 1 (conj a * z)
    rw [norm_one, norm_mul, RCLike.norm_conj] at this
    nlinarith [norm_nonneg a, norm_nonneg z]
  have pa := norm_pos_iff.mpr h
  have r1 : 0 < 1 - r := by linarith
  have : ‖(1 : ℂ) - ‖a‖‖ = 1 - ‖a‖ := by
    rw [show (1 : ℂ) - ‖a‖ = ((1 - ‖a‖ : ℝ) : ℂ) by push_cast; rfl, norm_real,
      Real.norm_of_nonneg (by linarith)]
  rw [e, norm_neg, norm_mul, this, norm_div, norm_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (by linarith)
  calc ‖a + ‖a‖ * z‖ / (‖a‖ * ‖1 - conj a * z‖) ≤ 2 * ‖a‖ / (‖a‖ * (1 - r)) := by gcongr
    _ = 2 / (1 - r) := by field_simp

lemma b_near' {a z : ℂ} (ha : a ∈ D) {r : ℝ} (hr : r < 1) (hz : ‖z‖ ≤ r) :
    ‖b a z - 1‖ ≤ 2 / (1 - r) * (1 - ‖a‖) := by
  by_cases h : a = 0
  · subst h
    have r1 : 0 < 1 - r := by linarith
    have r0 := (norm_nonneg z).trans hz
    simp only [b, ite_true, norm_zero, sub_zero, mul_one]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, le_div_iff₀ r1]
    nlinarith
  · exact b_near ha hr hz h

/-- The sequence without the finite set `s`. -/
def rest (a : ι → ℂ) (s : Finset ι) : ((s : Set ι)ᶜ : Set ι) → ℂ := fun i => a i

lemma rest_sum (hs : Summable fun i => 1 - ‖a i‖) (s : Finset ι) :
    Summable fun i => 1 - ‖rest a s i‖ := hs.subtype _

section product
variable (ha : ∀ i, a i ∈ D) (hs : Summable fun i => 1 - ‖a i‖)
include ha hs

lemma converge {r : ℝ} (hr : r < 1) :
    HasProdUniformlyOn (fun i z => b (a i) z) (B a) (closedBall 0 r) := by
  have := Summable.hasProdUniformlyOn_one_add (f := fun i z => b (a i) z - 1)
    (isCompact_closedBall (0 : ℂ) r) (hs.mul_left (2 / (1 - r)))
    (Eventually.of_forall fun i z hz => b_near' (ha i) hr (by simpa using hz))
    (fun i => ((b_cont (ha i)).mono (closedBall_subset_closedBall hr.le)).sub continuousOn_const)
  simp only [add_sub_cancel] at this
  exact this

lemma has {z : ℂ} (hz : z ∈ D) : HasProd (fun i => b (a i) z) (B a z) :=
  (converge ha hs (mem_D.mp hz)).hasProd (by simp)

lemma B_le {z : ℂ} (hz : z ∈ D) : ‖B a z‖ ≤ 1 := by
  refine le_of_tendsto (has ha hs hz).norm (Eventually.of_forall fun s => ?_)
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => b_le (ha i) (mem_D.mp hz).le

lemma B_diff : DifferentiableOn ℂ (B a) D := by
  intro z hz
  obtain ⟨r, hr, r1⟩ := exists_between (mem_D.mp hz)
  have T := (hasProdUniformlyOn_iff_tendstoUniformlyOn.mp (converge ha hs r1)).mono
    (ball_subset_closedBall)
  have := T.tendstoLocallyUniformlyOn.differentiableOn (Eventually.of_forall fun s =>
    (DifferentiableOn.fun_finsetProd fun i _ => (b_diff (ha i)).mono (ball_subset_ball r1.le))) isOpen_ball
  exact (this.differentiableAt (isOpen_ball.mem_nhds (by simpa using hr))).differentiableWithinAt

/-- The product without finitely many factors. -/
lemma split (s : Finset ι) {z : ℂ} (hz : z ∈ D) :
    B a z = (∏ i ∈ s, b (a i) z) * B (rest a s) z := by
  have h2 := has (a := rest a s) (fun i => ha i)
    (rest_sum hs s) hz
  have h1 : HasProd (fun i : (s : Set ι) => b (a i) z) (∏ i ∈ s, b (a i) z) :=
    Finset.hasProd s (fun i => b (a i) z)
  exact (has ha hs hz).unique (h1.mul_compl h2)

/-- `|B(z) - 1| ≤ exp(2/(1-r) ∑ (1-|a_k|)) - 1`. -/
lemma B_near {r : ℝ} (hr : r < 1) {z : ℂ} (hz : ‖z‖ ≤ r) :
    ‖B a z - 1‖ ≤ Real.exp (2 / (1 - r) * ∑' i, (1 - ‖a i‖)) - 1 := by
  have zD : z ∈ D := mem_D.mpr (hz.trans_lt hr)
  refine le_of_tendsto ((has ha hs zD).sub_const 1).norm (Eventually.of_forall fun s => ?_)
  have := s.norm_prod_one_add_sub_one_le fun i => b (a i) z - 1
  simp only [add_sub_cancel] at this
  refine this.trans ?_
  gcongr
  rw [← tsum_mul_left]
  calc ∑ i ∈ s, ‖b (a i) z - 1‖ ≤ ∑ i ∈ s, 2 / (1 - r) * (1 - ‖a i‖) :=
        Finset.sum_le_sum fun i _ => b_near' (ha i) hr hz
    _ ≤ _ := (hs.mul_left _).sum_le_tsum s fun i _ =>
        mul_nonneg (div_nonneg zero_le_two (by linarith)) (by linarith [mem_D.mp (ha i)])

/-- The remaining products tend to `1`, uniformly on smaller discs. -/
lemma tail {r : ℝ} (hr : r < 1) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ s : Finset ι in atTop, ∀ z, ‖z‖ ≤ r →
      ‖B (rest a s) z - 1‖ ≤ ε := by
  have T := tendsto_tsum_compl_atTop_zero fun i => 1 - ‖a i‖
  have T2 : Tendsto (fun s : Finset ι => Real.exp (2 / (1 - r) *
      ∑' i : { i // i ∉ s }, (1 - ‖a i‖)) - 1) atTop (𝓝 0) := by
    have c : Continuous fun x : ℝ => Real.exp (2 / (1 - r) * x) - 1 := by fun_prop
    have := (c.tendsto 0).comp T
    simpa [Function.comp_def] using this
  filter_upwards [T2.eventually (gt_mem_nhds he)] with s small z hz
  exact (B_near (a := rest a s) (fun i => ha i) (rest_sum hs s) hr hz).trans
    small.le

lemma B_ne {z : ℂ} (hz : z ∈ D) (h : ∀ i, a i ≠ z) : B a z ≠ 0 := by
  have := tprod_one_add_ne_zero_of_summable (f := fun i => b (a i) z - 1) (fun i => ?_)
    ((hs.mul_left (2 / (1 - ‖z‖))).of_nonneg_of_le (fun _ => norm_nonneg _) fun i =>
      b_near' (ha i) (mem_D.mp hz) le_rfl)
  · simp only [add_sub_cancel] at this
    exact this
  · obtain ⟨u, -, un, eq⟩ := b_split (ha i)
    rw [add_sub_cancel, eq]
    exact mul_ne_zero (sub_ne_zero.mpr (h i).symm) (un z hz)

omit ha in
lemma finite_fib {z : ℂ} (hz : z ∈ D) : {i | a i = z}.Finite := by
  have := hs.tendsto_cofinite_zero.eventually (gt_mem_nhds (sub_pos.mpr (mem_D.mp hz)))
  refine (Filter.eventually_cofinite.mp this).subset fun i hi => ?_
  rw [mem_ofPred_eq] at hi
  simp [hi]

/-- The zeros of the product and their orders. -/
lemma B_order {z : ℂ} (hz : z ∈ D) : analyticOrderAt (B a) z = {i | a i = z}.encard := by
  classical
  have fin := finite_fib hs hz
  let s := fin.toFinset
  let C := B (rest a s)
  have hC : DifferentiableOn ℂ C D := B_diff (fun i => ha i) (rest_sum hs s)
  have Cn : C z ≠ 0 := B_ne (a := rest a s) (fun i => ha i) (rest_sum hs s) hz fun i hi => i.2 (by simpa [s, rest] using hi)
  have eq : B a =ᶠ[𝓝 z] (fun z => ∏ i ∈ s, b (a i) z) * C :=
    Filter.eventually_of_mem (openD.mem_nhds hz) fun w hw => split ha hs s hw
  have P : ∀ t : Finset ι, (∀ i ∈ t, a i = z) →
      analyticOrderAt (fun z => ∏ i ∈ t, b (a i) z) z = t.card := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; simp
    | insert i t hi ih =>
      intro h
      have e : (fun z => ∏ i ∈ insert i t, b (a i) z) = b (a i) * fun z => ∏ i ∈ t, b (a i) z := by
        ext w; simp [Finset.prod_insert hi]
      rw [e, analyticOrderAt_mul (anal (b_diff (ha i)) z hz) (anal
        (DifferentiableOn.fun_finsetProd fun i _ => b_diff (ha i)) z hz),
        ih fun j hj => h j (Finset.mem_insert_of_mem hj), b_order (ha i) hz,
        ite_eq_left (h i (Finset.mem_insert_self _ _)), Finset.card_insert_of_notMem hi]
      push_cast; ring
  rw [analyticOrderAt_congr eq, analyticOrderAt_mul (anal
    (DifferentiableOn.fun_finsetProd fun i _ => b_diff (ha i)) z hz) (anal hC z hz),
    P s (fun i hi => by simpa [s, rest] using hi), (anal hC z hz).analyticOrderAt_eq_zero.mpr Cn, add_zero,
    fin.encard_eq_coe_toFinset_card]

end product

/-! ### Bounded functions -/

/-- `H^q ⊆ H^p` for `p ≤ q`. -/
lemma hnorm_mono {p q : ℝ≥0∞} (h : p ≤ q) {f : ℂ → ℂ} :
    hnorm p f ≤ hnorm q f :=
  iSup₂_mono fun _ _ => eLpNorm_le_eLpNorm_of_exponent_le h

lemma memH_mono {p q : ℝ≥0∞} (h : p ≤ q) {f : ℂ → ℂ} (hf : MemH q f) : MemH p f :=
  ⟨hf.1, (hnorm_mono h).trans_lt hf.2⟩

lemma hnorm_top_le {f : ℂ → ℂ} (hf : ContinuousOn f D) {c : ℝ} (h : ∀ z ∈ D, ‖f z‖ ≤ c) :
    hnorm ∞ f ≤ ENNReal.ofReal c := by
  rw [hnorm_top hf]
  refine iSup₂_le fun z hz => ?_
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (h z hz)

lemma memH_bdd {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f D) {c : ℝ} (h : ∀ z ∈ D, ‖f z‖ ≤ c)
    (p : ℝ≥0∞) : MemH p f :=
  memH_mono le_top ⟨hf, (hnorm_top_le hf.continuousOn h).trans_lt ENNReal.ofReal_lt_top⟩

lemma tcs {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f D) :
    ∀ z ∈ D, HasSum (fun n => tc f n * z ^ n) (f z) := fun _ hz => tc_sum hf hz

/-- The boundary function of a function in `H²`. -/
lemma bdry2 {f : ℂ → ℂ} (hf : MemH 2 f) : ∃ g : Circle → ℂ, MemLp g 2 m ∧ (∀ z ∈ D, f z = PI g z) ∧
    IsBdry f g := by
  obtain ⟨g, hg, eq, -, -, bd, -⟩ := Poisson.square hf (tcs hf.1)
  exact ⟨g, hg, eq, bd⟩

lemma P_zero (ζ : Circle) : P 0 ζ = 1 := by simp [P]

/-- Step 2: the radial limits of a Blaschke product have absolute value `1`. -/
lemma unimodular (ha : ∀ i, a i ∈ D) (hs : Summable fun i => 1 - ‖a i‖) :
    ∀ᵐ ζ ∂m, ∃ w, ‖w‖ = 1 ∧ Rad (B a) ζ w := by
  have H := memH_bdd (B_diff ha hs) (fun z hz => B_le ha hs hz) 2
  obtain ⟨g, hg, eq, bd⟩ := bdry2 H
  have ig := hg.integrable one_le_two
  have near : ∀ᶠ r in 𝓝[<] (1 : ℝ), r ∈ Ico (0 : ℝ) 1 := Ico_mem_nhdsLT zero_lt_one
  have g1 : ∀ᵐ ζ ∂m, ‖g ζ‖ ≤ 1 := by
    filter_upwards [bd] with ζ hζ
    exact le_of_tendsto hζ.norm (near.mono fun r hr => B_le ha hs (rcirc hr ζ))
  have low : 1 ≤ ∫ ζ, ‖g ζ‖ ∂m := by
    refine le_of_forall_pos_le_add fun ε he => ?_
    obtain ⟨s, hs'⟩ := (tail ha hs zero_lt_one he).exists
    let C := B (rest a s)
    have hC : DifferentiableOn ℂ C D := B_diff (fun i => ha i) (rest_sum hs s)
    obtain ⟨k, hk, ek, bk⟩ := bdry2 (memH_bdd hC
      (fun z hz => B_le (a := rest a s) (fun i => ha i) (rest_sum hs s) hz) 2)
    have same : ∀ᵐ ζ ∂m, ‖k ζ‖ = ‖g ζ‖ := by
      filter_upwards [bd, bk] with ζ h1 h2
      have h3 : Tendsto (fun r : ℝ => ∏ i ∈ s, b (a i) (r * ζ)) (𝓝[<] 1)
          (𝓝 (∏ i ∈ s, b (a i) ζ)) := by
        refine tendsto_finsetProd s fun i _ => ?_
        have c := (b_cont (ha i)) (ζ : ℂ) (by simp)
        refine c.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, near.mono fun r hr => ?_⟩)
        · have : Continuous fun r : ℝ => (r : ℂ) * ζ := by fun_prop
          simpa using (this.tendsto 1).mono_left nhdsWithin_le_nhds
        · exact ball_subset_closedBall (rcirc hr ζ)
      have h4 := tendsto_nhds_unique h1 ((h3.mul h2).congr' (near.mono fun r hr =>
        (split ha hs s (rcirc hr ζ)).symm))
      rw [h4, norm_mul, norm_prod, Finset.prod_eq_one fun i _ => b_circ _ (ha i) (by simp), one_mul]
    have v : C 0 = ∫ ζ, k ζ ∂m := by
      rw [ek 0 (by simp [D]), PI]; simp [P_zero]
    have := hs' 0 (by simp)
    calc 1 ≤ ‖C 0‖ + ε := by
          have := norm_sub_norm_le 1 (C 0)
          rw [norm_one, norm_sub_rev] at this
          linarith [hs' 0 (by simp)]
      _ ≤ ∫ ζ, ‖g ζ‖ ∂m + ε := by
          rw [v, ← integral_congr_ae same]
          gcongr
          exact norm_integral_le_integral_norm _
  have z : ∫ ζ, (1 - ‖g ζ‖) ∂m = 0 := by
    apply le_antisymm
    · rw [integral_sub (integrable_const _) ig.norm]; simpa using low
    · exact integral_nonneg_of_ae (g1.mono fun ζ h => sub_nonneg.mpr h)
  have := (integral_eq_zero_iff_of_nonneg_ae (g1.mono fun ζ h => sub_nonneg.mpr h)
    ((integrable_const _).sub ig.norm)).mp z
  filter_upwards [this, bd] with ζ h1 h2
  exact ⟨g ζ, by simpa using (sub_eq_zero.mp h1).symm, h2⟩

end
end Arche.Lessons.HardySpaces.BlaschkeProduct
