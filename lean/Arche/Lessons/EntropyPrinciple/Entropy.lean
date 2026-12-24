import Arche.Lessons.Ergodic.Entropy
import Arche.Lessons.Inequalities.Convex

/-! Entropy of finite observations with natural logarithms, for top.dynamics.variational-principle.
Observations `Obs`, their distribution `p`, the information `info` and the names `block T f n`
are those of the certificate of ana.ergodic.entropy, which divides by `log 2`. -/

open Filter Topology MeasureTheory Finset Real
open scoped Classical ENNReal Pointwise
noncomputable section
namespace Arche.Lessons.EntropyPrinciple.Entropy
open Arche.Lessons.Ergodic.Entropy

variable {X S R : Type*} [MeasurableSpace X] {μ : Measure X}
  {T : X → X} [Fintype S] [Fintype R] {f : X → S} {g : X → R}

/-- The entropy `H_μ(ξ)` of an observation, with natural logarithms. -/
def h (μ : Measure X) (f : X → S) := ∫ x, info μ f x ∂μ
/-- `h_μ(T,ξ)`, the infimum (and by `hlimit` the limit) of the entropy of the name per step. -/
def hrate (μ : Measure X) (T : X → X) (f : X → S) :=
  sInf ((fun n : ℕ => h μ (block T f n) / n) '' Set.Ici 1)
/-- `h_μ(T)`, the supremum over all finite observations. -/
def hmu (μ : Measure X) (T : X → X) : ℝ≥0∞ :=
  ⨆ (Y : Type) (_ : Fintype Y) (f : X → Y) (_ : Obs f), ENNReal.ofReal (hrate μ T f)

lemma l2 : 0 < log 2 := log_pos (by norm_num)

omit [Fintype S] in
lemma h_eq (μ : Measure X) (f : X → S) : h μ f = H μ f * log 2 :=
  (div_mul_cancel₀ _ l2.ne').symm

omit [Fintype S] in
lemma hrate_eq (μ : Measure X) (T : X → X) (f : X → S) : hrate μ T f = log 2 * rate μ T f := by
  have e : (fun n : ℕ => h μ (block T f n) / n) '' Set.Ici 1 =
      log 2 • ((fun n : ℕ => H μ (block T f n) / n) '' Set.Ici 1) := by
    rw [← Set.image_smul, Set.image_image]
    refine Set.image_congr fun n _ => ?_
    rw [h_eq, smul_eq_mul]; ring
  rw [hrate, e, Real.sInf_smul_of_nonneg l2.le]; rfl

/-- The natural entropy is the entropy of ana.ergodic.entropy in the other unit. -/
theorem hmu_eq (μ : Measure X) (T : X → X) : hmu μ T = ENNReal.ofReal (log 2) * entropy μ T := by
  simp only [hmu, entropy, ENNReal.mul_iSup, hrate_eq, ENNReal.ofReal_mul l2.le]

section Prob
variable [IsProbabilityMeasure μ]

lemma hlimit (ht : MeasurePreserving T μ μ) (hf : Obs f) :
    Tendsto (fun n : ℕ => h μ (block T f n) / n) atTop (𝓝 (hrate μ T f)) := by
  rw [hrate_eq]
  refine ((entropyLimit ht hf).const_mul (log 2)).congr fun n => ?_
  rw [h_eq]; ring

omit [Fintype S] in
lemma h_nonneg (f : X → S) : 0 ≤ h μ f :=
  integral_nonneg fun _ => neg_nonneg.mpr (log_nonpos measureReal_nonneg measureReal_le_one)

lemma h_sum (hf : Obs f) : h μ f = ∑ s, negMulLog (p μ f s) := by
  rw [h_eq, form f hf, div_mul_cancel₀ _ l2.ne']

lemma h_refine (hf : Obs f) (hg : Obs g) (r : ∀ x y, f x = f y → g x = g y) : h μ g ≤ h μ f := by
  rw [h_eq, h_eq]; exact mul_le_mul_of_nonneg_right (refineH hf hg r) l2.le

lemma h_joint (hf : Obs f) (hg : Obs g) : h μ (fun x => (f x,g x)) ≤ h μ f + h μ g := by
  rw [h_eq, h_eq, h_eq, ← add_mul]; exact mul_le_mul_of_nonneg_right (joint hf hg) l2.le

/-- An observation with values in a finite set `V` has entropy at most `ln |V|`. -/
lemma h_card (hf : Obs f) (V : Finset S) (hV : ∀ x, f x ∈ V) : h μ f ≤ log #V := by
  obtain ⟨x₀⟩ : Nonempty X := nonempty_of_isProbabilityMeasure μ
  have c : (0:ℝ) < #V := by exact_mod_cast card_pos.mpr ⟨_,hV x₀⟩
  have b := gibbs (μ := μ) hf (fun s => if s ∈ V then (#V:ℝ)⁻¹ else 0)
    (fun s => by split_ifs <;> positivity)
    (by rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_inv_cancel₀ c.ne'])
    (Eventually.of_forall fun x => by simp only [hV x, ite_true]; positivity)
  refine b.trans_eq ?_
  simp [hV]

omit [Fintype S] in
/-- If all names that occur have mass `1/N`, the entropy is `ln N`. -/
lemma h_uniform {N : ℕ} (e : ∀ᵐ x ∂μ, p μ f (f x) = (N:ℝ)⁻¹) : h μ f = log N := by
  have : info μ f =ᵐ[μ] fun _ => log N := by
    filter_upwards [e] with x hx
    rw [info, hx, log_inv, neg_neg]
  rw [h, integral_congr_ae this]; simp

omit [IsProbabilityMeasure μ] [Fintype S] in
lemma obs_family {ι : Type*} [Fintype ι] {u : ι → X → S} (hu : ∀ i, Obs (u i)) :
    Obs (fun x i => u i x) := by
  intro w
  rw [show (fun x i => u i x) ⁻¹' {w} = ⋂ i, u i ⁻¹' {w i} by ext x; simp [funext_iff]]
  exact MeasurableSet.iInter fun i => hu i _

/-- The entropy of several observations is at most the sum of their entropies. -/
lemma h_family {ι : Type*} [Fintype ι] {u : ι → X → S} (hu : ∀ i, Obs (u i)) :
    h μ (fun x i => u i x) ≤ ∑ i, h μ (u i) := by
  have ps : ∀ᵐ x ∂μ, ∀ i, 0 < p μ (u i) (u i x) := ae_all_iff.mpr fun i => positive (hu i)
  have b := gibbs (μ := μ) (obs_family hu) (fun w => ∏ i, p μ (u i) (w i))
    (fun w => prod_nonneg fun i _ => measureReal_nonneg)
    (by rw [← Fintype.prod_sum (fun i => p μ (u i))]; simp [total (hu _)])
    (ps.mono fun x hx => prod_pos fun i _ => hx i)
  refine b.trans_eq ?_
  simp only [h]
  rw [← integral_finsetSum _ fun i _ => ig (hu i)]
  refine integral_congr_ae (ps.mono fun x hx => ?_)
  simp only [info]
  rw [log_prod fun i _ => (hx i).ne', sum_neg_distrib]

/-- An observation that is determined by two finite families. -/
lemma h_cover {Y : Type*} [Fintype Y] {k : X → Y} (hk : Obs k) (J K : Finset ℕ)
    {u : ℕ → X → S} {v : ℕ → X → R} (hu : ∀ i, Obs (u i)) (hv : ∀ i, Obs (v i))
    (r : ∀ x y, (∀ i ∈ J, u i x = u i y) → (∀ i ∈ K, v i x = v i y) → k x = k y) :
    h μ k ≤ ∑ i ∈ J, h μ (u i) + ∑ i ∈ K, h μ (v i) := by
  have a := obs_family (fun i : J => hu i)
  have b := obs_family (fun i : K => hv i)
  refine (h_refine (pair a b) hk fun x y e => ?_).trans ((h_joint a b).trans ?_)
  · rw [Prod.mk.injEq] at e
    exact r x y (fun i hi => congrFun e.1 ⟨i,hi⟩) fun i hi => congrFun e.2 ⟨i,hi⟩
  rw [← sum_coe_sort J, ← sum_coe_sort K]
  exact add_le_add (h_family fun i : J => hu i) (h_family fun i : K => hv i)

/-- If `η ≠ none` it determines `ξ`, and otherwise the uncertainty of `ξ` is at most `ln k`.
So `H(ξ,η) ≤ H(η) + μ(η = none) ln k`. -/
lemma h_cond {η : X → Option S} (hf : Obs f) (hη : Obs η)
    (r : ∀ x s, η x = some s → f x = s) :
    h μ (fun x => (f x,η x)) ≤ h μ η + p μ η none * log (Fintype.card S) := by
  obtain ⟨x₀⟩ : Nonempty X := nonempty_of_isProbabilityMeasure μ
  have c : (0:ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨f x₀⟩
  let w (s : S) (o : Option S) : ℝ :=
    o.elim (Fintype.card S : ℝ)⁻¹ fun t => if s = t then 1 else 0
  let U (o : Option S) : ℝ := o.elim (log (Fintype.card S)) fun _ => 0
  have wn (s o) : 0 ≤ w s o := by
    cases o with
    | none => exact (inv_pos.mpr c).le
    | some t => simp only [w, Option.elim]; split_ifs <;> norm_num
  have ws (o) : ∑ s, w s o = 1 := by
    cases o with
    | none => simp [w, c.ne']
    | some t => simp [w]
  have wx (x) : 0 < w (f x) (η x) ∧ -log (w (f x) (η x)) = U (η x) := by
    cases e : η x with
    | none => exact ⟨inv_pos.mpr c, by simp [w, U]⟩
    | some t => simp [w, U, r x t e]
  have b := gibbs (μ := μ) (pair hf hη) (fun z => p μ η z.2 * w z.1 z.2)
    (fun z => mul_nonneg measureReal_nonneg (wn _ _))
    (by rw [Fintype.sum_prod_type, sum_comm]; simp only [← mul_sum, ws, mul_one, total hη, le_refl])
    ((positive hη).mono fun x hx => mul_pos hx (wx x).1)
  refine b.trans_eq ?_
  have e : (fun x => -log (p μ η (η x) * w (f x) (η x))) =ᵐ[μ] fun x => info μ η x + U (η x) := by
    filter_upwards [positive (μ := μ) hη] with x hx
    rw [log_mul hx.ne' (wx x).1.ne', neg_add, (wx x).2, info]
  rw [integral_congr_ae e, integral_add (ig hη) (formula hη U).1, (formula hη U).2,
    Fintype.sum_option]
  simp [U, h]

omit [IsProbabilityMeasure μ] [Fintype S] in
lemma obs_comp (hf : Obs f) {V : X → X} (hV : Measurable V) : Obs (f ∘ V) :=
  fun s => hV (hf s)

omit [IsProbabilityMeasure μ] [Fintype S] in
lemma obs_block (hT : Measurable T) (hf : Obs f) (n : ℕ) : Obs (block T f n) :=
  obs_family fun i : Fin n => obs_comp hf (hT.iterate i.val)

lemma h_map (hf : Obs f) {V : X → X} (hV : Measurable V) : h (μ.map V) f = h μ (f ∘ V) := by
  have := (Measure.isProbabilityMeasure_map_iff (μ := μ) hV.aemeasurable).mpr ‹_›
  rw [h_sum hf, h_sum (obs_comp hf hV)]
  refine sum_congr rfl fun s _ => ?_
  rw [p, map_measureReal_apply hV (hf s)]; rfl
end Prob

/-- The average of finitely many measures. -/
def avg {n : ℕ} (ν : Fin n → Measure X) : Measure X := (n:ℝ≥0∞)⁻¹ • ∑ i, ν i

section Avg
variable {n : ℕ} {ν : Fin n → Measure X} [∀ i, IsProbabilityMeasure (ν i)]

lemma avg_prob (hn : 0 < n) : IsProbabilityMeasure (avg ν) := by
  constructor
  simp only [avg, _root_.smul_apply, _root_.sum_apply, measure_univ, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast hn.ne') (ENNReal.natCast_ne_top n)

lemma avg_real (A : Set X) : (avg ν).real A = (n:ℝ)⁻¹ * ∑ i, (ν i).real A := by
  simp only [avg, measureReal_def, _root_.smul_apply, _root_.sum_apply, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  rw [ENNReal.toReal_sum fun i _ => measure_ne_top _ _]

omit [∀ i, IsProbabilityMeasure (ν i)] in
lemma avg_integral {G : X → ℝ} (hG : ∀ i, Integrable G (ν i)) :
    ∫ x, G x ∂(avg ν) = (n:ℝ)⁻¹ * ∑ i, ∫ x, G x ∂(ν i) := by
  rw [avg, integral_smul_measure, integral_finsetSum_measure fun i _ => hG i]
  simp

/-- The entropy of an average is at least the average of the entropies, by Jensen's inequality
for the convex function `t ln t`. -/
lemma h_avg (hn : 0 < n) (hf : Obs f) : ∑ i, h (ν i) f ≤ n * h (avg ν) f := by
  have := avg_prob (ν := ν) hn
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  rw [h_sum hf, mul_sum]
  simp_rw [h_sum hf]
  rw [sum_comm]
  refine sum_le_sum fun s _ => ?_
  have j := (Inequalities.Convex.jensen convexOn_mul_log hn (fun i => p (ν i) f s)
    (fun _ => (n:ℝ)⁻¹) (fun i => measureReal_nonneg) (fun _ => by positivity)
    (by simp [n0.ne'])).2
  simp only [← mul_sum] at j
  rw [show (n:ℝ)⁻¹ * ∑ i, p (ν i) f s = p (avg ν) f s from (avg_real _).symm] at j
  have k := mul_le_mul_of_nonneg_left j n0.le
  rw [mul_inv_cancel_left₀ n0.ne'] at k
  simp only [negMulLog, neg_mul, sum_neg_distrib, mul_neg]
  linarith
end Avg
end Arche.Lessons.EntropyPrinciple.Entropy
