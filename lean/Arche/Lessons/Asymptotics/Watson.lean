import Mathlib
open Real Filter MeasureTheory Set
open scoped Topology
namespace Arche.Lessons.Asymptotics.Watson
noncomputable section
def damp (r : ℝ → ℂ) (L t : ℝ) := r t * (exp (-(L*t)) : ℝ)
def est (r : ℝ → ℂ) (S : Set ℝ) (C : ℝ) :=
  IntegrableOn r S ∧ ‖∫ t in S, r t‖ ≤ C

variable {r : ℝ → ℂ} {a d L M K b : ℝ}

lemma join (h : a ≤ d) {A B : ℝ} (p : est r (Ioc a d) A) (q : est r (Ioi d) B) :
    est r (Ioi a) (A+B) := by
  rw [← Ioc_union_Ioi_eq_Ioi h]
  refine ⟨p.1.union q.1, ?_⟩
  rw [setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi p.1 q.1]
  exact (norm_add_le _ _).trans (add_le_add p.2 q.2)

lemma major (hr : Measurable r) {S : Set ℝ} (hs : MeasurableSet S)
    {g : ℝ → ℝ} (hi : IntegrableOn g S)
    (h : ∀ t ∈ S, ‖r t‖ * exp (-(L*t)) ≤ g t) :
    est (damp r L) S (∫ t in S, g t) := by
  have H : ∀ᵐ t ∂volume.restrict S, ‖damp r L t‖ ≤ g t := by
    filter_upwards [ae_restrict_mem hs] with t ht
    simpa only [damp, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (exp_pos _)] using h t ht
  exact ⟨hi.mono' (by unfold damp; fun_prop) H, norm_integral_le_of_norm_le hi H⟩

lemma moment (ha : -1 < a) (hL : 0 < L) :
    IntegrableOn (fun t : ℝ => t^a * exp (-(L*t))) (Ioi 0) ∧
    (∫ t : ℝ in Ioi 0, t^a * exp (-(L*t))) = (1/L)^(a+1) * Gamma (a+1) := by
  constructor
  · simpa [neg_mul] using integrableOn_rpow_mul_exp_neg_mul_rpow ha (p := 1) (by norm_num) hL
  · simpa using integral_rpow_mul_exp_neg_mul_Ioi (a := a+1) (by linarith) hL

lemma small (hr : Measurable r) (ha : -1 < a) (hM : 0 ≤ M) (hL : 0 < L)
    (h : ∀ t ∈ Ioc 0 d, ‖r t‖ ≤ M*t^a) :
    est (damp r L) (Ioc 0 d) (M * ((1/L)^(a+1) * Gamma (a+1))) := by
  obtain ⟨hi,hv⟩ := moment ha hL
  have H : IntegrableOn (fun t : ℝ => M * (t^a * exp (-(L*t)))) (Ioi 0) := hi.const_mul M
  have p := major (L := L) hr measurableSet_Ioc (H.mono_set (show Ioc 0 d ⊆ Ioi 0 from Ioc_subset_Ioi_self))
    (fun t ht => by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (h t ht) (exp_pos _).le)
  refine ⟨p.1,p.2.trans ?_⟩
  rw [← hv, ← integral_const_mul]
  apply setIntegral_mono_set H _ (Eventually.of_forall fun _ h => Ioc_subset_Ioi_self h)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  change 0 < t at ht
  change 0 ≤ M * (t^a * exp (-(L*t)))
  positivity

lemma tail (hr : Measurable r) (_hd : 0 < d) (hd1 : d ≤ 1) (hK : 0 ≤ K)
    (hi : IntegrableOn r (Ioc d 1)) (h : ∀ t ≥ 1, ‖r t‖ ≤ K * exp (b*t))
    (hL : 0 < L) (hl : b+1 ≤ L) :
    est (damp r L) (Ioi d) (((∫ t in Ioc d 1, ‖r t‖) + K*exp b) * exp (-d*L)) := by
  rw [add_mul]
  apply join hd1
  · have H := major (L := L) hr measurableSet_Ioc (hi.norm.mul_const (exp (-d*L)))
      (fun t ht => mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith [ht.1])) (norm_nonneg _))
    simpa [integral_mul_const] using H
  · have hb : b-L < 0 := by linarith
    have H := major (L := L) hr measurableSet_Ioi ((integrableOn_exp_mul_Ioi hb 1).const_mul K)
      (fun t ht => calc
        _ ≤ K * exp (b*t) * exp (-(L*t)) :=
          mul_le_mul_of_nonneg_right (h t (le_of_lt ht)) (exp_pos _).le
        _ = _ := by rw [mul_assoc, ← exp_add]; ring_nf)
    refine ⟨H.1,H.2.trans ?_⟩
    rw [integral_const_mul, integral_exp_mul_Ioi hb, mul_one, mul_assoc, ← exp_add]
    apply mul_le_mul_of_nonneg_left _ hK
    rw [neg_div, ← div_neg]
    exact (div_le_self (exp_pos _).le (by linarith)).trans (exp_le_exp.mpr (by nlinarith))

def poly (α : ℕ → ℝ) (c : ℕ → ℂ) (N : ℕ) (t : ℝ) :=
  ∑ i ∈ Finset.range N, c i * ((t ^ α i : ℝ) : ℂ)

lemma terms (α : ℕ → ℝ) (c : ℕ → ℂ) (N : ℕ) (ha : ∀ i, -1 < α i) (hL : 0 < L) :
    IntegrableOn (damp (poly α c N) L) (Ioi 0) ∧
    (∫ t in Ioi 0, damp (poly α c N) L t) =
       ∑ i ∈ Finset.range N, c i * (↑((1/L)^(α i+1) * Gamma (α i+1)) : ℂ) := by
  let T (i : ℕ) (t : ℝ) := c i * (↑(t^α i * exp (-(L*t))) : ℂ)
  have hi : ∀ i ∈ Finset.range N, Integrable (T i) (volume.restrict (Ioi 0)) :=
    fun i _ => ((moment (ha i) hL).1.ofReal).const_mul _
  have eq : damp (poly α c N) L = fun t => ∑ i ∈ Finset.range N, T i t := by
    ext1 t
    simp only [damp, poly, Finset.sum_mul, T, Complex.ofReal_mul, mul_assoc]
  rw [eq, integral_finsetSum _ hi]
  refine ⟨integrable_finsetSum _ hi, Finset.sum_congr rfl fun i _ => ?_⟩
  unfold T
  rw [integral_const_mul, integral_complex_ofReal, (moment (ha i) hL).2]

lemma growth {f : ℝ → ℂ} (α : ℕ → ℝ) (c : ℕ → ℂ) (N : ℕ)
    (hs : StrictMono α) (hK : 0 ≤ K) (h : ∀ t ≥ 1, ‖f t‖ ≤ K * exp (b*t)) :
    ∃ B C : ℝ, 0 ≤ C ∧ ∀ t ≥ 1, ‖f t - poly α c N t‖ ≤ C * exp (B*t) := by
  let B := max b (max 1 (α N))
  refine ⟨B, K + ∑ i ∈ Finset.range N, ‖c i‖, by positivity, fun t ht => ?_⟩
  rw [add_mul, Finset.sum_mul]
  apply (norm_sub_le _ _).trans
  apply add_le_add
  · exact (h t ht).trans (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))) hK)
  unfold poly
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i hi
  have ht' : 0 < t := by linarith
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht'.le _),
    Real.rpow_def_of_pos ht', mul_comm (log t)]
  have hp : 1 ≤ B := le_max_of_le_right (le_max_left _ _)
  have hi' : α i ≤ B := (hs (Finset.mem_range.mp hi)).le.trans
    (le_max_of_le_right (le_max_right _ _))
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul hi' (log_le_self ht'.le) (log_nonneg ht) (by linarith))) (norm_nonneg _)

/-- ana.asymptotics.watson.proof -/
theorem watson {f : ℝ → ℂ} (α : ℕ → ℝ) (c : ℕ → ℂ)
    (hf : Measurable f) (hi : IntegrableOn f (Ioo 0 1))
    (h : ∀ t ≥ 1, ‖f t‖ ≤ K * exp (b*t)) (ha : -1 < α 0) (hs : StrictMono α)
    (hex : ∀ N, ∃ d M : ℝ, 0 < d ∧ 0 ≤ M ∧ ∀ t ∈ Ioc 0 d,
      ‖f t - poly α c N t‖ ≤ M*t^α N) (N : ℕ) :
    ∃ C : ℝ, ∀ᶠ L : ℝ in atTop, IntegrableOn (damp f L) (Ioi 0) ∧
      ‖(∫ t in Ioi 0, damp f L t) -
        ∑ i ∈ Finset.range N, c i * (↑((1/L)^(α i+1) * Gamma (α i+1)) : ℂ)‖ ≤
        C * (1/L)^(α N+1) := by
  let r := fun t => f t - poly α c N t
  have hr : Measurable r := by unfold r poly; fun_prop
  obtain ⟨δ,M,hδ,hM,hsmall⟩ := hex N
  let d := min δ 1
  have hd : 0 < d := lt_min hδ zero_lt_one
  have hd1 : d ≤ 1 := min_le_right _ _
  have hK : 0 ≤ K := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (h 1 le_rfl)) (exp_pos _)
  obtain ⟨B,C,hC,hlarge⟩ := growth α c N hs hK h
  have hm : IntegrableOn r (Ioc d 1) := by
    have H : IntegrableOn f (Ioc 0 1) := by rwa [integrableOn_Ioc_iff_integrableOn_Ioo]
    apply Integrable.sub (H.mono_set (Ioc_subset_Ioc_left hd.le))
    apply IntegrableOn.mono_set _ Ioc_subset_Icc_self
    apply ContinuousOn.integrableOn_Icc
    unfold poly
    apply continuousOn_finsetSum
    intro i _
    have ht : ContinuousOn (fun t : ℝ => t^α i) (Icc d 1) :=
      continuousOn_id.rpow_const (fun t ht => Or.inl (hd.trans_le ht.1).ne')
    exact continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn ht)
  let A := (∫ t in Ioc d 1, ‖r t‖) + C * exp B
  have hdecay := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (α N+1) d hd).const_mul A
  rw [mul_zero] at hdecay
  have hα : ∀ i, -1 < α i := fun i => ha.trans_le (hs.monotone (Nat.zero_le i))
  refine ⟨M * Gamma (α N+1) + 1, ?_⟩
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (B+1),
    hdecay.eventually (gt_mem_nhds zero_lt_one)] with L hL hB hD
  have p := small (d := d) hr (hα N) hM hL
    (fun t ht => hsmall t ⟨ht.1,ht.2.trans (min_le_left _ _)⟩)
  have q := tail hr hd hd1 hC hm hlarge hL hB
  have H := join hd.le p q
  obtain ⟨ht,hv⟩ := terms α c N hα hL
  have eq : damp f L = fun t => damp r L t + damp (poly α c N) L t := by
    ext1 t
    unfold damp r
    ring
  rw [eq, integral_add H.1 ht, hv, add_sub_cancel_right]
  refine ⟨H.1.add ht,H.2.trans ?_⟩
  rw [add_mul (M * Gamma _) 1, one_mul]
  apply add_le_add
  · exact le_of_eq (by ring)
  · rw [one_div, Real.inv_rpow hL.le, ← one_div, le_div_iff₀ (by positivity)]
    change A * (L^(α N+1) * exp (-d*L)) < 1 at hD
    change A * exp (-d*L) * L^(α N+1) ≤ 1
    nlinarith
end
end Arche.Lessons.Asymptotics.Watson
