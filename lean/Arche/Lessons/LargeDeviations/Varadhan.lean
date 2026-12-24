import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Arche.Lessons.LargeDeviations.Principle

namespace Arche.Lessons.LargeDeviations.Varadhan
open Filter MeasureTheory Set Topology ExpGrowth
open LargeDeviations.Principle
open scoped ENNReal
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- The integral of `exp (n F)`, as a lower integral. -/
noncomputable def J (μ : ℕ → Measure X) (F : X → ℝ) (n : ℕ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (Real.exp (F x * n)) ∂μ n

omit [MetricSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem exp_mul (c : ℝ) (n : ℕ) :
    EReal.exp ((c : EReal) * n) = ENNReal.ofReal (Real.exp (c * n)) := by
  rw [← EReal.exp_coe]; norm_cast

/-- The growth rate of `exp (n c) μ_n(A)` is `c` plus that of `μ_n(A)`, lower limits. -/
theorem inf_shift (c : ℝ) (v : ℕ → ℝ≥0∞) :
    (c : EReal) + expGrowthInf v ≤
      expGrowthInf fun n => ENNReal.ofReal (Real.exp (c * n)) * v n := by
  have := le_expGrowthInf_mul (u := fun n : ℕ => EReal.exp ((c : EReal) * n)) (v := v)
  rw [expGrowthInf_exp] at this
  refine this.trans_eq (congrArg expGrowthInf (funext fun n => ?_))
  rw [Pi.mul_apply, exp_mul]

theorem sup_shift (c : ℝ) (v : ℕ → ℝ≥0∞) :
    (expGrowthSup fun n => ENNReal.ofReal (Real.exp (c * n)) * v n) ≤
      (c : EReal) + expGrowthSup v := by
  have := expGrowthSup_mul_le (u := fun n : ℕ => EReal.exp ((c : EReal) * n)) (v := v)
    (by rw [expGrowthSup_exp]; exact Or.inl (EReal.coe_ne_bot c))
    (by rw [expGrowthSup_exp]; exact Or.inl (EReal.coe_ne_top c))
  rw [expGrowthSup_exp] at this
  refine le_trans (le_of_eq (congrArg expGrowthSup (funext fun n => ?_))) this
  rw [Pi.mul_apply, exp_mul]

/-- Step 1. The lower limit is at least the supremum. -/
theorem lower {μ : ℕ → Measure X} {I : X → EReal} (h : LDP μ I) {F : X → ℝ}
    (hF : Continuous F) : ⨆ x, ((F x : EReal) - I x) ≤ expGrowthInf (J μ F) := by
  refine iSup_le fun x => ?_
  have step (ε : ℝ) (hε : 0 < ε) : ((F x - ε : ℝ) : EReal) - I x ≤ expGrowthInf (J μ F) := by
    let G : Set X := {y | F x - ε < F y}
    have hG : IsOpen G := isOpen_lt continuous_const hF
    have hx : x ∈ G := by simp only [G, mem_ofPred_eq]; linarith
    calc ((F x - ε : ℝ) : EReal) - I x ≤ ((F x - ε : ℝ) : EReal) + expGrowthInf fun n => μ n G := by
          rw [sub_eq_add_neg]
          gcongr
          exact (EReal.neg_le_neg_iff.mpr (iInf₂_le x hx)).trans (h.lower G hG)
      _ ≤ _ := inf_shift _ _
      _ ≤ _ := expGrowthInf_monotone fun n => by
          calc ENNReal.ofReal (Real.exp ((F x - ε) * n)) * μ n G
              = ∫⁻ _ in G, ENNReal.ofReal (Real.exp ((F x - ε) * n)) ∂μ n := by
                rw [setLIntegral_const]
            _ ≤ ∫⁻ y in G, ENNReal.ofReal (Real.exp (F y * n)) ∂μ n :=
                setLIntegral_mono' hG.measurableSet fun y hy => ENNReal.ofReal_le_ofReal
                  (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_of_lt hy) n.cast_nonneg))
            _ ≤ _ := setLIntegral_le_lintegral _ _
  -- let `ε` tend to `0`
  induction hI : I x with
  | bot => have := h.rate.nonneg x; rw [hI] at this; simp at this
  | top => simp
  | coe r =>
    refine EReal.ge_of_forall_gt_iff_ge.mp fun z hz => ?_
    rw [← EReal.coe_sub, EReal.coe_lt_coe_iff] at hz
    have := step (F x - r - z) (by linarith)
    rw [hI, ← EReal.coe_sub] at this
    exact le_trans (le_of_eq (by congr 1; ring)) this

/-- The levels `c_j = -M + 2 M j / N`. -/
noncomputable def level (M : ℝ) (N j : ℕ) : ℝ := -M + 2 * M * j / N

omit [MetricSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem covers {M : ℝ} (hM : 0 < M) {N : ℕ} (hN : 0 < N) {F : X → ℝ} (b : ∀ x, |F x| ≤ M) (x : X) :
    ∃ j : Fin N, level M N j ≤ F x ∧ F x ≤ level M N (j + 1) := by
  have N0 : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨b1, b2⟩ := abs_le.mp (b x)
  let y := (F x + M) * N / (2 * M)
  have y0 : 0 ≤ y := by have : 0 ≤ F x + M := by linarith
                        positivity
  have e : F x = -M + 2 * M * y / N := by simp only [y]; field_simp; ring
  have mono {s t : ℝ} (h : s ≤ t) : -M + 2 * M * s / N ≤ -M + 2 * M * t / N := by gcongr
  rcases lt_or_ge y N with h | h
  · refine ⟨⟨⌊y⌋₊, (Nat.floor_lt y0).mpr h⟩, ?_, ?_⟩
    · rw [e]; exact mono (Nat.floor_le y0)
    · rw [e, level]; push_cast; exact mono (Nat.lt_floor_add_one y).le
  · refine ⟨⟨N - 1, by omega⟩, ?_, ?_⟩
    · rw [e]; refine mono (le_trans ?_ h); exact_mod_cast Nat.sub_le N 1
    · have : N - 1 + 1 = N := by omega
      simp only [level, this]
      rw [mul_div_assoc, div_self N0.ne']; linarith

/-- Step 2, for `N` levels. -/
theorem upper_levels {μ : ℕ → Measure X} {I : X → EReal} (h : LDP μ I) {F : X → ℝ}
    (hF : Continuous F) {M : ℝ} (hM : 0 < M) (b : ∀ x, |F x| ≤ M) {N : ℕ} (hN : 0 < N) :
    expGrowthSup (J μ F) ≤ (⨆ x, ((F x : EReal) - I x)) + (2 * M / N : ℝ) := by
  let A : Fin N → Set X := fun j => {x | level M N j ≤ F x ∧ F x ≤ level M N (j + 1)}
  have hA (j) : IsClosed (A j) :=
    (isClosed_le continuous_const hF).inter (isClosed_le hF continuous_const)
  have bound (n : ℕ) : J μ F n ≤
      ∑ j : Fin N, ENNReal.ofReal (Real.exp (level M N (j + 1) * n)) * μ n (A j) := by
    calc J μ F n = ∫⁻ x in ⋃ j, A j, ENNReal.ofReal (Real.exp (F x * n)) ∂μ n := by
          rw [iUnion_eq_univ_iff.mpr (covers hM hN b), Measure.restrict_univ, J]
      _ ≤ ∑' j : Fin N, ∫⁻ x in A j, ENNReal.ofReal (Real.exp (F x * n)) ∂μ n := lintegral_iUnion_le _ _
      _ = ∑ j : Fin N, ∫⁻ x in A j, ENNReal.ofReal (Real.exp (F x * n)) ∂μ n := tsum_fintype _
      _ ≤ _ := Finset.sum_le_sum fun j _ => by
          refine (setLIntegral_mono' (hA j).measurableSet fun x hx => ENNReal.ofReal_le_ofReal
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hx.2 n.cast_nonneg))).trans_eq ?_
          rw [setLIntegral_const]
  refine (expGrowthSup_monotone bound).trans ?_
  rw [expGrowthSup_finset_sum]
  refine iSup₂_le fun j _ => (sup_shift _ _).trans ?_
  refine (add_le_add_right (h.upper _ (hA j)) _).trans ?_
  -- on `A j` the level is at most `F + 2 M / N`
  rw [add_comm, ← EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ne_bot _))
    (Or.inl (EReal.coe_ne_top _)), EReal.neg_le]
  refine le_iInf₂ fun x hx => ?_
  rw [EReal.neg_le, EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ne_bot _))
    (Or.inl (EReal.coe_ne_top _))]
  have hl : level M N (j + 1) ≤ F x + 2 * M / N := by
    have := hx.1
    simp only [level] at this ⊢
    push_cast
    have e : 2 * M * ((j : ℕ) + 1 : ℝ) / N = 2 * M * (j : ℕ) / N + 2 * M / N := by ring
    linarith
  calc -I x + (level M N (j + 1) : EReal) ≤ -I x + ((F x + 2 * M / N : ℝ) : EReal) := by
        gcongr
    _ = ((F x : EReal) - I x) + (2 * M / N : ℝ) := by
        rw [EReal.coe_add, ← add_assoc, sub_eq_add_neg, add_comm (-I x)]
    _ ≤ _ := by gcongr; exact le_iSup (fun x => (F x : EReal) - I x) x

/-- prob.deviations.varadhan.proof. The supremum, taken in `[-∞, ∞]`, is a real number `s`, and it is
the limit. The rate function need not be good. -/
theorem varadhan (μ : ℕ → Measure X) [∀ n, IsProbabilityMeasure (μ n)] (I : X → EReal)
    (h : LDP μ I) (F : X → ℝ) (hF : Continuous F) (b : ∃ M : ℝ, ∀ x, |F x| ≤ M) :
    ∃ s : ℝ, ⨆ x, ((F x : EReal) - I x) = s ∧
      Tendsto (fun n : ℕ => 1 / (n : ℝ) * Real.log (∫ x, Real.exp (n * F x) ∂μ n)) atTop (𝓝 s) := by
  obtain ⟨M, hM, b⟩ : ∃ M : ℝ, 0 < M ∧ ∀ x, |F x| ≤ M := by
    obtain ⟨M, hM⟩ := b
    exact ⟨max M 1, by positivity, fun x => (hM x).trans (le_max_left _ _)⟩
  have s1 := lower h hF
  have s2 (N : ℕ) (hN : 0 < N) := upper_levels h hF hM b hN
  -- Step 3: all numbers lie in `[-M, M]`
  have up : expGrowthInf (J μ F) ≤ (M : EReal) := by
    rw [← expGrowthInf_exp (a := (M : EReal))]
    refine expGrowthInf_monotone fun n => ?_
    simp only [exp_mul]
    calc J μ F n ≤ ∫⁻ _, ENNReal.ofReal (Real.exp (M * n)) ∂μ n :=
          lintegral_mono fun x => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_right (abs_le.mp (b x)).2 n.cast_nonneg))
      _ = _ := by simp
  have down : ((-M : ℝ) : EReal) ≤ expGrowthSup (J μ F) := by
    rw [← expGrowthSup_exp (a := ((-M : ℝ) : EReal))]
    refine expGrowthSup_monotone fun n => ?_
    simp only [exp_mul]
    calc _ = ∫⁻ _, ENNReal.ofReal (Real.exp (-M * n)) ∂μ n := by simp
      _ ≤ _ := lintegral_mono fun x => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_right (abs_le.mp (b x)).1 n.cast_nonneg))
  obtain ⟨s, hs⟩ : ∃ s : ℝ, ⨆ x, ((F x : EReal) - I x) = s := by
    induction hS : ⨆ x, ((F x : EReal) - I x) with
    | coe r => exact ⟨r, rfl⟩
    | top => have := s1.trans up; rw [hS] at this; simp at this
    | bot =>
      have := down.trans (s2 1 one_pos)
      rw [hS, EReal.bot_add] at this
      simp at this
  refine ⟨s, hs, ?_⟩
  rw [hs] at s1 s2
  have s3 : expGrowthSup (J μ F) ≤ s := by
    refine EReal.le_of_forall_lt_iff_le.mp fun z hz => ?_
    have hz : 0 < z - s := sub_pos.mpr (EReal.coe_lt_coe_iff.mp hz)
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * M / (z - s))
    have N0 : (0 : ℝ) < N := lt_trans (by positivity) hN
    refine (s2 N (by exact_mod_cast N0)).trans ?_
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    rw [div_lt_iff₀ hz] at hN
    have : 2 * M / N ≤ z - s := by rw [div_le_iff₀ N0]; linarith
    linarith
  rw [← EReal.tendsto_coe]
  refine (tendsto_of_expGrowth s1 s3).congr fun n => ?_
  have int : Integrable (fun x => Real.exp (F x * n)) (μ n) := by
    refine Integrable.of_mem_Icc 0 (Real.exp (M * n))
      (by have := hF.measurable; fun_prop) (ae_of_all _ fun x => ⟨(Real.exp_pos _).le, ?_⟩)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (abs_le.mp (b x)).2 n.cast_nonneg)
  have e : J μ F n = ENNReal.ofReal (∫ x, Real.exp (F x * n) ∂μ n) :=
    (ofReal_integral_eq_lintegral_ofReal int (ae_of_all _ fun x => (Real.exp_pos _).le)).symm
  rw [e, ENNReal.log_ofReal_of_pos (integral_exp_pos int)]
  simp only [mul_comm]
  norm_cast

end Arche.Lessons.LargeDeviations.Varadhan
