import Arche.Lessons.IsingModel.CurieWeissCount
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The Curie-Weiss model: where the exponent is largest

Steps 4 and 5 of `prob.ising.curie-weiss.proof`, and the theorem.
-/

noncomputable section
namespace Arche.Lessons.IsingModel.CurieWeiss

open Set Filter Topology CurieWeissCount

/-! ### Step 4: where the largest value lies -/

/-- The derivative of `φ` for `h = 0`. -/
def dphi (β m : ℝ) : ℝ := β * m - 1 / 2 * Real.log ((1 + m) / (1 - m))

lemma dphi_eq {β m : ℝ} (h1 : -1 < m) (h2 : m < 1) :
    dphi β m = β * m - 1 / 2 * (Real.log (1 + m) - Real.log (1 - m)) := by
  rw [dphi, Real.log_div (by linarith) (by linarith)]

lemma hasDerivAt_phi (β : ℝ) {m : ℝ} (h1 : -1 < m) (h2 : m < 1) :
    HasDerivAt (phi β 0) (dphi β m) m := by
  have a1 : HasDerivAt (fun m : ℝ => (1 + m) / 2) (1 / 2) m :=
    ((hasDerivAt_id m).const_add 1).div_const 2
  have a2 : HasDerivAt (fun m : ℝ => (1 - m) / 2) (-1 / 2) m :=
    ((hasDerivAt_id m).const_sub 1).div_const 2
  have p1 : (1 + m) / 2 ≠ 0 := by have : 0 < 1 + m := by linarith
                                  positivity
  have p2 : (1 - m) / 2 ≠ 0 := by have : 0 < 1 - m := by linarith
                                  positivity
  have l1 := a1.mul (a1.log p1)
  have l2 := a2.mul (a2.log p2)
  have q : HasDerivAt (fun m : ℝ => β * m ^ 2 / 2) (β * m) m := by
    refine (((hasDerivAt_pow 2 m).const_mul β).div_const 2).congr_deriv ?_
    rw [show 2 - 1 = 1 from rfl, pow_one]; push_cast; ring
  convert (q.sub l1).sub l2 using 1
  · funext x; simp [phi, s]; ring
  · rw [dphi_eq h1 h2, Real.log_div (by linarith) two_ne_zero,
      Real.log_div (by linarith) two_ne_zero]
    have q1 : 1 + m ≠ 0 := by linarith
    have q2 : 1 - m ≠ 0 := by linarith
    field_simp
    ring

lemma hasDerivAt_dphi (β : ℝ) {m : ℝ} (h1 : -1 < m) (h2 : m < 1) :
    HasDerivAt (dphi β) (β - 1 / (1 - m ^ 2)) m := by
  have p1 : 1 + m ≠ 0 := by linarith
  have p2 : 1 - m ≠ 0 := by linarith
  have p3 : 1 - m ^ 2 ≠ 0 := by
    rw [show 1 - m ^ 2 = (1 + m) * (1 - m) by ring]; exact mul_ne_zero p1 p2
  have a1 := ((hasDerivAt_id m).const_add 1).log p1
  have a2 := ((hasDerivAt_id m).const_sub 1).log p2
  have key := ((hasDerivAt_id m).const_mul β).sub ((a1.sub a2).const_mul (1 / 2))
  refine (key.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [Ioo_mem_nhds h1 h2] with x hx
    simpa using dphi_eq hx.1 hx.2
  · simp only [id]
    rw [show 1 - m ^ 2 = (1 + m) * (1 - m) by ring]
    field_simp
    ring

/-- `½ log ((1 + m) / (1 - m)) = u` means `m = tanh u`, so the zeros of the derivative are the
solutions of the equation. -/
lemma dphi_zero_iff {β m : ℝ} (h1 : -1 < m) (h2 : m < 1) :
    dphi β m = 0 ↔ m = Real.tanh (β * m) := by
  rw [dphi, ← Real.artanh_eq_half_log ⟨h1.le, h2.le⟩, sub_eq_zero]
  constructor
  · intro h; rw [h, Real.tanh_artanh ⟨h1, h2⟩]
  · intro h
    have := congrArg Real.artanh h
    rw [Real.artanh_tanh] at this
    exact this.symm

lemma dphi_at_zero (β : ℝ) : dphi β 0 = 0 := by simp [dphi]

/-- On an interval in `[0, 1]` on which the derivative is positive, `φ` is strictly increasing. -/
lemma phi_increasing {β u v : ℝ} (hu : 0 ≤ u) (hv : v ≤ 1) (h : ∀ m ∈ Ioo u v, 0 < dphi β m) :
    StrictMonoOn (phi β 0) (Icc u v) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc u v) (phi_continuous β 0).continuousOn ?_
  rw [interior_Icc]
  intro x hx
  rw [(hasDerivAt_phi β (by linarith [hx.1]) (by linarith [hx.2])).deriv]
  exact h x hx

lemma phi_decreasing {β u v : ℝ} (hu : 0 ≤ u) (hv : v ≤ 1) (h : ∀ m ∈ Ioo u v, dphi β m < 0) :
    StrictAntiOn (phi β 0) (Icc u v) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc u v) (phi_continuous β 0).continuousOn ?_
  rw [interior_Icc]
  intro x hx
  rw [(hasDerivAt_phi β (by linarith [hx.1]) (by linarith [hx.2])).deriv]
  exact h x hx

lemma dphi_continuousOn (β : ℝ) : ContinuousOn (dphi β) (Ico 0 1) := fun x hx =>
  (hasDerivAt_dphi β (by linarith [hx.1]) hx.2).continuousAt.continuousWithinAt

/-- Step 4 for `β ≤ 1`. -/
theorem small_beta {β : ℝ} (hβ : β ≤ 1) : StrictAntiOn (phi β 0) (Icc 0 1) := by
  -- the second derivative is negative on `(0, 1)`
  have anti : StrictAntiOn (dphi β) (Ico 0 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Ico 0 1) (dphi_continuousOn β) ?_
    rw [interior_Ico]
    intro x hx
    rw [(hasDerivAt_dphi β (by linarith [hx.1]) hx.2).deriv]
    have h1 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have h2 : 1 < 1 / (1 - x ^ 2) := by
      rw [lt_div_iff₀ h1]; nlinarith [pow_pos hx.1 2]
    linarith
  refine phi_decreasing le_rfl le_rfl fun m hm => ?_
  have := anti ⟨le_rfl, one_pos⟩ ⟨hm.1.le, hm.2⟩ hm.1
  rwa [dphi_at_zero] at this

/-- Step 4 for `β > 1`. -/
theorem large_beta {β : ℝ} (hβ : 1 < β) :
    ∃ m₀ ∈ Ioo (0 : ℝ) 1, m₀ = Real.tanh (β * m₀) ∧
      (∀ m ∈ Ioo (0 : ℝ) 1, m = Real.tanh (β * m) → m = m₀) ∧
      StrictMonoOn (phi β 0) (Icc 0 m₀) ∧ StrictAntiOn (phi β 0) (Icc m₀ 1) := by
  have hβ0 : 0 < β := by linarith
  let r := √(1 - 1 / β)
  have hinv : 1 / β < 1 := by rw [div_lt_one hβ0]; exact hβ
  have hinv0 : 0 < 1 / β := by positivity
  have hr2 : r ^ 2 = 1 - 1 / β := Real.sq_sqrt (by linarith)
  have hr0 : 0 < r := Real.sqrt_pos.2 (by linarith)
  have hr1 : r < 1 := by
    by_contra h
    have : 1 ≤ r := not_lt.1 h
    nlinarith
  -- the derivative increases on `[0, r]`
  have mono : StrictMonoOn (dphi β) (Icc 0 r) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 r)
      ((dphi_continuousOn β).mono fun x hx => ⟨hx.1, hx.2.trans_lt hr1⟩) ?_
    rw [interior_Icc]
    intro x hx
    rw [(hasDerivAt_dphi β (by linarith [hx.1]) (hx.2.trans hr1)).deriv]
    have h1 : 1 / β < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    rw [sub_pos, div_lt_comm₀ (hinv0.trans h1) hβ0]
    exact h1
  -- it decreases on `[r, 1)`
  have anti : StrictAntiOn (dphi β) (Ico r 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Ico r 1)
      ((dphi_continuousOn β).mono fun x hx => ⟨hr0.le.trans hx.1, hx.2⟩) ?_
    rw [interior_Ico]
    intro x hx
    have hx0 : 0 < x := hr0.trans hx.1
    rw [(hasDerivAt_dphi β (by linarith) hx.2).deriv]
    have h0 : 0 < 1 - x ^ 2 := by nlinarith [hx.2]
    have h1 : 1 - x ^ 2 < 1 / β := by nlinarith [hx.1]
    rw [sub_neg, lt_div_comm₀ hβ0 h0]
    exact h1
  have pos : ∀ m ∈ Ioc 0 r, 0 < dphi β m := fun m hm => by
    have := mono ⟨le_rfl, hr0.le⟩ ⟨hm.1.le, hm.2⟩ hm.1
    rwa [dphi_at_zero] at this
  -- near 1 it has a negative value, for example at `tanh β`
  let t := Real.tanh β
  have ht1 : t < 1 := Real.tanh_lt_one β
  have ht0 : 0 < t := by
    rw [show t = _ from Real.tanh_eq_sinh_div_cosh β]
    refine div_pos ?_ (Real.cosh_pos β)
    rw [Real.sinh_eq]
    linarith [Real.exp_lt_exp.2 (show -β < β by linarith)]
  have htneg : dphi β t < 0 := by
    rw [dphi, ← Real.artanh_eq_half_log ⟨by linarith, ht1.le⟩, Real.artanh_tanh]
    nlinarith
  have hrt : r < t := by
    by_contra h
    exact lt_asymm htneg (pos t ⟨ht0, not_lt.1 h⟩)
  obtain ⟨m₀, hm, hz⟩ := intermediate_value_Icc' hrt.le
    ((dphi_continuousOn β).mono fun x hx => ⟨hr0.le.trans hx.1, hx.2.trans_lt ht1⟩)
    ⟨htneg.le, (pos r ⟨hr0, le_rfl⟩).le⟩
  have hm0 : 0 < m₀ := hr0.trans_le hm.1
  have hm1 : m₀ < 1 := hm.2.trans_lt ht1
  have before : ∀ m ∈ Ioo 0 m₀, 0 < dphi β m := by
    intro m h
    rcases le_total m r with h' | h'
    · exact pos m ⟨h.1, h'⟩
    · have := anti ⟨h', h.2.trans hm1⟩ ⟨hm.1, hm1⟩ h.2
      rwa [hz] at this
  have after : ∀ m ∈ Ioo m₀ 1, dphi β m < 0 := by
    intro m h
    have := anti ⟨hm.1, hm1⟩ ⟨hm.1.trans h.1.le, h.2⟩ h.1
    rwa [hz] at this
  refine ⟨m₀, ⟨hm0, hm1⟩, (dphi_zero_iff (by linarith) hm1).1 hz, ?_,
    phi_increasing le_rfl hm1.le before, phi_decreasing hm0.le le_rfl after⟩
  intro m h e
  have hzero := (dphi_zero_iff (by linarith [h.1]) h.2).2 e
  rcases lt_trichotomy m m₀ with h' | h' | h'
  · exact absurd hzero (before m ⟨h.1, h'⟩).ne'
  · exact h'
  · exact absurd hzero (after m ⟨h', h.2⟩).ne

/-! ### Step 5: the two cases -/

lemma phi_neg (β m : ℝ) : phi β 0 (-m) = phi β 0 m := by
  unfold phi s; rw [sub_neg_eq_add, ← sub_eq_add_neg]; ring

lemma phi_abs (β m : ℝ) : phi β 0 |m| = phi β 0 m := by
  rcases abs_choice m with h | h <;> rw [h]
  exact phi_neg β m

lemma abs_mem {m : ℝ} (h : m ∈ Icc (-1 : ℝ) 1) : |m| ∈ Icc (0 : ℝ) 1 :=
  ⟨abs_nonneg m, abs_le.2 h⟩

/-- Step 5, the mean for `β ≤ 1`. -/
theorem high_temperature {β : ℝ} (hβ : β ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => prob β 0 n {m | ε < |m|}) atTop (𝓝 0) := by
  have dec := small_beta hβ
  have hmax : ∀ m ∈ Icc (-1 : ℝ) 1, phi β 0 m ≤ phi β 0 0 := fun m hm => by
    rw [← phi_abs]; exact dec.antitoneOn ⟨le_rfl, zero_le_one⟩ (abs_mem hm) (abs_nonneg m)
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by constructor <;> norm_num
  rcases le_or_gt ε 1 with h1 | h1
  · refine unlikely h0 hmax (c := phi β 0 ε)
      (dec ⟨le_rfl, zero_le_one⟩ ⟨hε.le, h1⟩ hε) fun m hC hm => ?_
    rw [← phi_abs β m]
    exact dec.antitoneOn ⟨hε.le, h1⟩ (abs_mem hm) (le_of_lt hC)
  · -- the event is empty
    refine unlikely h0 hmax (c := phi β 0 0 - 1) (by linarith) fun m hC hm => ?_
    exact absurd (lt_trans h1 hC) (not_lt.2 (abs_mem hm).2)

/-- Step 5, the absolute value of the mean for `β > 1`. -/
theorem low_temperature {β m₀ : ℝ} (hm : m₀ ∈ Ioo (0 : ℝ) 1)
    (inc : StrictMonoOn (phi β 0) (Icc 0 m₀)) (dec : StrictAntiOn (phi β 0) (Icc m₀ 1))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => prob β 0 n {m | ε < |(|m| - m₀)|}) atTop (𝓝 0) := by
  have hmax : ∀ m ∈ Icc (-1 : ℝ) 1, phi β 0 m ≤ phi β 0 m₀ := fun m h => by
    rw [← phi_abs]
    have ha := abs_mem h
    rcases le_total |m| m₀ with h' | h'
    · exact inc.monotoneOn ⟨ha.1, h'⟩ ⟨hm.1.le, le_rfl⟩ h'
    · exact dec.antitoneOn ⟨le_rfl, hm.2.le⟩ ⟨h', ha.2⟩ h'
  -- a point outside `[0, 1]` is left out
  let c₁ := if 0 ≤ m₀ - ε then phi β 0 (m₀ - ε) else phi β 0 m₀ - 1
  let c₂ := if m₀ + ε ≤ 1 then phi β 0 (m₀ + ε) else phi β 0 m₀ - 1
  have h1 : c₁ < phi β 0 m₀ := by
    simp only [c₁]; split_ifs with h
    · exact inc ⟨h, by linarith⟩ ⟨hm.1.le, le_rfl⟩ (by linarith)
    · linarith
  have h2 : c₂ < phi β 0 m₀ := by
    simp only [c₂]; split_ifs with h
    · exact dec ⟨le_rfl, hm.2.le⟩ ⟨by linarith, h⟩ (by linarith)
    · linarith
  refine unlikely ⟨by linarith [hm.1], hm.2.le⟩ hmax (max_lt h1 h2) fun m hC h => ?_
  have ha := abs_mem h
  rw [← phi_abs β m]
  rcases lt_abs.1 (show ε < |(|m| - m₀)| from hC) with h' | h'
  · refine le_trans ?_ (le_max_right _ _)
    have hle : m₀ + ε ≤ 1 := by linarith [ha.2]
    simp only [c₂, hle, ite_true]
    exact dec.antitoneOn ⟨by linarith, hle⟩ ⟨by linarith, ha.2⟩ (by linarith)
  · refine le_trans ?_ (le_max_left _ _)
    have hle : 0 ≤ m₀ - ε := by linarith [ha.1]
    simp only [c₁, hle, ite_true]
    exact inc.monotoneOn ⟨ha.1, by linarith⟩ ⟨hle, by linarith⟩ (by linarith)

/-- `σ` and `-σ` have the same weight for `h = 0`. -/
lemma prob_neg (β : ℝ) (n : ℕ) (C : Set ℝ) : prob β 0 n {m | -m ∈ C} = prob β 0 n C := by
  classical
  have ht : ∀ σ : Fin n → Bool, total (fun i => !σ i) = -total σ := fun σ => by simp [total]
  let flip : (Fin n → Bool) ≃ (Fin n → Bool) :=
    Function.Involutive.toPerm (fun σ i => !σ i) fun σ => by funext i; simp
  rw [prob, prob, Finset.sum_filter, Finset.sum_filter]
  congr 1
  rw [← Equiv.sum_comp flip]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hf : total (flip σ) = -total σ := ht σ
  have hw : w β 0 n (flip σ) = w β 0 n σ := by simp [w, hf]
  have hm : mean (flip σ) = -mean σ := by simp [mean, hf, neg_div]
  simp [hw, hm]

/-- A set, a disjoint one and the rest have the total probability 1. -/
lemma prob_split (β h : ℝ) (n : ℕ) (A B C : Set ℝ)
    (one : ∀ m, (m ∈ A ∧ m ∉ B ∧ m ∉ C) ∨ (m ∉ A ∧ m ∈ B ∧ m ∉ C) ∨ (m ∉ A ∧ m ∉ B ∧ m ∈ C)) :
    prob β h n A + prob β h n B + prob β h n C = 1 := by
  classical
  rw [prob, prob, prob, ← add_div, ← add_div, div_eq_one_iff_eq (Z_pos β h n).ne', Z]
  simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rcases one (mean σ) with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> simp [a, b, c]

/-- Step 5, both signs are equally likely. -/
theorem halves {β m₀ ε : ℝ} (hlt : ε < m₀)
    (lim : Tendsto (fun n => prob β 0 n {m | ε < |(|m| - m₀)|}) atTop (𝓝 0)) :
    Tendsto (fun n => prob β 0 n {m | |m - m₀| ≤ ε}) atTop (𝓝 (1 / 2)) ∧
      Tendsto (fun n => prob β 0 n {m | |m + m₀| ≤ ε}) atTop (𝓝 (1 / 2)) := by
  have same : ∀ n, prob β 0 n {m | |m + m₀| ≤ ε} = prob β 0 n {m | |m - m₀| ≤ ε} := by
    intro n
    rw [← prob_neg β n {m | |m - m₀| ≤ ε}]
    congr 1
    ext m
    simp only [mem_ofPred_eq]
    rw [show -m - m₀ = -(m + m₀) by ring, abs_neg]
  have total : ∀ n, prob β 0 n {m | |m - m₀| ≤ ε} + prob β 0 n {m | |m + m₀| ≤ ε} +
      prob β 0 n {m | ε < |(|m| - m₀)|} = 1 := by
    intro n
    refine prob_split β 0 n _ _ _ fun m => ?_
    simp only [mem_ofPred_eq, abs_le, lt_abs]
    rcases abs_cases m with ⟨e, h⟩ | ⟨e, h⟩ <;> rw [e] <;> grind
  have half : ∀ n, prob β 0 n {m | |m - m₀| ≤ ε} =
      (1 - prob β 0 n {m | ε < |(|m| - m₀)|}) / 2 := by
    intro n; have := total n; rw [same n] at this; linarith
  have key : Tendsto (fun n => prob β 0 n {m | |m - m₀| ≤ ε}) atTop (𝓝 (1 / 2)) := by
    simp only [half]
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub lim).div_const 2
  exact ⟨key, by simpa only [same] using key⟩

/-- The three parts of the theorem, certifying `prob.ising.curie-weiss.proof`. The assumption
`0 ≤ β` of the statement is not needed. -/
theorem curie_weiss (β : ℝ) :
    (∀ h : ℝ, ∃ Φ, IsGreatest (phi β h '' Icc (-1) 1) Φ ∧
      Tendsto (fun n : ℕ => 1 / (n : ℝ) * Real.log (Z β h n)) atTop (𝓝 Φ)) ∧
    (β ≤ 1 → ∀ ε > 0, Tendsto (fun n => prob β 0 n {m | ε < |m|}) atTop (𝓝 0)) ∧
    (1 < β → ∃ m₀, (m₀ ∈ Ioo (0 : ℝ) 1 ∧ m₀ = Real.tanh (β * m₀)) ∧
      (∀ m, m ∈ Ioo (0 : ℝ) 1 ∧ m = Real.tanh (β * m) → m = m₀) ∧
      ∀ ε > 0, Tendsto (fun n => prob β 0 n {m | ε < |(|m| - m₀)|}) atTop (𝓝 0) ∧
        (ε < m₀ → Tendsto (fun n => prob β 0 n {m | |m - m₀| ≤ ε}) atTop (𝓝 (1 / 2)) ∧
          Tendsto (fun n => prob β 0 n {m | |m + m₀| ≤ ε}) atTop (𝓝 (1 / 2)))) := by
  refine ⟨fun h => ?_, fun hβ ε hε => high_temperature hβ hε, fun hβ => ?_⟩
  · obtain ⟨m₀, h0, hmax⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.2 (by norm_num : (-1 : ℝ) ≤ 1)) (phi_continuous β h).continuousOn
    refine ⟨phi β h m₀, ⟨mem_image_of_mem _ h0, ?_⟩, free_energy h0 fun m hm => hmax hm⟩
    rintro _ ⟨m, hm, rfl⟩
    exact hmax hm
  · obtain ⟨m₀, hm, e, uniq, inc, dec⟩ := large_beta hβ
    refine ⟨m₀, ⟨hm, e⟩, fun m h => uniq m h.1 h.2, fun ε hε => ?_⟩
    have lim := low_temperature hm inc dec hε
    exact ⟨lim, fun hlt => halves hlt lim⟩

end Arche.Lessons.IsingModel.CurieWeiss
