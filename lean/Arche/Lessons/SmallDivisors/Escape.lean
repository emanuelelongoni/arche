import Mathlib

/-! Steps 1 and 2 of ana.conformal.boettcher.proof: the rate of escape and the coordinate near
infinity. -/

open Set Metric Filter Topology Function Bornology
noncomputable section
namespace Arche.Lessons.SmallDivisors.Escape

/-- The quadratic polynomial. -/
def f (c z : ℂ) : ℂ := z ^ 2 + c

/-- The sequence in part (a). `Real.posLog t = max 0 (log t)`, and `log 0 = 0`. -/
def u (n : ℕ) (c z : ℂ) : ℝ := (2 ^ n)⁻¹ * Real.posLog ‖(f c)^[n] z‖

/-- The rate of escape. -/
def G (c z : ℂ) : ℝ := limUnder atTop fun n => u n c z

variable {c z : ℂ} {A : ℝ}

lemma below (c z : ℂ) : ‖z‖ ^ 2 ≤ ‖f c z‖ + ‖c‖ := by
  calc ‖z‖ ^ 2 = ‖f c z - c‖ := by rw [← norm_pow]; congr 1; unfold f; ring
    _ ≤ _ := norm_sub_le _ _

/-- Step 1. The estimate of `e(c,z)`. -/
lemma change (hc : ‖c‖ ≤ A) (z : ℂ) :
    |Real.posLog ‖f c z‖ - 2 * Real.posLog ‖z‖| ≤ Real.log (2 + 2 * A) := by
  have A0 : 0 ≤ A := (norm_nonneg c).trans hc
  rw [Real.posLog_eq_log_max_one (norm_nonneg _), Real.posLog_eq_log_max_one (norm_nonneg _)]
  set m := max 1 ‖z‖ with hm
  set m' := max 1 ‖f c z‖ with hm'
  have m1 : 1 ≤ m := le_max_left _ _
  have m1' : 1 ≤ m' := le_max_left _ _
  have mz : ‖z‖ ≤ m := le_max_right _ _
  have mz' : ‖f c z‖ ≤ m' := le_max_right _ _
  have sq : ‖z ^ 2‖ = ‖z‖ ^ 2 := norm_pow z 2
  have up : m' ≤ (1 + A) * m ^ 2 := by
    apply max_le
    · nlinarith
    · have := norm_add_le (z ^ 2) c
      rw [sq] at this
      have a : ‖z‖ ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ (norm_nonneg z) mz 2
      have b : 1 ≤ m ^ 2 := one_le_pow₀ m1
      unfold f; nlinarith [mul_le_mul_of_nonneg_left b A0]
  have low : m ^ 2 ≤ (2 + 2 * A) * m' := by
    by_cases h : 1 ≤ ‖z‖ ∧ 2 * A ≤ ‖z‖ ^ 2
    · have e : m = ‖z‖ := max_eq_right h.1
      have := below c z
      rw [e]; nlinarith
    · have : m ^ 2 ≤ 1 + 2 * A := by
        by_cases k : 1 ≤ ‖z‖
        · have e : m = ‖z‖ := max_eq_right k
          rw [e]; by_contra! l; exact h ⟨k, by linarith⟩
        · have e : m = 1 := max_eq_left (not_le.mp k).le
          rw [e]; linarith
      nlinarith
  have l2 : 2 * Real.log m = Real.log (m ^ 2) := by rw [Real.log_pow]; norm_num
  rw [l2, abs_le]
  constructor
  · have := Real.log_le_log (by positivity) low
    rw [Real.log_mul (by positivity) (by positivity)] at this
    linarith
  · have := Real.log_le_log (by positivity) up
    rw [Real.log_mul (by positivity) (by positivity)] at this
    linarith [Real.log_le_log (by positivity : 0 < 1 + A) (by linarith : 1 + A ≤ 2 + 2 * A)]

lemma stepBound (hc : ‖c‖ ≤ A) (z : ℂ) (n : ℕ) :
    dist (u n c z) (u (n + 1) c z) ≤ Real.log (2 + 2 * A) / 2 / 2 ^ n := by
  have e : u (n + 1) c z - u n c z = (2 ^ (n + 1))⁻¹ *
      (Real.posLog ‖f c ((f c)^[n] z)‖ - 2 * Real.posLog ‖(f c)^[n] z‖) := by
    unfold u; rw [iterate_succ_apply', pow_succ]; field_simp
  rw [dist_comm, Real.dist_eq, e, abs_mul, abs_of_pos (by positivity)]
  calc _ ≤ (2 ^ (n + 1))⁻¹ * Real.log (2 + 2 * A) :=
        mul_le_mul_of_nonneg_left (change hc _) (by positivity)
    _ = _ := by rw [pow_succ]; field_simp

/-- Part (a): the limit exists. -/
lemma tendsG (c z : ℂ) : Tendsto (fun n => u n c z) atTop (𝓝 (G c z)) :=
  (cauchySeq_of_le_geometric_two (stepBound le_rfl z)).tendsto_limUnder

attribute [local irreducible] G

lemma rate (hc : ‖c‖ ≤ A) (z : ℂ) (n : ℕ) :
    dist (u n c z) (G c z) ≤ Real.log (2 + 2 * A) / 2 ^ n :=
  dist_le_of_le_geometric_two_of_tendsto (stepBound hc z) (tendsG c z) n

/-- Step 1. The limit differs from `log⁺ |z|` by at most `M`. -/
lemma near (hc : ‖c‖ ≤ A) (z : ℂ) :
    |G c z - Real.posLog ‖z‖| ≤ Real.log (2 + 2 * A) := by
  have := rate hc z 0
  rw [dist_comm, Real.dist_eq] at this
  simpa [u] using this

lemma continuousIterate (n : ℕ) : Continuous fun p : ℂ × ℂ => (f p.1)^[n] p.2 := by
  induction n with
  | zero => exact continuous_snd
  | succ n ih =>
    simp only [iterate_succ_apply', f]
    exact (ih.pow 2).add continuous_fst

/-- Part (a): the limit is continuous in both variables. -/
lemma continuousG : Continuous fun p : ℂ × ℂ => G p.1 p.2 := by
  apply continuous_iff_continuousAt.mpr
  intro p
  let S : Set (ℂ × ℂ) := {q | ‖q.1‖ < ‖p.1‖ + 1}
  have oS : IsOpen S := isOpen_lt (by fun_prop) continuous_const
  have pS : p ∈ S := by simp [S]
  have lim : TendstoUniformlyOn (fun n (q : ℂ × ℂ) => u n q.1 q.2) (fun q => G q.1 q.2) atTop S := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have t : Tendsto (fun n : ℕ => Real.log (2 + 2 * (‖p.1‖ + 1)) / 2 ^ n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    filter_upwards [t.eventually (gt_mem_nhds hε)] with n hn q hq
    rw [dist_comm]
    exact (rate (le_of_lt hq) q.2 n).trans_lt hn
  have c := lim.continuousOn (Frequently.of_forall fun n => by
    unfold u
    exact (continuous_const.mul
      (Real.continuous_posLog.comp (continuousIterate n).norm)).continuousOn)
  exact c.continuousAt (oS.mem_nhds pS)

lemma continuousG' (c : ℂ) : Continuous (G c) := by
  have h : Continuous fun z : ℂ => (c, z) := continuous_const.prodMk continuous_id
  exact continuousG.comp h

/-- Part (a): the functional equation. -/
lemma double (c z : ℂ) : G c (f c z) = 2 * G c z := by
  refine tendsto_nhds_unique (tendsG c (f c z)) ?_
  refine (((tendsto_add_atTop_iff_nat 1).mpr (tendsG c z)).const_mul 2).congr fun n => ?_
  unfold u; rw [iterate_succ_apply, pow_succ]; field_simp

lemma nonneg (c z : ℂ) : 0 ≤ G c z :=
  ge_of_tendsto' (tendsG c z) fun n => mul_nonneg (by positivity) Real.posLog_nonneg

lemma doubles (c z : ℂ) (n : ℕ) : G c ((f c)^[n] z) = 2 ^ n * G c z := by
  induction n with
  | zero => simp
  | succ n ih => rw [iterate_succ_apply', double, ih, pow_succ]; ring

/-- Part (a): the limit is `0` exactly for the bounded sequences. -/
lemma zero_iff (c z : ℂ) : G c z = 0 ↔ ∃ B : ℝ, ∀ n, ‖(f c)^[n] z‖ ≤ B := by
  constructor
  · intro h
    refine ⟨Real.exp (Real.log (2 + 2 * ‖c‖)), fun n => ?_⟩
    have a := near (c := c) le_rfl ((f c)^[n] z)
    rw [doubles, h, mul_zero, zero_sub, abs_neg, abs_of_nonneg Real.posLog_nonneg] at a
    rcases eq_or_ne ((f c)^[n] z) 0 with e | e
    · rw [e, norm_zero]; positivity
    · rw [← Real.log_le_iff_le_exp (norm_pos_iff.mpr e)]
      exact (le_max_right _ _).trans a
  · rintro ⟨B, hB⟩
    have B0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
    refine tendsto_nhds_unique (tendsG c z) ?_
    have t : Tendsto (fun n : ℕ => Real.posLog B / 2 ^ n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    refine squeeze_zero (fun n => mul_nonneg (by positivity) Real.posLog_nonneg) (fun n => ?_) t
    unfold u
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left
      (Real.posLog_le_posLog (by linarith [norm_nonneg ((f c)^[n] z)]) (hB n)) (by positivity)

/-! Step 2. -/

/-- The set `|z| > 2 + 2|c|`. -/
def Far : Set (ℂ × ℂ) := {p | 2 + 2 * ‖p.1‖ < ‖p.2‖}

lemma openFar : IsOpen Far := isOpen_lt (by fun_prop) (by fun_prop)

lemma grows (h : (c, z) ∈ Far) : ‖z‖ < ‖f c z‖ := by
  have h' : 2 + 2 * ‖c‖ < ‖z‖ := h
  have := below c z
  nlinarith [norm_nonneg c]

lemma stays (h : (c, z) ∈ Far) (k : ℕ) : (c, (f c)^[k] z) ∈ Far ∧ ‖z‖ ≤ ‖(f c)^[k] z‖ := by
  induction k with
  | zero => exact ⟨h, le_rfl⟩
  | succ k ih =>
    rw [iterate_succ_apply']
    have g := grows ih.1
    exact ⟨lt_trans (show 2 + 2 * ‖c‖ < _ from ih.1) g, ih.2.trans g.le⟩

/-- The logarithm of a factor. -/
def term (k : ℕ) (c z : ℂ) : ℂ := (2 ^ (k + 1))⁻¹ * Complex.log (1 + c / ((f c)^[k] z) ^ 2)

/-- The sum of the logarithms. -/
def S (c z : ℂ) : ℂ := ∑' k, term k c z

/-- The coordinate near infinity: the powers are formed with the principal value. -/
def φ (c z : ℂ) : ℂ := z * Complex.exp (S c z)

lemma normPos (h : (c, z) ∈ Far) : 2 < ‖z‖ := by
  have : 2 + 2 * ‖c‖ < ‖z‖ := h
  linarith [norm_nonneg c]

lemma ratio (h : (c, z) ∈ Far) (k : ℕ) :
    ‖c / ((f c)^[k] z) ^ 2‖ ≤ ‖c‖ / ‖z‖ ^ 2 := by
  have := normPos h
  rw [norm_div, norm_pow]
  exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
    (pow_le_pow_left₀ (norm_nonneg _) (stays h k).2 _)

lemma sixteenth (h : (c, z) ∈ Far) : ‖c‖ / ‖z‖ ^ 2 ≤ 1 / 16 := by
  have h' : 2 + 2 * ‖c‖ < ‖z‖ := h
  have := normPos h
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [norm_nonneg c, sq_nonneg (1 - ‖c‖)]

lemma termBound (h : (c, z) ∈ Far) (k : ℕ) :
    ‖term k c z‖ ≤ 2 * (‖c‖ / ‖z‖ ^ 2) * (1 / 2 / 2 ^ k) := by
  have r := ratio h k
  have s := sixteenth h
  have l := Complex.norm_log_one_add_half_le_self (r.trans (s.trans (by norm_num)))
  rw [term, norm_mul, norm_inv, norm_pow, Complex.norm_ofNat]
  calc _ ≤ (2 ^ (k + 1))⁻¹ * (2 * (‖c‖ / ‖z‖ ^ 2)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith [norm_nonneg (c / ((f c)^[k] z) ^ 2)]
    _ = _ := by rw [pow_succ]; field_simp

lemma termBound' (h : (c, z) ∈ Far) (k : ℕ) : ‖term k c z‖ ≤ 1 / 8 * (1 / 2 / 2 ^ k) := by
  refine (termBound h k).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  linarith [sixteenth h]

lemma summable (h : (c, z) ∈ Far) : Summable fun k => term k c z :=
  Summable.of_norm_bounded ((summable_geometric_two' 1).mul_left _) (termBound h)

/-- The sum of the logarithms is at most `2|c|/|z|²`. -/
lemma boundS (h : (c, z) ∈ Far) : ‖S c z‖ ≤ 2 * (‖c‖ / ‖z‖ ^ 2) := by
  have := tsum_of_norm_bounded ((hasSum_geometric_two' 1).mul_left (2 * (‖c‖ / ‖z‖ ^ 2)))
    (termBound h)
  rwa [mul_one] at this

lemma slit (h : (c, z) ∈ Far) (k : ℕ) : 1 + c / ((f c)^[k] z) ^ 2 ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_of_norm_lt_one
  exact ((ratio h k).trans (sixteenth h)).trans_lt (by norm_num)

lemma iterNe (h : (c, z) ∈ Far) (k : ℕ) : (f c)^[k] z ≠ 0 :=
  norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 2).trans (normPos (stays h k).1))

lemma continuousLog {X : Set (ℂ × ℂ)} {g : ℂ × ℂ → ℂ} (h : ContinuousOn g X)
    (n : ∀ p ∈ X, g p ≠ 0) (m : ∀ p ∈ X, 1 + p.1 / g p ^ 2 ∈ Complex.slitPlane) (a : ℂ) :
    ContinuousOn (fun p => a * Complex.log (1 + p.1 / g p ^ 2)) X :=
  continuousOn_const.mul ((continuousOn_const.add
    (continuousOn_fst.div (h.pow 2) fun p hp => pow_ne_zero _ (n p hp))).clog m)

lemma continuousTerm (k : ℕ) : ContinuousOn (fun p : ℂ × ℂ => term k p.1 p.2) Far :=
  continuousLog (continuousIterate k).continuousOn (fun p hp => iterNe (c := p.1) (z := p.2) hp k)
    (fun p hp => slit (c := p.1) (z := p.2) hp k) _

/-- The coordinate is continuous in both variables. -/
lemma continuousφ : ContinuousOn (fun p : ℂ × ℂ => φ p.1 p.2) Far := by
  have s : ContinuousOn (fun p : ℂ × ℂ => S p.1 p.2) Far :=
    continuousOn_tsum (u := fun k => 1 / 8 * (1 / 2 / 2 ^ k)) continuousTerm
      ((summable_geometric_two' 1).mul_left _) (fun k p hp => termBound' (c := p.1) (z := p.2) hp k)
  exact continuousOn_snd.mul (Complex.continuous_exp.comp_continuousOn s)

lemma holIterate {U : Set ℂ} {a w : ℂ → ℂ} (da : DifferentiableOn ℂ a U)
    (dw : DifferentiableOn ℂ w U) (k : ℕ) : DifferentiableOn ℂ (fun s => (f (a s))^[k] (w s)) U := by
  induction k with
  | zero => exact dw
  | succ k ih => simp only [iterate_succ_apply', f]; exact (ih.pow 2).add da

/-- The coordinate is holomorphic in each variable, and also when both variables are holomorphic
functions of one parameter. -/
lemma holφ {U : Set ℂ} (o : IsOpen U) {a w : ℂ → ℂ} (da : DifferentiableOn ℂ a U)
    (dw : DifferentiableOn ℂ w U) (h : ∀ s ∈ U, (a s, w s) ∈ Far) :
    DifferentiableOn ℂ (fun s => φ (a s) (w s)) U := by
  apply dw.mul
  apply DifferentiableOn.cexp
  apply Complex.differentiableOn_tsum_of_summable_norm (u := fun k => 1 / 8 * (1 / 2 / 2 ^ k))
    ((summable_geometric_two' 1).mul_left _) ?_ o (fun k s hs => termBound' (h s hs) k)
  intro k
  apply DifferentiableOn.const_mul
  apply DifferentiableOn.clog _ (fun s hs => slit (h s hs) k)
  exact (differentiableOn_const _).add (da.div ((holIterate da dw k).pow 2)
    fun s hs => pow_ne_zero _ (iterNe (h s hs) k))

/-- The functional equation near infinity. -/
lemma square (h : (c, z) ∈ Far) : φ c (f c z) = φ c z ^ 2 := by
  have z0 : z ≠ 0 := iterNe h 0
  have e : 2 * S c z = Complex.log (1 + c / z ^ 2) + S c (f c z) := by
    unfold S
    rw [(summable h).tsum_eq_zero_add, mul_add, ← tsum_mul_left]
    congr 1
    · simp [term]
    · refine tsum_congr fun k => ?_
      simp only [term, iterate_succ_apply]
      rw [pow_succ 2 (k + 1)]; field_simp
  have e' : φ c z ^ 2 = z ^ 2 * Complex.exp (2 * S c z) := by
    unfold φ; rw [mul_pow, ← Complex.exp_natCast_mul]; norm_num
  rw [e', e, Complex.exp_add, Complex.exp_log (show 1 + c / z ^ 2 ≠ 0 from
    Complex.slitPlane_ne_zero (slit h 0)), φ]
  rw [← mul_assoc]; congr 1
  unfold f; field_simp

/-- `log |φ| = G`. -/
lemma logφ (h : (c, z) ∈ Far) : φ c z ≠ 0 ∧ Real.log ‖φ c z‖ = G c z := by
  have z0 : z ≠ 0 := iterNe h 0
  refine ⟨mul_ne_zero z0 (Complex.exp_ne_zero _), ?_⟩
  have l : Real.log ‖φ c z‖ = Real.log ‖z‖ + (S c z).re := by
    rw [φ, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr z0) (norm_ne_zero_iff.mpr
      (Complex.exp_ne_zero _)), Complex.norm_exp, Real.log_exp]
  have part (n : ℕ) : Real.log ‖z‖ + ∑ k ∈ Finset.range n, (term k c z).re = u n c z := by
    have pos (k) : 1 ≤ |‖(f c)^[k] z‖| := by
      rw [abs_of_nonneg (norm_nonneg _)]; linarith [normPos (stays h k).1]
    induction n with
    | zero =>
      have := Real.posLog_eq_log (pos 0)
      simp only [iterate_zero, id_eq] at this
      simp [u, this]
    | succ n ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ih, u, u, Real.posLog_eq_log (pos _),
        Real.posLog_eq_log (pos _)]
      have w := iterNe h n
      have w' := iterNe h (n + 1)
      have t : (term n c z).re = (2 ^ (n + 1))⁻¹ *
          Real.log ‖1 + c / ((f c)^[n] z) ^ 2‖ := by
        have : ((2 : ℂ) ^ (n + 1))⁻¹ = (((2 ^ (n + 1))⁻¹ : ℝ) : ℂ) := by push_cast; rfl
        rw [term, this, Complex.re_ofReal_mul, Complex.log_re]
      have q : 1 + c / ((f c)^[n] z) ^ 2 = (f c)^[n + 1] z / ((f c)^[n] z) ^ 2 := by
        rw [iterate_succ_apply', f]; field_simp
      rw [t, q, norm_div, norm_pow, Real.log_div (norm_ne_zero_iff.mpr w')
        (pow_ne_zero _ (norm_ne_zero_iff.mpr w)), Real.log_pow, pow_succ]
      push_cast
      field_simp
      ring
  rw [l]
  refine tendsto_nhds_unique ?_ (tendsG c z)
  have s := (Complex.hasSum_re (summable h).hasSum).tendsto_sum_nat.const_add (Real.log ‖z‖)
  exact s.congr part

lemma far (R : ℝ) : ∀ᶠ z in cobounded ℂ, R < ‖z‖ :=
  tendsto_norm_cobounded_atTop.eventually_gt_atTop R

lemma farFar (c : ℂ) : ∀ᶠ z in cobounded ℂ, (c, z) ∈ Far := far (2 + 2 * ‖c‖)

/-- `φ(z)/z → 1`. -/
lemma asymφ (c : ℂ) : Tendsto (fun z => φ c z / z) (cobounded ℂ) (𝓝 1) := by
  have t : Tendsto (S c) (cobounded ℂ) (𝓝 0) := by
    have b : Tendsto (fun z : ℂ => 2 * (‖c‖ / ‖z‖ ^ 2)) (cobounded ℂ) (𝓝 0) := by
      have : Tendsto (fun z : ℂ => ‖z‖ ^ 2) (cobounded ℂ) atTop :=
        (tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cobounded_atTop
      simpa using (tendsto_const_nhds (x := ‖c‖)).div_atTop this |>.const_mul 2
    exact squeeze_zero_norm' ((farFar c).mono fun z hz => boundS hz) b
  have := (Complex.continuous_exp.tendsto 0).comp t
  rw [Complex.exp_zero] at this
  refine this.congr' ?_
  filter_upwards [farFar c] with z hz
  have : z ≠ 0 := iterNe hz 0
  simp only [φ, comp_apply]; field_simp

/-- `G_c(z) ≤ log(|z| + 1 + A)`. -/
lemma upper (hc : ‖c‖ ≤ A) (z : ℂ) : G c z ≤ Real.log (‖z‖ + 1 + A) := by
  have A0 : 0 ≤ A := (norm_nonneg c).trans hc
  have b (n : ℕ) : ‖(f c)^[n] z‖ + 1 + A ≤ (‖z‖ + 1 + A) ^ 2 ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iterate_succ_apply', pow_succ 2 n, pow_mul]
      have a : ‖f c ((f c)^[n] z)‖ ≤ ‖(f c)^[n] z‖ ^ 2 + A := by
        rw [← norm_pow]; exact (norm_add_le _ _).trans (by linarith)
      have := pow_le_pow_left₀ (by positivity) ih 2
      nlinarith [norm_nonneg ((f c)^[n] z)]
  refine le_of_tendsto' (tendsG c z) fun n => ?_
  have one : 1 ≤ ‖z‖ + 1 + A := by linarith [norm_nonneg z]
  have : Real.posLog ‖(f c)^[n] z‖ ≤ 2 ^ n * Real.log (‖z‖ + 1 + A) := by
    rw [Real.posLog_eq_log_max_one (norm_nonneg _)]
    have := Real.log_le_log (by positivity)
      (max_le (one_le_pow₀ one) (by linarith [b n]) :
        max 1 ‖(f c)^[n] z‖ ≤ (‖z‖ + 1 + A) ^ 2 ^ n)
    rwa [Real.log_pow, Nat.cast_pow, Nat.cast_ofNat] at this
  unfold u
  rw [inv_mul_le_iff₀ (by positivity)]; exact this

/-- `G_c(z) > G_c(0)` near infinity. -/
lemma above (h : (c, z) ∈ Far) : G c 0 < G c z := by
  have h' : 2 + 2 * ‖c‖ < ‖z‖ := h
  have a := upper (c := c) le_rfl 0
  rw [norm_zero, zero_add] at a
  have z0 : z ≠ 0 := iterNe h 0
  have b : Real.log ‖z‖ - 1 / 8 ≤ G c z := by
    rw [← (logφ h).2, φ, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr z0) (norm_ne_zero_iff.mpr
      (Complex.exp_ne_zero _)), Complex.norm_exp, Real.log_exp]
    have := (Complex.abs_re_le_norm (S c z)).trans (boundS h)
    linarith [(abs_le.mp this).1, sixteenth h]
  have d : Real.log 2 + Real.log (1 + ‖c‖) < Real.log ‖z‖ := by
    rw [← Real.log_mul two_ne_zero (by positivity)]
    exact Real.log_lt_log (by positivity) (by linarith)
  linarith [Real.log_two_gt_d9]

end Arche.Lessons.SmallDivisors.Escape
