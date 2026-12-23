import Mathlib

open Filter Finset Topology
namespace Arche.Lessons.Tauberian.Borel
noncomputable section

lemma bounded {x : ℕ → ℂ} {l : ℂ} (h : Tendsto x atTop (𝓝 l)) :
    ∃ C, ∀ i, ‖x i‖ ≤ C := by
  obtain ⟨C,hC⟩ := h.norm.bddAbove_range
  exact ⟨C, fun i => hC (Set.mem_range_self i)⟩

lemma splitLimit {ι : Type} {L : Filter ι} (m : ι → ℕ → ℂ) (M : ℝ) (hm : 0 ≤ M)
    (hs : ∀ i, Summable (fun k => ‖m i k‖) ∧ ∑' k, ‖m i k‖ ≤ M)
    (hc : ∀ k, Tendsto (fun i => m i k) L (𝓝 0))
    (d : ℕ → ℂ) (hd : Tendsto d atTop (𝓝 0)) :
    Tendsto (fun i => ∑' k, m i k * d k) L (𝓝 0) := by
  obtain ⟨C,hC⟩ := bounded hd
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let r := ε / (2*(M+1))
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨K,hK⟩ := eventually_atTop.1 (hd.norm.eventually
    (gt_mem_nhds (by simpa using hr : ‖(0 : ℂ)‖ < r)))
  have head : Tendsto (fun i => ∑ k ∈ range K, m i k * d k) L (𝓝 0) := by
    simpa using tendsto_finsetSum (range K) (fun k _ => (hc k).mul_const (d k))
  filter_upwards [head.norm.eventually (gt_mem_nhds
    (by simpa using half_pos hε : ‖(0 : ℂ)‖ < ε/2))] with i hi
  have sm : Summable (fun k => m i k * d k) := by
    apply Summable.of_norm_bounded ((hs i).1.mul_right C)
    intro k
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC k) (norm_nonneg _)
  rw [dist_zero_right, ← sm.sum_add_tsum_nat_add K]
  refine (norm_add_le _ _).trans_lt (add_lt_add_of_lt_of_le hi ?_ |>.trans_le (le_of_eq (add_halves ε)))
  have tail : Summable (fun k => ‖m i (k+K)‖) :=
    (summable_nat_add_iff K).mpr (hs i).1
  have tb : ∑' k, ‖m i (k+K)‖ ≤ M := by
    have hu := (hs i).2
    rw [← (hs i).1.sum_add_tsum_nat_add K] at hu
    exact (le_add_of_nonneg_left (by positivity)).trans hu
  refine (norm_tsum_le_tsum_norm ((summable_nat_add_iff K).mpr sm).norm).trans ?_
  refine (Summable.tsum_le_tsum ?_ ((summable_nat_add_iff K).mpr sm).norm
    (tail.mul_right r)).trans ?_
  · intro k
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hK _ (Nat.le_add_left K k)).le (norm_nonneg _)
  rw [tail.tsum_mul_right]
  refine (mul_le_mul_of_nonneg_right tb hr.le).trans ?_
  unfold r
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith


open Complex MeasureTheory
def w (t : ℝ) (n : ℕ) : ℂ := (t : ℂ)^n / n.factorial
def B (x : ℕ → ℂ) (t : ℝ) := ∑' n, w t n * x n
def H (x : ℕ → ℂ) (t : ℝ) := exp (-↑t) * B x t

lemma major (t : ℝ) (n : ℕ) : ‖w t n‖ = |t|^n / n.factorial := by
  simp [w]

lemma sm {x : ℕ → ℂ} {l : ℂ} (hx : Tendsto x atTop (𝓝 l)) (t : ℝ) :
    Summable (fun n => w t n * x n) := by
  obtain ⟨C,hC⟩ := bounded hx
  apply Summable.of_norm_bounded ((NormedSpace.expSeries_div_hasSum_exp |t|).summable.mul_right C)
  intro n
  rw [norm_mul, major]
  exact mul_le_mul_of_nonneg_left (hC n) (by positivity)

lemma poisson {x : ℕ → ℂ} {l : ℂ} (hx : Tendsto x atTop (𝓝 l)) :
    Tendsto (H x) atTop (𝓝 l) := by
  let m := fun (t : ℝ) n => exp (-↑|t|) * w |t| n
  have hs (t : ℝ) : HasSum (fun k => ‖m t k‖) 1 := by
    simp only [m, norm_mul, norm_exp, neg_re, ofReal_re, major, abs_abs]
    simpa [Real.exp_eq_exp_ℝ.symm, Real.exp_neg] using
      (NormedSpace.expSeries_div_hasSum_exp |t|).mul_left (Real.exp (-|t|))
  have hc (k : ℕ) : Tendsto (fun t => m t k) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).div_const (k.factorial : ℝ)
    rw [zero_div] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    simp [m, major, norm_exp, abs_of_nonneg ht, mul_div_assoc, mul_comm]
    ring
  have h := splitLimit m 1 zero_le_one (fun i => ⟨(hs i).summable,(hs i).tsum_eq.le⟩)
    hc (fun k => x k - l) (by simpa using hx.sub_const l)
  apply tendsto_sub_nhds_zero_iff.mp
  apply h.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have hw : HasSum (w t) (exp t) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp (t : ℂ)
  simp only [m, abs_of_nonneg ht, H, B, mul_assoc, mul_sub]
  rw [Summable.tsum_sub ((sm hx t).mul_left _) ((hw.summable.mul_right l).mul_left _),
    tsum_mul_left, tsum_mul_left, tsum_mul_right, hw.tsum_eq, ← mul_assoc, ← exp_add, neg_add_cancel, exp_zero,
    one_mul]

lemma derivative {x : ℕ → ℂ} {l : ℂ} (hx : Tendsto x atTop (𝓝 l)) (t : ℝ) :
    HasDerivAt (B x) (B (fun n => x (n+1)) t) t := by
  obtain ⟨C,hC⟩ := bounded hx
  let R := |t|+1
  let g := fun (n : ℕ) (y : ℝ) => w y (n+1) * x (n+1)
  let d := fun (n : ℕ) (y : ℝ) => w y n * x (n+1)
  have hg (n : ℕ) (y : ℝ) : HasDerivAt (g n) (d n y) y := by
    unfold g d w
    convert! ((((hasDerivAt_id' y).ofReal_comp.pow (n+1)).div_const
      ((n+1).factorial : ℂ)).mul_const (x (n+1))) using 1
    simp [Nat.factorial_succ]
    field_simp
    exact Or.inl trivial
  have ht : t ∈ Metric.ball (0 : ℝ) R := by simp [Metric.mem_ball, R]
  have hs : Summable (fun n => g n t) := (summable_nat_add_iff 1).mpr (sm hx t)
  have h := hasDerivAt_tsum_of_isPreconnected (g := g) (g' := d)
    ((NormedSpace.expSeries_div_hasSum_exp R).summable.mul_right C)
    Metric.isOpen_ball (convex_ball (0 : ℝ) R).isPreconnected (fun n y _ => hg n y)
    (by
      intro n y hy
      have hy' : |y| < R := by simpa [Metric.mem_ball] using hy
      unfold d
      rw [norm_mul, major]
      have hR : 0 < R := (abs_nonneg y).trans_lt hy'
      exact mul_le_mul (by gcongr) (hC _) (norm_nonneg _) (by positivity))
    ht hs ht
  have eq : B x = fun y => x 0 + ∑' n, g n y := by
    funext y
    simpa [B,g,w] using ((sm hx y).sum_add_tsum_nat_add 1).symm
  rw [eq]
  exact h.const_add _

def ps (a : ℕ → ℂ) (n : ℕ) := ∑ k ∈ range (n+1), a k
def integralB (a : ℕ → ℂ) (T : ℝ) := ∫ t in (0 : ℝ)..T, H a t

lemma atZero (x : ℕ → ℂ) : H x 0 = x 0 := by
  unfold H B
  rw [tsum_eq_single 0 (by intro n hn; simp [w,zero_pow hn])]
  simp [w]

/-- ana.tauberian.borel.proof (a). Integrate the derivative of the
difference of the Poisson averages of partial sums and terms. -/
theorem regular (a : ℕ → ℂ) (s : ℂ) (hs : Tendsto (ps a) atTop (𝓝 s)) :
    (∀ t, Summable (fun n => w t n * a n)) ∧ Tendsto (integralB a) atTop (𝓝 s) := by
  have ha : Tendsto a atTop (𝓝 0) := by
    apply (tendsto_add_atTop_iff_nat 1).mp
    have h := (hs.comp (tendsto_add_atTop_nat 1)).sub hs
    simpa [Function.comp_def,ps,sum_range_succ] using h
  have diff (t : ℝ) : B (fun n => ps a (n+1)) t =
      B (ps a) t + B (fun n => a (n+1)) t := by
    unfold B
    rw [← (sm hs t).tsum_add (sm (x := fun n => a (n+1)) (ha.comp (tendsto_add_atTop_nat 1)) t)]
    apply tsum_congr
    intro n
    simp [ps,sum_range_succ,mul_add]
  have dh (t : ℝ) : HasDerivAt (H (ps a)) (exp (-↑t) * B (fun n => a (n+1)) t) t := by
    convert! ((hasDerivAt_id' t).ofReal_comp.neg.cexp.mul (derivative hs t)) using 1
    rw [diff]
    simp only [Pi.neg_apply, ofReal_one]
    ring
  have da (t : ℝ) : HasDerivAt (H a) (exp (-↑t) * B (fun n => a (n+1)) t - H a t) t := by
    convert! ((hasDerivAt_id' t).ofReal_comp.neg.cexp.mul (derivative ha t)) using 1
    unfold H
    simp only [Pi.neg_apply, ofReal_one]
    ring
  have eq (T : ℝ) : integralB a T = H (ps a) T - H a T := by
    have h (t : ℝ) : HasDerivAt (fun y => H (ps a) y - H a y) (H a t) t := by
      have h' := (dh t).sub (da t)
      rw [sub_sub_cancel] at h'
      exact h'
    have c : Continuous (H a) := continuous_iff_continuousAt.mpr fun t => (da t).continuousAt
    unfold integralB
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t)
      (c.intervalIntegrable _ _), atZero, atZero]
    simp [ps]
  refine ⟨sm ha, ?_⟩
  rw [funext eq]
  simpa using (poisson hs).sub (poisson ha)

lemma expLimit (u : ℂ) (hz : u ≠ 0) :
    (∃ L, Tendsto (fun t : ℝ => exp (u*t)) atTop (𝓝 L)) ↔ u.re < 0 := by
  constructor
  · rintro ⟨L,h⟩
    by_contra! h0
    rcases h0.eq_or_lt with he|hp
    · have hi : u.im ≠ 0 := fun hi => hz (Complex.ext he.symm hi)
      let c := Real.pi / u.im
      have hc : u * ↑c = ↑Real.pi * I := by
        apply Complex.ext <;> simp [c, ← he]
        field_simp
      have hl : ‖L‖ = 1 := tendsto_nhds_unique h.norm (by
        simp [norm_exp, ← he])
      have hs : Tendsto (fun t : ℝ => t+c) atTop atTop :=
        tendsto_atTop.2 fun b => (eventually_ge_atTop (b-c)).mono fun _ hb => by linarith
      have eq : L = -L := tendsto_nhds_unique (h.comp hs) (by
        simpa [Function.comp_def, mul_add, exp_add, hc, exp_pi_mul_I] using h.neg)
      have : L = 0 := by linear_combination eq / 2
      simp [this] at hl
    · have ht := Real.tendsto_exp_atTop.comp ((tendsto_const_mul_atTop_of_pos hp).mpr
        (show Tendsto (fun t : ℝ => t) atTop atTop from tendsto_id))
      exact not_tendsto_atTop_of_tendsto_nhds h.norm (by
        simpa [Function.comp_def,norm_exp] using ht)
  · intro hn
    refine ⟨0,tendsto_zero_iff_norm_tendsto_zero.mpr ?_⟩
    simp only [norm_exp,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
    exact Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg hn).mpr tendsto_id)

/-- ana.tauberian.borel.proof (b). The exponential primitive yields the
exact half-plane and value, including divergence on the boundary. -/
theorem geometric (z : ℂ) :
    (∀ t, Summable (fun n => w t n * z^n)) ∧
    ∀ s, Tendsto (integralB (fun n => z^n)) atTop (𝓝 s) ↔
      z.re < 1 ∧ s = 1/(1-z) := by
  have smz (t : ℝ) : HasSum (fun n => w t n * z^n) (exp (z*t)) := by
    rw [exp_eq_exp_ℂ]
    apply (NormedSpace.expSeries_div_hasSum_exp (z*t)).congr_fun
    intro n
    unfold w
    rw [mul_pow]
    ring
  refine ⟨fun t => (smz t).summable, fun s => ?_⟩
  let u := z - 1
  have eq (t : ℝ) : H (fun n => z^n) t = exp (u*t) := by
    unfold H B
    rw [(smz t).tsum_eq, ← exp_add]
    unfold u
    congr 1
    ring
  by_cases hz : z = 1
  · subst z
    have e : integralB (fun n => (1 : ℂ)^n) = fun t : ℝ => (t : ℂ) := by
      funext t
      unfold integralB
      simp_rw [eq]
      simp [u]
    rw [e]
    simp only [one_re,lt_self_iff_false,false_and,iff_false]
    intro h
    exact not_tendsto_atTop_of_tendsto_nhds (continuous_re.continuousAt.tendsto.comp h)
      (by simpa [Function.comp_def] using (show Tendsto (fun x : ℝ => x) atTop atTop from tendsto_id))
  have hu : u ≠ 0 := sub_ne_zero.mpr hz
  have e : integralB (fun n => z^n) = fun t : ℝ => (exp (u*t)-1)/u := by
    funext T
    unfold integralB
    simp_rw [eq]
    have hd (t : ℝ) : HasDerivAt (fun y : ℝ => exp (u*y)/u) (exp (u*t)) t := by
      convert! ((((hasDerivAt_id' t).ofReal_comp.const_mul u).cexp).div_const u) using 1
      simp [hu]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp [sub_div]
  rw [e]
  have val (h : z.re < 1) :
      Tendsto (fun t : ℝ => (exp (u*t)-1)/u) atTop (𝓝 (1/(1-z))) := by
    have hn : u.re < 0 := by simpa [u] using h
    have h0 : Tendsto (fun t : ℝ => exp (u*t)) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      simp only [norm_exp,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
      exact Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg hn).mpr tendsto_id)
    convert! (h0.sub_const 1).div_const u using 2
    rw [show 1-z = -u by unfold u; ring]
    simp [div_eq_mul_inv]
  constructor
  · intro h
    have hn := (expLimit u hu).mp ⟨s*u+1, by
      simpa [hu] using (h.mul_const u).add_const 1⟩
    have hl : z.re < 1 := by simpa [u] using hn
    exact ⟨hl,tendsto_nhds_unique h (val hl)⟩
  · rintro ⟨hl,rfl⟩
    exact val hl

/-- ana.tauberian.borel.proof. All parts together. -/
theorem borel :
    (∀ (a : ℕ → ℂ) (s : ℂ) (_hs : Tendsto (ps a) atTop (𝓝 s)),
    (∀ t, Summable (fun n => w t n * a n)) ∧ Tendsto (integralB a) atTop (𝓝 s)) ∧
    (∀ (z : ℂ),
    (∀ t, Summable (fun n => w t n * z^n)) ∧
    ∀ s, Tendsto (integralB (fun n => z^n)) atTop (𝓝 s) ↔
      z.re < 1 ∧ s = 1/(1-z)) :=
  ⟨regular, geometric⟩


end
end Arche.Lessons.Tauberian.Borel
