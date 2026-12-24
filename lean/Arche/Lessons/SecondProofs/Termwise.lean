import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
namespace Arche.Lessons.SecondProofs.Termwise
open Set Filter Topology intervalIntegral
open scoped ContDiff

/-- The partial sums of a series of functions; the term with the index n is f_{n+1} of the text. -/
def partialSum (f : ℕ → ℝ → ℝ) (N : ℕ) (x : ℝ) : ℝ := ∑ n ∈ Finset.range N, f n x
/-- The series ∑ f_n(x) has the sum s. -/
def SumsTo (f : ℕ → ℝ → ℝ) (x s : ℝ) : Prop :=
  Tendsto (fun N => partialSum f N x) atTop (𝓝 s)
/-- The derivatives f_n'. -/
def D (f : ℕ → ℝ → ℝ) (n : ℕ) : ℝ → ℝ := deriv (f n)

/-- The claim of ana.second-proofs.false-termwise. -/
def Claim : Prop := ∀ (f : ℕ → ℝ → ℝ) (F : ℝ → ℝ), (∀ n, ContDiff ℝ ∞ (f n)) →
  TendstoUniformly (partialSum f) F atTop → Differentiable ℝ F →
  (∀ x, ∃ s, SumsTo (D f) x s) → ∀ x, SumsTo (D f) x (deriv F x)

/-- The differences f_n = g_n - g_{n-1} of a sequence. -/
def diffs (g : ℕ → ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ := g (n+1) x - g n x

lemma partial_diffs {g : ℕ → ℝ → ℝ} (g0 : ∀ x, g 0 x = 0) (N : ℕ) (x : ℝ) :
    partialSum (diffs g) N x = g N x := by
  simp only [partialSum, diffs]
  rw [Finset.sum_range_sub (fun n => g n x), g0, sub_zero]

lemma partial_D {g : ℕ → ℝ → ℝ} (g0 : ∀ x, g 0 x = 0) (hg : ∀ n, Differentiable ℝ (g n))
    (N : ℕ) (x : ℝ) : partialSum (D (diffs g)) N x = deriv (g N) x := by
  have e (n : ℕ) : D (diffs g) n x = deriv (g (n+1)) x - deriv (g n) x :=
    deriv_fun_sub (hg _ x) (hg _ x)
  simp only [partialSum, e]
  rw [Finset.sum_range_sub (fun n => deriv (g n) x), show g 0 = fun _ => 0 from funext g0]
  simp

/-- A sequence with |g_n| ≤ 1/n tends to 0 uniformly. -/
lemma uniform {g : ℕ → ℝ → ℝ} (g0 : ∀ x, g 0 x = 0)
    (H : ∀ n : ℕ, 1 ≤ n → ∀ x, |g n x| ≤ 1/n) :
    TendstoUniformly (partialSum (diffs g)) (fun _ => 0) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε he
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const he] with n hn small x
  rw [partial_diffs g0, dist_comm, Real.dist_eq, sub_zero]
  exact (H n hn x).trans_lt small

/-- g_0 = 0 and g_n(x) = x/(1+n²x²). -/
def g (n : ℕ) (x : ℝ) : ℝ := if n = 0 then 0 else x/(1+(n:ℝ)^2*x^2)

lemma g_zero (x : ℝ) : g 0 x = 0 := ite_eq_left rfl
lemma g_pos {n : ℕ} (hn : 1 ≤ n) : g n = fun x : ℝ => x/(1+(n:ℝ)^2*x^2) :=
  funext fun _ => ite_eq_right (by omega)

lemma g_smooth (n : ℕ) : ContDiff ℝ ∞ (g n) := by
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · rw [show g 0 = fun _ => 0 from funext g_zero]; exact contDiff_const
  · rw [g_pos hn]
    exact contDiff_id.div (contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2)))
      (fun x => by positivity)

/-- From 1+n²x² ≥ 2n|x| we get |g_n(x)| ≤ 1/(2n). -/
lemma g_bound {n : ℕ} (hn : 1 ≤ n) (x : ℝ) : |g n x| ≤ 1/(2*n) := by
  have N : (0:ℝ) < n := by exact_mod_cast hn
  rw [g_pos hn, abs_div, abs_of_pos (show 0 < 1+(n:ℝ)^2*x^2 by positivity),
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg ((n:ℝ)*|x|-1), sq_abs x]

lemma g_deriv {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    deriv (g n) x = (1-(n:ℝ)^2*x^2)/(1+(n:ℝ)^2*x^2)^2 := by
  rw [g_pos hn]
  have d := (hasDerivAt_id x).div ((((hasDerivAt_id x).pow 2).const_mul ((n:ℝ)^2)).const_add 1)
    (show 1+(n:ℝ)^2*(id x)^2 ≠ 0 by positivity)
  refine d.deriv.trans ?_
  simp only [id, Pi.pow_apply]
  congr 1
  ring

/-- For x ≠ 0 the derivatives tend to 0. -/
lemma g_deriv_lim {x : ℝ} (hx : x ≠ 0) : Tendsto (fun n => deriv (g n) x) atTop (𝓝 0) := by
  have grow : Tendsto (fun n : ℕ => 1+(n:ℝ)^2*x^2) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (((tendsto_pow_atTop two_ne_zero).comp
      tendsto_natCast_atTop_atTop).atTop_mul_const (by positivity))
  refine squeeze_zero_norm' ?_ (tendsto_inv_atTop_zero.comp grow)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have p : 0 < 1+(n:ℝ)^2*x^2 := by positivity
  have q : 0 ≤ (n:ℝ)^2*x^2 := by positivity
  rw [g_deriv hn, Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos p 2), div_le_iff₀ (pow_pos p 2)]
  change _ ≤ (1+(n:ℝ)^2*x^2)⁻¹ * _
  rw [pow_two (1+(n:ℝ)^2*x^2), inv_mul_cancel_left₀ p.ne']
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- h_n(x) = sin(nx)/n, with h_0 = 0. -/
def h (n : ℕ) (x : ℝ) : ℝ := Real.sin (n*x)/n

lemma h_smooth (n : ℕ) : ContDiff ℝ ∞ (h n) := by unfold h; fun_prop

lemma h_bound {n : ℕ} (hn : 1 ≤ n) (x : ℝ) : |h n x| ≤ 1/n := by
  have N : (0:ℝ) < n := by exact_mod_cast hn
  rw [h, abs_div, abs_of_pos N]
  exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) N.le

lemma h_deriv {n : ℕ} (hn : 1 ≤ n) (x : ℝ) : deriv (h n) x = Real.cos (n*x) := by
  have N : (n:ℝ) ≠ 0 := by positivity
  have d := (((hasDerivAt_id x).const_mul (n:ℝ)).sin).div_const (n:ℝ)
  refine d.deriv.trans ?_
  simp only [id, mul_one]
  exact mul_div_cancel_right₀ _ N

/-- What is true: the derivatives converge uniformly on every bounded interval. -/
theorem trueForm (f : ℕ → ℝ → ℝ) (F G : ℝ → ℝ) (diff : ∀ n, Differentiable ℝ (f n))
    (cont : ∀ n, Continuous (D f n)) (sum : ∀ x, SumsTo f x (F x))
    (unif : ∀ u v : ℝ, TendstoUniformlyOn (partialSum (D f)) G atTop (Icc u v)) :
    Continuous G ∧ (∀ x, F x = F 0 + ∫ t in (0:ℝ)..x, G t) ∧ ∀ x, HasDerivAt F (G x) x := by
  have cp (N : ℕ) : Continuous (partialSum (D f) N) := by
    unfold partialSum; exact continuous_finsetSum _ fun n _ => cont n
  have cG : Continuous G := by
    rw [continuous_iff_continuousAt]
    intro x
    exact ((unif (x-1) (x+1)).continuousOn (.of_forall fun N => (cp N).continuousOn)).continuousAt
      (Icc_mem_nhds (by linarith) (by linarith))
  -- the integral of a partial sum is a partial sum of the integrals
  have ftc (N : ℕ) (x : ℝ) : ∫ t in (0:ℝ)..x, partialSum (D f) N t =
      partialSum f N x - partialSum f N 0 := by
    simp only [partialSum]
    rw [integral_finsetSum fun n _ => (cont n).intervalIntegrable _ _, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun n _ => integral_eq_sub_of_hasDerivAt
      (fun t _ => (diff n t).hasDerivAt) ((cont n).intervalIntegrable _ _)
  -- the uniform limit may be taken under the integral
  have lim (x : ℝ) : Tendsto (fun N => ∫ t in (0:ℝ)..x, partialSum (D f) N t) atTop
      (𝓝 (∫ t in (0:ℝ)..x, G t)) := by
    rw [Metric.tendsto_nhds]
    intro ε he
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (unif (min 0 x) (max 0 x))
      (ε/(|x|+1)) (by positivity)] with N hN
    rw [Real.dist_eq, ← integral_sub ((cp N).intervalIntegrable _ _) (cG.intervalIntegrable _ _)]
    have b := norm_integral_le_of_norm_le_const (a := 0) (b := x) (C := ε/(|x|+1))
      (f := fun t => partialSum (D f) N t - G t) (fun t ht => by
        rw [← dist_eq_norm, dist_comm]
        exact (hN t (uIoc_subset_uIcc ht)).le)
    rw [sub_zero, Real.norm_eq_abs] at b
    refine b.trans_lt ?_
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    linarith
  have formula (x : ℝ) : F x = F 0 + ∫ t in (0:ℝ)..x, G t := by
    have a := lim x
    simp only [ftc] at a
    have := tendsto_nhds_unique a ((sum x).sub (sum 0))
    linarith
  refine ⟨cG, formula, fun x => ?_⟩
  rw [show F = fun x => F 0 + ∫ t in (0:ℝ)..x, G t from funext formula]
  exact (integral_hasDerivAt_right (cG.intervalIntegrable _ _)
    (cG.stronglyMeasurableAtFilter _ _) cG.continuousAt).const_add _

/-- ana.second-proofs.false-termwise.witness. The counterexample, the worse one, and what is true. -/
theorem termwise : ¬ Claim ∧
    -- the first series
    ((∀ n, ContDiff ℝ ∞ (diffs g n)) ∧ (∀ N x, partialSum (diffs g) N x = g N x) ∧
      TendstoUniformly (partialSum (diffs g)) (fun _ => 0) atTop ∧
      (∀ x, x ≠ 0 → SumsTo (D (diffs g)) x 0) ∧ SumsTo (D (diffs g)) 0 1) ∧
    -- the second series
    ((∀ n, ContDiff ℝ ∞ (diffs h n)) ∧
      TendstoUniformly (partialSum (diffs h)) (fun _ => 0) atTop ∧
      (∀ N, 1 ≤ N → partialSum (D (diffs h)) N Real.pi = (-1)^N) ∧
      ¬ ∃ s, SumsTo (D (diffs h)) Real.pi s) ∧
    -- the true theorem
    ∀ (f : ℕ → ℝ → ℝ) (F G : ℝ → ℝ), (∀ n, Differentiable ℝ (f n)) →
      (∀ n, Continuous (D f n)) → (∀ x, SumsTo f x (F x)) →
      (∀ u v : ℝ, TendstoUniformlyOn (partialSum (D f)) G atTop (Icc u v)) →
      Continuous G ∧ (∀ x, F x = F 0 + ∫ t in (0:ℝ)..x, G t) ∧ ∀ x, HasDerivAt F (G x) x := by
  have gd (n : ℕ) : Differentiable ℝ (g n) := (g_smooth n).differentiable (by simp)
  have hd (n : ℕ) : Differentiable ℝ (h n) := (h_smooth n).differentiable (by simp)
  have h0 (x : ℝ) : h 0 x = 0 := by simp [h]
  have gs (n : ℕ) : ContDiff ℝ ∞ (diffs g n) := (g_smooth _).sub (g_smooth _)
  have gu : TendstoUniformly (partialSum (diffs g)) (fun _ => 0) atTop :=
    uniform g_zero fun n hn x => (g_bound hn x).trans (by
      have N : (0:ℝ) < n := by exact_mod_cast hn
      exact one_div_le_one_div_of_le N (by linarith))
  have g1 (x : ℝ) (hx : x ≠ 0) : SumsTo (D (diffs g)) x 0 := by
    simp only [SumsTo, partial_D g_zero gd]
    exact g_deriv_lim hx
  have g2 : SumsTo (D (diffs g)) 0 1 := by
    simp only [SumsTo, partial_D g_zero gd]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [g_deriv hn]; norm_num
  have hp (N : ℕ) (hN : 1 ≤ N) : partialSum (D (diffs h)) N Real.pi = (-1)^N := by
    rw [partial_D h0 hd, h_deriv hN, Real.cos_nat_mul_pi]
  refine ⟨fun claim => ?_, ⟨gs, partial_diffs g_zero, gu, g1, g2⟩,
    ⟨fun n => (h_smooth _).sub (h_smooth _), uniform h0 fun n hn => h_bound hn, hp, ?_⟩, trueForm⟩
  · have := claim (diffs g) (fun _ => 0) gs gu (differentiable_const 0) (fun x => by
      by_cases k : x = 0
      · exact ⟨1,k ▸ g2⟩
      · exact ⟨0,g1 x k⟩) 0
    rw [deriv_const] at this
    exact zero_ne_one (tendsto_nhds_unique this g2)
  · rintro ⟨s,hs⟩
    have a := hs.sub (hs.comp (tendsto_add_atTop_nat 1))
    rw [sub_self] at a
    obtain ⟨N,hN,k⟩ := (((Metric.tendsto_nhds.mp a) 1 one_pos).and (eventually_ge_atTop 1)).exists
    simp only [Function.comp_apply] at hN
    rw [hp N k, hp (N+1) (by omega), pow_succ, Real.dist_eq, sub_zero,
      show ((-1:ℝ)^N - (-1)^N * -1) = 2*(-1)^N by ring, abs_mul, abs_pow] at hN
    norm_num at hN

end Arche.Lessons.SecondProofs.Termwise
