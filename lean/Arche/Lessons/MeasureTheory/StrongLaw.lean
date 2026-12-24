import Mathlib
open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Topology
namespace Arche.Lessons.MeasureTheory.StrongLaw

set_option maxHeartbeats 750000
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
local notation "E[" f "]" => ∫ x, (f) x ∂μ

private lemma power {f : Ω → ℝ} (hf : MemLp f 4 μ) (k : ℕ) (hk : k ≤ 4) :
    Integrable (f ^ k) μ := by
  by_cases e : k = 0
  · simp [e, Pi.one_def]
  have h := (hf.mono_exponent (show (k : ℝ≥0∞) ≤ 4 by exact_mod_cast hk)).integrable_norm_pow e
  exact h.mono' ((continuous_id.pow k).comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (Eventually.of_forall fun x => by simp [norm_pow])

private lemma expand {f g : Ω → ℝ} (hf : MemLp f 4 μ) (hg : MemLp g 4 μ)
    (h : IndepFun f g μ) (ef : E[f] = 0) (eg : E[g] = 0) :
    E[(f+g)^2] = E[f^2] + E[g^2] ∧
    E[(f+g)^4] = E[f^4] + 6 * (E[f^2] * E[g^2]) + E[g^4] := by
  have ind (i j : ℕ) : IndepFun (f^i) (g^j) μ :=
    h.comp (φ := fun x : ℝ => x^i) (ψ := fun x : ℝ => x^j)
      (by fun_prop) (by fun_prop)
  have mix (i j : ℕ) (a : i ≤ 4) (b : j ≤ 4) :=
    (ind i j).integrable_mul (power hf i a) (power hg j b)
  have fact (i j : ℕ) := (ind i j).integral_mul_eq_mul_integral
    ((continuous_id.pow i).comp_aestronglyMeasurable hf.aestronglyMeasurable) ((continuous_id.pow j).comp_aestronglyMeasurable hg.aestronglyMeasurable)
  constructor
  · rw [show (f+g)^2 = f^2 + (2:ℝ) • (f^1*g^1) + g^2 by
          ext; simp [Pi.smul_apply]; ring,
        integral_add' ((power hf 2 (by decide)).add ((mix 1 1 (by decide) (by decide)).smul (2:ℝ)))
          (power hg 2 (by decide)),
        integral_add' (power hf 2 (by decide)) ((mix 1 1 (by decide) (by decide)).smul (2:ℝ))]
    simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul]
    rw [fact 1 1]; simp [eg]
  · have a := (power hf 4 le_rfl).add ((mix 3 1 (by decide) (by decide)).smul (4:ℝ))
    have b := a.add ((mix 2 2 (by decide) (by decide)).smul (6:ℝ))
    have c := b.add ((mix 1 3 (by decide) (by decide)).smul (4:ℝ))
    rw [show (f+g)^4 = f^4 + (4:ℝ) • (f^3*g^1) + (6:ℝ) • (f^2*g^2) +
          (4:ℝ) • (f^1*g^3) + g^4 by ext; simp [Pi.smul_apply]; ring,
        integral_add' c (power hg 4 le_rfl),
        integral_add' b ((mix 1 3 (by decide) (by decide)).smul (4:ℝ)),
        integral_add' a ((mix 2 2 (by decide) (by decide)).smul (6:ℝ)),
        integral_add' (power hf 4 le_rfl) ((mix 3 1 (by decide) (by decide)).smul (4:ℝ))]
    simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul]
    rw [fact 3 1, fact 2 2, fact 1 3]
    simp [ef,eg]

private lemma moments {Y : ℕ → Ω → ℝ} {C : ℝ} (hc : 0 ≤ C)
    (hi : iIndepFun Y μ) (hm : ∀ i, Measurable (Y i)) (hp : ∀ i, MemLp (Y i) 4 μ)
    (hz : ∀ i, E[Y i] = 0) (hb : ∀ i, E[(Y i)^4] ≤ C) (n : ℕ) :
    let S := ∑ i ∈ Finset.range n, Y i
    E[S] = 0 ∧ E[S^2] ≤ n * Real.sqrt C ∧ E[S^4] ≤ 3*C*n^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    let S := ∑ i ∈ Finset.range n, Y i
    have hs : MemLp S 4 μ := by
      simpa [S, ← Finset.sum_apply] using memLp_finsetSum (Finset.range n) (fun i _ => hp i)
    have pair := expand hs (hp n) (hi.indepFun_finsetSum_of_notMem hm
      (Finset.notMem_range_self)) ih.1 (hz n)
    have cs : E[(Y n)^2] ≤ Real.sqrt C := by
      apply Real.le_sqrt_of_sq_le
      have j := (Even.convexOn_pow (𝕜 := ℝ) (show Even 2 by decide)).map_integral_le
        (by fun_prop) isClosed_univ (Eventually.of_forall fun _ => trivial)
        (power (hp n) 2 (by decide)) (by
          change Integrable (((Y n)^2)^2) μ
          rw [← pow_mul]; exact power (hp n) 4 le_rfl)
      refine le_trans j ?_
      simpa [← pow_mul] using hb n
    rw [Finset.sum_range_succ]
    refine ⟨?_,?_,?_⟩
    · rw [integral_add' (hs.integrable (by norm_num)) ((hp n).integrable (by norm_num)),
        ih.1,hz]; simp
    · rw [pair.1]; push_cast; linarith [ih.2.1]
    · have cross := mul_le_mul ih.2.1 cs
        (integral_nonneg (fun x => sq_nonneg (Y n x))) (by positivity)
      rw [mul_assoc, Real.mul_self_sqrt hc] at cross
      rw [pair.2]; push_cast; linarith [ih.2.2,hb n]


private lemma converge {S : ℕ → Ω → ℝ} {C : ℝ} (hc : 0 ≤ C)
    (hp : ∀ n, MemLp (S n) 4 μ) (hb : ∀ n, E[(S n)^4] ≤ 3*C*n^2) :
    ∀ᵐ x ∂μ, Tendsto (fun n : ℕ => S n x / n) atTop (𝓝 0) := by
  let F := fun n (x : Ω) => (S n x / (n:ℝ))^4
  have int (n) : Integrable (F n) μ := by
    simp only [F, div_pow]
    exact (power (hp n) 4 le_rfl).div_const _
  have bound (n) : E[F n] ≤ 3*C*(1/(n:ℝ)^2) := by
    simp only [F, div_pow, integral_div]
    refine (div_le_div_of_nonneg_right (hb n) (by positivity : 0 ≤ (n:ℝ)^4)).trans ?_
    by_cases h : n = 0
    · simp [h]
    · apply le_of_eq; field_simp
  have sm := ((Real.summable_one_div_nat_pow (p := 2)).mpr (by decide)).mul_left (3*C)
  have nn (n) : 0 ≤ᵐ[μ] F n := Eventually.of_forall fun x => by
    change 0 ≤ (_:ℝ)^4; positivity
  have meas (n) := (int n).aemeasurable.ennreal_ofReal
  have fin : (∫⁻ x, ∑' n, ENNReal.ofReal (F n x) ∂μ) < ∞ := by
    rw [lintegral_tsum meas]
    refine lt_of_le_of_lt (tsum_le_tsum (g := fun n : ℕ =>
      ENNReal.ofReal (3*C*(1/(n:ℝ)^2))) fun n => ?_) ?_
    · rw [← ofReal_integral_eq_lintegral_ofReal (int n) (nn n)]
      exact ENNReal.ofReal_le_ofReal (bound n)
    · rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) sm]
      exact ENNReal.ofReal_lt_top
  filter_upwards [ae_lt_top' (AEMeasurable.tsum meas) fin.ne] with x hx
  have t := (ENNReal.tendsto_toReal (by simp : (0:ℝ≥0∞) ≠ ∞)).comp
    (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx.ne)
  have t4 : Tendsto (fun n : ℕ => (S n x / n)^4) atTop (𝓝 0) := by
    have pos (z : ℝ) : 0 ≤ z^4 := by positivity
    simpa [Function.comp_def, F, ENNReal.toReal_ofReal (pos _)] using t
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa [abs_div, show ∀ z : ℝ, z^4 = (z^2)^2 by intro z; ring,Real.norm_eq_abs, Real.sqrt_sq_eq_abs] using t4.sqrt.sqrt

/-- ana.measure.strong-law.proof -/
theorem averages {X : ℕ → Ω → ℝ} {m M : ℝ} (hi : iIndepFun X μ)
    (hm : ∀ i, Measurable (X i)) (hp : ∀ i, MemLp (X i) 4 μ)
    (he : ∀ i, E[X i] = m) (hb : ∀ i, E[(X i)^4] ≤ M) :
    ∀ᵐ x ∂μ, Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, X i x) / n) atTop (𝓝 m) := by
  let Y := fun i x => X i x - m
  have ym (i) : Measurable (Y i) := (hm i).sub measurable_const
  have yp (i) : MemLp (Y i) 4 μ := (hp i).sub (memLp_const m)
  have yi : iIndepFun Y μ := hi.comp (fun _ x => x-m) (by intros; fun_prop)
  have yz (i) : E[Y i] = 0 := by
    simp [Y, integral_sub ((hp i).integrable (by norm_num)) (integrable_const m),he]
  have cv := Even.convexOn_pow (𝕜 := ℝ) (show Even 4 by decide)
  have jm : m^4 ≤ M := by
    rw [← he 0]
    exact (cv.map_integral_le (by fun_prop) isClosed_univ
      (Eventually.of_forall fun _ => trivial) ((hp 0).integrable (by norm_num))
      (power (hp 0) 4 le_rfl)).trans (hb 0)
  have yb (i) : E[(Y i)^4] ≤ 16*M := by
    have e := integral_mono (power (yp i) 4 le_rfl)
      (((power (hp i) 4 le_rfl).add (integrable_const (m^4))).const_mul (8:ℝ))
      (fun x => by
        change (X i x - m)^4 ≤ 8*(X i x ^4 + m^4)
        have h := cv.2 (mem_univ (X i x)) (mem_univ (-m))
          (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
        simp only [smul_eq_mul] at h
        linarith)
    rw [integral_const_mul, integral_add' (power (hp i) 4 le_rfl) (integrable_const _),
      integral_const] at e
    simp only [probReal_univ,one_smul] at e
    linarith [hb i]
  have hc : 0 ≤ 16*M := by have : 0 ≤ M := le_trans (by positivity) jm; positivity
  let S := fun n => ∑ i ∈ Finset.range n, Y i
  have sp (n) : MemLp (S n) 4 μ := by
    simpa [S, ← Finset.sum_apply] using memLp_finsetSum (Finset.range n) (fun i _ => yp i)
  filter_upwards [converge hc sp (fun n => (moments hc yi ym yp yz yb n).2.2)] with x hx
  apply (show Tendsto (fun n : ℕ => S n x / n + m) atTop (𝓝 m) by
    simpa using hx.add_const m).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp [S,Y,Finset.sum_apply,Finset.sum_sub_distrib]
  field_simp
  ring
