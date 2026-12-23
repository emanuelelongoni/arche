import Mathlib

open Filter Finset Topology
noncomputable section
namespace Arche.Lessons.Tauberian.Cesaro

def partialS (a : ℕ → ℂ) (n : ℕ) := ∑ i ∈ range (n+1), a i
def mean (a : ℕ → ℂ) (n : ℕ) := (n:ℝ)⁻¹ • ∑ i ∈ range n, partialS a i
def w (x : ℝ) (n : ℕ) := ((n:ℝ)+1)*x^n

lemma weights {x : ℝ} (p : 0 ≤ x) (q : x < 1) :
    HasSum (w x) (1/(1-x)^2) := by
  unfold w
  simpa using hasSum_choose_mul_geometric_of_norm_lt_one 1
    (r := x) (by simpa [Real.norm_eq_abs, abs_of_nonneg p])

lemma difference (a : ℕ → ℂ) (x : ℝ) (z : ℂ)
    (h : HasSum (fun n => x^n • partialS a n) z) :
    HasSum (fun n => x^n • a n) ((1-x) • z) := by
  apply (hasSum_nat_add_iff' 1).mp
  have t := ((hasSum_nat_add_iff' 1).mpr h).sub (h.const_smul x)
  convert t using 1
  · funext n
    simp only [partialS, sum_range_succ _ (n+1), pow_succ, mul_comm (x^n),
      mul_smul, smul_add]
    abel
  · simp [partialS, sub_smul]
    abel

lemma series (u : ℕ → ℂ) (s : ℂ) (h : Tendsto u atTop (𝓝 s))
    {x : ℝ} (p : 0 ≤ x) (q : x < 1) : Summable (fun n => w x n • u n) := by
  obtain ⟨B,hB⟩ := h.norm.bddAbove_range
  apply Summable.of_norm_bounded ((weights p q).summable.mul_right B)
  intro n
  have hw : 0 ≤ w x n := by unfold w; positivity
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hw]
  exact mul_le_mul_of_nonneg_left (hB ⟨n,rfl⟩) hw

lemma weightedLimit (u : ℕ → ℂ) (s : ℂ) (h : Tendsto u atTop (𝓝 s)) :
    Tendsto (fun x : ℝ => (1-x)^2 • ∑' n, w x n • u n) (𝓝[<] 1) (𝓝 s) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have e : 0 < ε/2 := by positivity
  obtain ⟨m,hm⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 h _ e)
  let H (x : ℝ) := ∑ i ∈ range m, w x i • (u i - s)
  have hc : Continuous (fun x : ℝ => (1-x)^2 • H x) := by unfold H w; fun_prop
  have ht : Tendsto (fun x : ℝ => (1-x)^2 • H x) (𝓝[<] 1) (𝓝 0) := by
    simpa using hc.continuousWithinAt (x := 1) (s := Set.Iio 1) |>.tendsto
  filter_upwards [Metric.tendsto_nhds.1 ht _ e, self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with x hH q p
  change x < 1 at q
  change 0 < x at p
  rw [dist_zero_right] at hH
  have hw (n : ℕ) : 0 ≤ w x n := by unfold w; positivity
  have g := weights p.le q
  have D : HasSum (fun n => w x n • (u n - s))
      ((∑' n, w x n • u n) - (1/(1-x)^2) • s) := by
    simpa only [smul_sub] using (series u s h p.le q).hasSum.sub (g.smul_const s)
  have tail := (hasSum_nat_add_iff' m).mpr D
  have G := (hasSum_nat_add_iff' m).mpr (g.mul_right (ε/2))
  have b := tail.norm_le_of_bounded G (by
    intro i
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw _)]
    exact mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact (hm _ (by omega)).le) (hw _))
  have r : 0 < (1-x)^2 := pow_pos (sub_pos.mpr q) _
  rw [dist_eq_norm]
  have id : (1-x)^2 • ((∑' n, w x n • u n) - (1/(1-x)^2) • s) =
      (1-x)^2 • (∑' n, w x n • u n) - s := by
    rw [smul_sub, smul_smul, mul_one_div_cancel r.ne', one_smul]
  rw [← id]
  generalize (∑' n, w x n • u n) - (1/(1-x)^2) • s = z at *
  have B : ‖(1-x)^2 • (z - H x)‖ ≤ ε/2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg r.le]
    apply (mul_le_mul_of_nonneg_left b r.le).trans
    apply (mul_le_mul_of_nonneg_left (sub_le_self _ (sum_nonneg fun i _ =>
      mul_nonneg (hw i) e.le)) r.le).trans
    rw [← mul_assoc, mul_one_div_cancel r.ne', one_mul]
  have A := norm_add_le ((1-x)^2 • (z-H x)) ((1-x)^2 • H x)
  rw [← smul_add, sub_add_cancel] at A
  linarith

/-- ana.tauberian.cesaro.proof — two coefficient differences and the Cesàro implication. -/
theorem frobenius (a : ℕ → ℂ) (s : ℂ) :
    (Tendsto (mean a) atTop (𝓝 s) →
      (∀ x : ℝ, 0 ≤ x → x < 1 → Summable (fun n => a n * (x:ℂ)^n)) ∧
      Tendsto (fun x : ℝ => ∑' n, a n * (x:ℂ)^n) (𝓝[<] 1) (𝓝 s)) ∧
    (Tendsto (partialS a) atTop (𝓝 s) → Tendsto (mean a) atTop (𝓝 s)) := by
  refine ⟨fun h => ?_, fun h => h.cesaro_smul⟩
  let u (n : ℕ) := mean a (n+1)
  have t : Tendsto u atTop (𝓝 s) := (tendsto_add_atTop_iff_nat 1).mpr h
  have formula (x : ℝ) (p : 0 ≤ x) (q : x < 1) :
      HasSum (fun n => a n * (x:ℂ)^n) ((1-x)^2 • ∑' n, w x n • u n) := by
    have H : HasSum (fun n => x^n • partialS (partialS a) n) (∑' n, w x n • u n) := by
      convert (series u s t p q).hasSum using 1
      funext n
      unfold u mean w
      rw [smul_smul, Nat.cast_add, Nat.cast_one, mul_comm ((n:ℝ)+1),
        mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
      rfl
    rw [sq, mul_smul]
    convert difference a x _ (difference (partialS a) x _ H) using 1
    funext n
    rw [Complex.real_smul, Complex.ofReal_pow, mul_comm]
  refine ⟨fun x p q => (formula x p q).summable, (weightedLimit u s t).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with x q p
  exact (formula x (le_of_lt p) q).tsum_eq.symm

end Arche.Lessons.Tauberian.Cesaro
