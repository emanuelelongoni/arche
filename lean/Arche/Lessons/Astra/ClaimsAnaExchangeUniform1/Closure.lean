import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Tactic

namespace Arche.Lessons.Astra.ClaimsAnaExchangeUniform1.Closure

open Filter Topology Set

/-- A single late function supplies the bound. -/
theorem bounded (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ)
    (h : TendstoUniformly F f atTop) (b : ∀ n, ∃ M, ∀ x, |F n x| ≤ M) :
    ∃ B, ∀ x, |f x| ≤ B := by
  obtain ⟨n, hn⟩ := (Metric.tendstoUniformly_iff.mp h 1 zero_lt_one).exists
  obtain ⟨M, hM⟩ := b n
  refine ⟨M + 1, fun x => ?_⟩
  have hx := hn x
  rw [Real.dist_eq] at hx
  simpa [add_comm] using (abs_sub_le (f x) (F n x) 0).trans
    (add_le_add hx.le (by simpa using hM x : |F n x - 0| ≤ M))

/-- The clipped identity gives the pointwise counterexample. -/
theorem pointwise :
    let F (n : ℕ) (x : ℝ) := if |x| ≤ n then x else 0
    (∀ n, ∀ x, |F n x| ≤ n) ∧ (∀ x, Tendsto (fun n => F n x) atTop (𝓝 x)) ∧
      ¬ ∃ B : ℝ, ∀ x : ℝ, |x| ≤ B := by
  dsimp
  refine ⟨?_, ?_, ?_⟩
  · intro n x
    split_ifs with h
    · exact h
    · simp
  · intro x
    apply tendsto_const_nhds.congr'
    obtain ⟨N,hN⟩ := exists_nat_gt |x|
    filter_upwards [eventually_ge_atTop N] with n hn
    exact (ite_eq_left (hN.le.trans (Nat.cast_le.mpr hn))).symm
  · rintro ⟨B,h⟩
    linarith [h (B+1), le_abs_self (B+1)]

theorem two_pieces {S : Type*} (A B : Set S) (cover : A ∪ B = univ)
    (F : ℕ → S → ℝ) (f : S → ℝ) (hA : TendstoUniformlyOn F f atTop A)
    (hB : TendstoUniformlyOn F f atTop B) : TendstoUniformly F f atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.mp hA ε hε)
  obtain ⟨M,hM⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.mp hB ε hε)
  filter_upwards [eventually_ge_atTop (max N M)] with n hn x
  have hx : x ∈ A ∪ B := by rw [cover]; trivial
  exact hx.elim (hN n ((le_max_left _ _).trans hn) x) (hM n ((le_max_right _ _).trans hn) x)

theorem product :
    let F (n : ℕ) (x : ℝ) := x + 1 / n
    TendstoUniformly F (fun x => x) atTop ∧
      ¬ TendstoUniformly (fun n x => F n x * F n x) (fun x => x * x) atTop := by
  intro F
  constructor
  · apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    filter_upwards [(tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
      (gt_mem_nhds hε)] with n hn x
    simpa [F, Real.dist_eq, abs_of_nonneg (show (0:ℝ) ≤ 1/n by positivity)] using hn
  · intro h
    obtain ⟨n,hn,hn'⟩ := ((Metric.tendstoUniformly_iff.mp h 2 (by norm_num)).and
      (eventually_gt_atTop 0)).exists
    have e := hn n
    rw [Real.dist_eq, abs_lt] at e
    have pos : 0 < (n : ℝ) := by exact_mod_cast hn'
    have key : F n n * F n n - (n : ℝ) * n = 2 + 1 / (n:ℝ)^2 := by
      unfold F
      field_simp
      ring
    linarith [show (0:ℝ) < 1 / (n:ℝ)^2 by positivity]

/-- Uniform convergence on every member of this countable cover is insufficient. -/
theorem countable_cover :
    let A (k : ℕ) := Icc (0:ℝ) (1 - 1/k)
    let F (n : ℕ) (x : ℝ) := x^n
    (⋃ k > 0, A k) = Ico 0 1 ∧
    (∀ k > 0, TendstoUniformlyOn F (fun _ => 0) atTop (A k)) ∧
    ¬ TendstoUniformlyOn F (fun _ => 0) atTop (Ico 0 1) := by
  intro A F
  have lim : Tendsto (fun k : ℕ => 1 - 1/(k:ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub tendsto_one_div_atTop_nhds_zero_nat
  have bounds (k : ℕ) (hk : k > 0) : 1 - 1/(k:ℝ) ∈ Ico (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr (one_div_le_one_div_of_le zero_lt_one
      (show (1:ℝ) ≤ k by exact_mod_cast hk) |>.trans (by norm_num)), by
      exact sub_lt_self _ (by positivity)⟩
  refine ⟨?_, ?_, ?_⟩
  · ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨k,hk,hx⟩
      exact ⟨hx.1, hx.2.trans_lt (bounds k hk).2⟩
    · intro hx
      obtain ⟨k,hk,h⟩ := ((eventually_gt_atTop 0).and
        (lim.eventually (lt_mem_nhds hx.2))).exists
      exact ⟨k,hk,hx.1,h.le⟩
  · intro k hk
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (bounds k hk).1 (bounds k hk).2
    filter_upwards [h.eventually (gt_mem_nhds hε)] with n hn x hx
    rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (pow_nonneg hx.1 n)]
    exact (pow_le_pow_left₀ hx.1 hx.2 n).trans_lt hn
  · intro h
    obtain ⟨n,hn⟩ := (Metric.tendstoUniformlyOn_iff.mp h (1/2) (by norm_num)).exists
    obtain ⟨k,hk,hk'⟩ := ((eventually_gt_atTop 0).and ((lim.pow n).eventually
      (lt_mem_nhds (show (1:ℝ)/2 < 1^n by norm_num)))).exists
    have e := hn _ (bounds k hk)
    rw [Real.dist_eq, zero_sub, abs_neg] at e
    exact (not_lt_of_ge (le_abs_self _)) (e.trans hk')

theorem sums (F G : ℕ → ℝ → ℝ) (f g : ℝ → ℝ)
    (hF : TendstoUniformly F f atTop) (hG : TendstoUniformly G g atTop) :
    TendstoUniformly (fun n x => F n x + G n x) (fun x => f x + g x) atTop :=
  hF.add hG

theorem bounded_products (F G : ℕ → ℝ → ℝ) (f g : ℝ → ℝ)
    (hF : TendstoUniformly F f atTop) (hG : TendstoUniformly G g atTop)
    (bf : ∃ M, ∀ x, |f x| ≤ M) (bg : ∃ N, ∀ x, |g x| ≤ N) :
    TendstoUniformly (fun n x => F n x * G n x) (fun x => f x * g x) atTop := by
  obtain ⟨M, hM⟩ := bf
  obtain ⟨N, hN⟩ := bg
  have hm := (abs_nonneg _).trans (hM 0)
  have hn := (abs_nonneg _).trans (hN 0)
  let C := M + N + 1
  have hc : 0 < C := by unfold C; positivity
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  have hd : 0 < ε / C := by positivity
  filter_upwards [Metric.tendstoUniformly_iff.mp hF (ε/C) hd,
    Metric.tendstoUniformly_iff.mp hG (ε/C) hd,
    Metric.tendstoUniformly_iff.mp hF 1 zero_lt_one] with n a b c x
  have ax := a x
  have bx := b x
  have cx := c x
  rw [Real.dist_eq] at ax bx cx ⊢
  have d : |F n x| ≤ M + 1 := by
    rw [abs_sub_comm] at cx
    simpa [add_comm] using (abs_sub_le (F n x) (f x) 0).trans
      (add_le_add cx.le (by simpa using hM x : |f x - 0| ≤ M))
  rw [show f x * g x - F n x * G n x =
    (f x - F n x) * g x + F n x * (g x - G n x) by ring]
  apply lt_of_le_of_lt (abs_add_le _ _)
  rw [abs_mul, abs_mul]
  calc
    _ ≤ ε/C * N + (M+1) * |g x - G n x| :=
      add_le_add (mul_le_mul ax.le (hN x) (abs_nonneg _) hd.le)
        (mul_le_mul_of_nonneg_right d (abs_nonneg _))
    _ < ε/C * N + (M+1) * (ε/C) := by gcongr
    _ = ε := by
      rw [mul_comm (M+1), ← mul_add, show N + (M+1) = C by unfold C; ring]
      exact div_mul_cancel₀ _ hc.ne'

end Arche.Lessons.Astra.ClaimsAnaExchangeUniform1.Closure
