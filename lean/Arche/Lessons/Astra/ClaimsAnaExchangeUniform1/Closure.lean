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
    exact (if_pos (hN.le.trans (Nat.cast_le.mpr hn))).symm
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

end Arche.Lessons.Astra.ClaimsAnaExchangeUniform1.Closure
