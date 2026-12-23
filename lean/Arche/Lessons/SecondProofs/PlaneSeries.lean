import Arche.Lessons.SecondProofs.LevySteinitz
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.PSeries
import Mathlib.Tactic

noncomputable section

namespace Arche.Lessons.SecondProofs.PlaneSeries

open Filter Finset Real
open scoped Topology RealInnerProductSpace

/-- The plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The series with the terms `(-1)^(n+1) (1/n, b n)`. Index zero is the first term, so the sign is
`(-1)^n` and the number `n` of the text is `n+1` here. -/
def X (b : ℕ → ℝ) (n : ℕ) : Plane := (-1:ℝ) ^ n • !₂[1 / ((n:ℝ)+1), b n]

/-- The first series. -/
def x : ℕ → Plane := X (fun n => 1 / ((n:ℝ)+1) ^ 2)
/-- The second series. -/
def z : ℕ → Plane := X (fun n => 1 / √((n:ℝ)+1))

lemma inner_X (b : ℕ → ℝ) (n : ℕ) (y : Plane) :
    |⟪X b n, y⟫| = |y 0 / ((n:ℝ)+1) + y 1 * b n| := by
  have e : ⟪X b n, y⟫ = (-1) ^ n * (y 0 / ((n:ℝ)+1) + y 1 * b n) := by
    simp [X, inner_smul_left, PiLp.inner_apply, Fin.sum_univ_two]
    ring
  rw [e, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

/-- Both coordinates converge by the test of Dirichlet (here its alternating case). -/
lemma converges {b : ℕ → ℝ} (hb : Antitone b) (h0 : Tendsto b atTop (𝓝 0)) :
    ∃ S : Plane, Tendsto (fun n => ∑ i ∈ range n, X b i) atTop (𝓝 S) ∧
      Tendsto (fun n => ∑ i ∈ range n, (-1:ℝ) ^ i * b i) atTop (𝓝 (S 1)) := by
  have ha : Antitone (fun n : ℕ => 1 / ((n:ℝ)+1)) := fun m n h => by
    have : (m:ℝ) ≤ n := by exact_mod_cast h
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  obtain ⟨s, hs⟩ := ha.tendsto_alternating_series_of_tendsto_zero
    tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨t, ht⟩ := hb.tendsto_alternating_series_of_tendsto_zero h0
  refine ⟨!₂[s, t], ?_, by simpa using ht⟩
  have e : (fun n => ∑ i ∈ range n, X b i) = fun n => (!₂[∑ i ∈ range n, (-1:ℝ) ^ i * (1 / ((i:ℝ)+1)),
      ∑ i ∈ range n, (-1:ℝ) ^ i * b i] : Plane) := by
    funext n
    ext j
    fin_cases j <;> simp [X]
  rw [e]
  refine ((PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).tendsto _).comp (tendsto_pi_nhds.mpr ?_)
  intro j
  fin_cases j
  · simpa using hs
  · simpa using ht

/-- Comparison with the harmonic series. -/
lemma infinite {f : ℕ → ℝ} {c : ℝ} (hc : 0 < c) (h : ∀ᶠ n : ℕ in atTop, c / ((n:ℝ)+1) ≤ f n) :
    ¬ Summable f := by
  intro hf
  obtain ⟨K, hK⟩ := h.exists_forall_of_atTop
  have h1 : Summable (fun n : ℕ => c / (((n+K : ℕ):ℝ)+1)) :=
    Summable.of_nonneg_of_le (fun n => by positivity) (fun n => hK (n+K) (by omega))
      ((summable_nat_add_iff K).mpr hf)
  have h2 := (summable_nat_add_iff (f := fun n : ℕ => c / ((n:ℝ)+1)) K).mp h1
  have h3 : Summable (fun n : ℕ => 1 / (((n+1 : ℕ):ℝ))) :=
    (h2.mul_left c⁻¹).congr (fun n => by push_cast; field_simp)
  exact not_summable_one_div_natCast ((summable_nat_add_iff 1).mp h3)

/-! ### The first series -/

lemma squares : Summable (fun n : ℕ => 1 / ((n:ℝ)+1) ^ 2) := by
  have h := (summable_nat_add_iff 1).mpr (summable_one_div_nat_pow.mpr one_lt_two)
  exact h.congr (fun n => by push_cast; rfl)

/-- The directions of absolute convergence of the first series. -/
lemma gammaFirst (y : Plane) : Summable (fun n => |⟪x n, y⟫|) ↔ y 0 = 0 := by
  simp only [x, inner_X]
  constructor
  · intro h
    by_contra p
    have p' : 0 < |y 0| := abs_pos.mpr p
    refine infinite (c := |y 0| / 2) (by positivity) ?_ h
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * |y 1| / |y 0|)] with n hn
    have np : (0:ℝ) < n + 1 := by positivity
    rw [div_le_iff₀ p'] at hn
    have small : |y 1 * (1 / ((n:ℝ)+1) ^ 2)| ≤ |y 0| / 2 / (n+1) := by
      rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 / ((n:ℝ)+1) ^ 2), mul_one_div,
        div_le_div_iff₀ (by positivity) np]
      nlinarith
    have tri := abs_sub_abs_le_abs_sub (y 0 / ((n:ℝ)+1)) (-(y 1 * (1 / ((n:ℝ)+1) ^ 2)))
    rw [abs_neg, sub_neg_eq_add, abs_div, abs_of_pos np] at tri
    have : |y 0| / 2 / ((n:ℝ)+1) = |y 0| / (n+1) - |y 0| / 2 / (n+1) := by ring
    linarith
  · intro h
    simp only [h, zero_div, zero_add, abs_mul]
    refine (squares.mul_left |y 1|).congr (fun n => ?_)
    rw [abs_of_pos (by positivity : (0:ℝ) < 1 / ((n:ℝ)+1) ^ 2)]

/-- The orthogonal complement is the horizontal axis. -/
lemma perpFirst (w : Plane) : (∀ y : Plane, Summable (fun n => |⟪x n, y⟫|) → ⟪w, y⟫ = 0) ↔ w 1 = 0 := by
  simp only [gammaFirst]
  constructor
  · intro h
    simpa [PiLp.inner_apply, Fin.sum_univ_two] using h !₂[0, 1] (by simp)
  · intro h y hy
    simp [PiLp.inner_apply, Fin.sum_univ_two, h, hy]

/-- The second coordinate: subtract the terms with an even number twice. -/
lemma alternatingSquares : HasSum (fun n : ℕ => (-1:ℝ) ^ n * (1 / ((n:ℝ)+1) ^ 2)) (π ^ 2 / 12) := by
  have all : HasSum (fun n : ℕ => 1 / ((n:ℝ)+1) ^ 2) (π ^ 2 / 6) := by
    have h := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
    simpa using h
  have even : HasSum (fun n : ℕ => if Odd n then 1 / ((n:ℝ)+1) ^ 2 else 0) (1/4 * (π ^ 2 / 6)) := by
    have inj : Function.Injective (fun m : ℕ => 2 * m + 1) := fun a b h => by simpa using h
    rw [← inj.hasSum_iff (fun n hn => ite_eq_right (fun ⟨m, hm⟩ => hn ⟨m, hm.symm⟩))]
    refine (all.mul_left (1/4)).congr_fun (fun m => ?_)
    simp only [Function.comp, odd_two_mul_add_one, ite_true]
    push_cast
    field_simp
    ring
  have h := all.sub (even.mul_left 2)
  rw [show π ^ 2 / 6 - 2 * (1/4 * (π ^ 2 / 6)) = π ^ 2 / 12 by ring] at h
  refine h.congr_fun (fun n => ?_)
  by_cases hn : Odd n
  · simp only [hn, hn.neg_one_pow, ite_true]; ring
  · simp only [hn, (Nat.not_odd_iff_even.mp hn).neg_one_pow, ite_false]; ring

/-! ### The second series -/

/-- No direction of absolute convergence for the second series. -/
lemma gammaSecond (y : Plane) : Summable (fun n => |⟪z n, y⟫|) ↔ y = 0 := by
  simp only [z, inner_X]
  constructor
  · intro h
    have q : y 1 = 0 := by
      by_contra q
      have q' : 0 < |y 1| := abs_pos.mpr q
      refine infinite (c := |y 1| / 2) (by positivity) ?_ h
      filter_upwards [(tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
        (2 * |y 0| / |y 1|)] with n hn
      have np : (0:ℝ) < n + 1 := by positivity
      set r := √((n:ℝ)+1) with hr
      have rp : 0 < r := sqrt_pos.mpr np
      have r2 : r * r = n + 1 := mul_self_sqrt np.le
      have r1 : 1 ≤ r := one_le_sqrt.mpr (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])
      have hn : 2 * |y 0| ≤ r * |y 1| := by
        rw [← div_le_iff₀ q']
        exact hn.trans (sqrt_le_sqrt (by linarith))
      -- the estimate of the text, with the square root
      have lower : |y 1| / 2 / r ≤ |y 0 / ((n:ℝ)+1) + y 1 * (1 / r)| := by
        have small : |y 0 / ((n:ℝ)+1)| ≤ |y 1| / 2 / r := by
          rw [abs_div, abs_of_pos np, ← r2, div_le_div_iff₀ (by positivity) rp]
          nlinarith
        have tri := abs_sub_abs_le_abs_sub (y 1 * (1 / r)) (-(y 0 / ((n:ℝ)+1)))
        rw [abs_neg, sub_neg_eq_add, abs_mul, abs_of_pos (by positivity : 0 < 1 / r),
          add_comm (y 1 * _)] at tri
        have : |y 1| / 2 / r = |y 1| * (1 / r) - |y 1| / 2 / r := by ring
        linarith
      refine le_trans ?_ lower
      exact div_le_div_of_nonneg_left (by positivity) rp (by nlinarith)
    have p : y 0 = 0 := by
      by_contra p
      have p' : 0 < |y 0| := abs_pos.mpr p
      refine infinite p' (Eventually.of_forall (fun n => ?_)) h
      rw [q, zero_mul, add_zero, abs_div, abs_of_pos (by positivity : (0:ℝ) < (n:ℝ)+1)]
    ext j
    fin_cases j
    · exact p
    · exact q
  · rintro rfl
    simp

/-- ana.second-proofs.eg-two-series-in-the-plane. For the first series: it converges, `Γ` is the
vertical axis, `Γ^⊥` the horizontal axis, and the sums of the rearrangements are the points of the
horizontal line with the second coordinate `π²/12`. For the second series: it converges, `Γ` is
zero, and every point of the plane is the sum of a rearrangement. -/
theorem planeSeries :
    ((∃ S, Tendsto (fun n => ∑ i ∈ range n, x i) atTop (𝓝 S)) ∧
      {y : Plane | Summable (fun n => |⟪x n, y⟫|)} = {y | y 0 = 0} ∧
      {w : Plane | ∀ y : Plane, Summable (fun n => |⟪x n, y⟫|) → ⟪w, y⟫ = 0} = {w | w 1 = 0} ∧
      {S' | ∃ σ : Equiv.Perm ℕ, Tendsto (fun n => ∑ i ∈ range n, x (σ i)) atTop (𝓝 S')} =
        {S' | S' 1 = π ^ 2 / 12}) ∧
    ((∃ S, Tendsto (fun n => ∑ i ∈ range n, z i) atTop (𝓝 S)) ∧
      {y : Plane | Summable (fun n => |⟪z n, y⟫|)} = {0} ∧
      ∀ S' : Plane, ∃ σ : Equiv.Perm ℕ,
        Tendsto (fun n => ∑ i ∈ range n, z (σ i)) atTop (𝓝 S')) := by
  constructor
  · obtain ⟨S, hS, h1⟩ := converges (b := fun n => 1 / ((n:ℝ)+1) ^ 2) (fun m n h => by
      have : (m:ℝ) ≤ n := by exact_mod_cast h
      exact one_div_le_one_div_of_le (by positivity) (by gcongr)) squares.tendsto_atTop_zero
    have value : S 1 = π ^ 2 / 12 :=
      tendsto_nhds_unique h1 alternatingSquares.tendsto_sum_nat
    refine ⟨⟨S, hS⟩, Set.ext gammaFirst, Set.ext perpFirst, ?_⟩
    rw [(LevySteinitz.levySteinitz one_le_two x S hS).2]
    ext S'
    simp only [Set.mem_ofPred_eq, perpFirst]
    constructor
    · rintro ⟨w, hw, rfl⟩
      simp [hw, value]
    · intro h
      exact ⟨S' - S, by simp [h, value], by abel⟩
  · have lim : Tendsto (fun n : ℕ => 1 / √((n:ℝ)+1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop))
    obtain ⟨S, hS, -⟩ := converges (b := fun n => 1 / √((n:ℝ)+1)) (fun m n h => by
      have : (m:ℝ) ≤ n := by exact_mod_cast h
      exact one_div_le_one_div_of_le (by positivity) (by gcongr)) lim
    refine ⟨⟨S, hS⟩, Set.ext gammaSecond, fun S' => ?_⟩
    have h := (LevySteinitz.levySteinitz one_le_two z S hS).2
    have mem : S' ∈ {S' | ∃ w, (∀ y, Summable (fun n => |⟪z n, y⟫|) → ⟪w, y⟫ = 0) ∧ S' = S + w} :=
      ⟨S' - S, fun y hy => by rw [(gammaSecond y).mp hy, inner_zero_right], by abel⟩
    rw [← h] at mem
    exact mem

end Arche.Lessons.SecondProofs.PlaneSeries
