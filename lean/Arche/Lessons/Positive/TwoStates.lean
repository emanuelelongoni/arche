import Mathlib
import Arche.Lessons.Positive.Stationary

open Matrix Filter Topology Finset Arche.Lessons.Positive.Stationary
noncomputable section
namespace Arche.Lessons.Positive.TwoStates
abbrev Row := Fin 2 → ℝ
def swap : Matrix (Fin 2) (Fin 2) ℝ := !![0,1;1,0]
def start : Row := ![1,0]
def half : Row := ![1/2,1/2]
def orbit (k : ℕ) := start ᵥ* swap^k

/-- lin.positive.false-convergence.witness -/
theorem exchange :
    Chain swap ∧ start ∈ simplex (Fin 2) ∧
    (∀ n : ℕ, swap^(2*n) = 1 ∧ swap^(2*n+1) = swap ∧
      orbit (2*n) = start ∧ orbit (2*n+1) = ![0,1]) ∧
    (¬ ∃ v, Tendsto orbit atTop (𝓝 v)) ∧
    half ∈ simplex (Fin 2) ∧ half ᵥ* swap = half ∧
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • ∑ k ∈ range n, orbit k) atTop (𝓝 half) := by
  have sq : swap^2 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [pow_two, Matrix.mul_apply, swap,
      Fin.sum_univ_two, Matrix.one_apply]
  have parity (n : ℕ) : swap^(2*n) = 1 ∧ swap^(2*n+1) = swap ∧
      orbit (2*n) = start ∧ orbit (2*n+1) = ![0,1] := by
    simp only [orbit, pow_succ, pow_mul, sq, one_pow, one_mul, vecMul_one, true_and]
    ext i
    fin_cases i <;> norm_num [start, swap, vecMul, dotProduct, Fin.sum_univ_two]
  have diverge : ¬ ∃ v, Tendsto orbit atTop (𝓝 v) := by
    rintro ⟨v, hv⟩
    have ev : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
      tendsto_atTop_mono (fun n => show n ≤ 2*n by omega) tendsto_id
    have odd : Tendsto (fun n : ℕ => 2*n+1) atTop atTop :=
      tendsto_atTop_mono (fun n => Nat.le_succ _) ev
    have e : start = v := tendsto_nhds_unique tendsto_const_nhds
      (by simpa only [Function.comp_def, fun n => (parity n).2.2.1] using hv.comp ev :
        Tendsto (fun _ : ℕ => start) atTop (𝓝 v))
    have o : ![(0 : ℝ),1] = v := tendsto_nhds_unique tendsto_const_nhds
      (by simpa only [Function.comp_def, fun n => (parity n).2.2.2] using hv.comp odd :
        Tendsto (fun _ : ℕ => ![(0 : ℝ),1]) atTop (𝓝 v))
    simpa [start] using congrFun (e.trans o.symm) 0
  refine ⟨?_, ?_, parity, diverge, ?_, ?_, ?_⟩
  · constructor
    · intro i j; fin_cases i <;> fin_cases j <;> norm_num [swap]
    · intro i; fin_cases i <;> norm_num [swap, Fin.sum_univ_two]
  · exact ⟨fun i => by fin_cases i <;> norm_num [start], by norm_num [start, Fin.sum_univ_two]⟩
  · exact ⟨fun i => by fin_cases i <;> norm_num [half], by norm_num [half, Fin.sum_univ_two]⟩
  · ext i; fin_cases i <;> norm_num [half, swap, vecMul, dotProduct, Fin.sum_univ_two]
  apply tendsto_pi_nhds.mpr
  intro i
  have pairs (n : ℕ) : ∑ k ∈ range (2*n), orbit k i = (n : ℝ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, (parity n).2.2.1, (parity n).2.2.2]
      fin_cases i <;> simp [start]
  have err (n : ℕ) : |(∑ k ∈ range n, orbit k i) - n * half i| ≤ 1 := by
    rcases Nat.even_or_odd n with ⟨l, rfl⟩ | ⟨l, rfl⟩
    · rw [← two_mul, pairs]
      fin_cases i <;> norm_num [half, abs_le] <;> constructor <;> linarith
    · rw [sum_range_succ, pairs, (parity l).2.2.1]
      fin_cases i <;> norm_num [half, start, abs_le] <;> constructor <;> linarith
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    _ (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Real.norm_eq_abs]
  rw [← div_eq_inv_mul, div_sub' (by positivity : (n : ℝ) ≠ 0), abs_div,
    Nat.abs_cast]
  exact div_le_div_of_nonneg_right (err n) (by positivity)

def chain (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1-a,a;b,1-b]
def law (a b : ℝ) : Row := ![b/(a+b),a/(a+b)]

/-- lin.positive.eg-two-states -/
theorem twoStates {a b : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (hb : 0 < b) (hb' : b ≤ 1) :
    Chain (chain a b) ∧ law a b ∈ simplex (Fin 2) ∧
    law a b 0 * a = law a b 1 * b ∧ law a b ᵥ* chain a b = law a b ∧
    (-1 ≤ 1-a-b ∧ 1-a-b < 1) ∧ (1-a-b = -1 ↔ a = 1 ∧ b = 1) ∧
    (a = 1 ∧ b = 1 → chain a b = swap ∧
      ¬ ∃ v, Tendsto (fun k : ℕ => start ᵥ* chain a b ^ k) atTop (𝓝 v)) ∧
    ∀ μ : Row, μ 0 + μ 1 = 1 →
      (∀ k : ℕ, μ ᵥ* chain a b ^ k - law a b = (1-a-b)^k • (μ - law a b)) ∧
      (¬ (a = 1 ∧ b = 1) → Tendsto (fun k : ℕ => μ ᵥ* chain a b ^ k) atTop (𝓝 (law a b))) ∧
      (a+b = 1 → μ ᵥ* chain a b = law a b) := by
  have stochastic : Chain (chain a b) := by
    constructor
    · intro i j; fin_cases i <;> fin_cases j <;> simp [chain] <;> linarith
    · intro i; fin_cases i <;> simp [chain, Fin.sum_univ_two]
  have balance : law a b 0 * a = law a b 1 * b := by simp [law]; ring
  have norm : law a b 0 + law a b 1 = 1 := by
    simp [law]; field_simp; ring
  have stat : law a b ᵥ* chain a b = law a b := by
    ext i
    fin_cases i <;> simp [vecMul, dotProduct, Fin.sum_univ_two, chain] <;> linarith
  have edge : 1-a-b = -1 ↔ a = 1 ∧ b = 1 := by
    constructor
    · intro e; constructor <;> linarith
    · rintro ⟨rfl,rfl⟩; norm_num
  refine ⟨stochastic, ⟨fun i => by fin_cases i <;> simp [law] <;> positivity,
    by rw [Fin.sum_univ_two]; exact norm⟩, balance, stat, ⟨by linarith, by linarith⟩,
    edge, ?_, ?_⟩
  · rintro ⟨rfl,rfl⟩
    have eq : chain 1 1 = swap := by simp [chain, swap]
    rw [eq]
    exact ⟨rfl, exchange.2.2.2.1⟩
  intro μ hμ
  let d := μ 0 - law a b 0
  have diff : μ - law a b = ![d,-d] := by
    ext i
    fin_cases i <;> simp [d]; linarith
  have eigen : (μ - law a b) ᵥ* chain a b = (1-a-b) • (μ - law a b) := by
    rw [diff]
    ext i
    fin_cases i <;> simp [chain, vecMul, dotProduct, Fin.sum_univ_two] <;> ring
  have formula (k : ℕ) : μ ᵥ* chain a b ^ k - law a b = (1-a-b)^k • (μ - law a b) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← vecMul_vecMul, ← show (μ ᵥ* chain a b ^ k - law a b) ᵥ* chain a b =
        (μ ᵥ* chain a b ^ k) ᵥ* chain a b - law a b by rw [sub_vecMul, stat],
        ih, smul_vecMul, eigen, smul_smul, pow_succ]
  refine ⟨formula, ?_, ?_⟩
  · intro h
    have small : ‖1-a-b‖ < 1 := by
      rw [Real.norm_eq_abs, abs_lt]
      constructor <;> grind
    have lim := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one small).smul
      (tendsto_const_nhds (x := μ - law a b))
    simpa only [← formula, zero_smul, sub_add_cancel, zero_add] using
      lim.add (tendsto_const_nhds (x := law a b))
  · intro e
    exact sub_eq_zero.mp (by simpa [show 1-a-b = 0 by linarith] using formula 1)

end Arche.Lessons.Positive.TwoStates
