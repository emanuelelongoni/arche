import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

namespace Arche.Lessons.Astra.AnaFourierMeanCarleson1.Halving

open MeasureTheory Finset Complex
open scoped BigOperators ComplexConjugate

variable {X : Type*}

def partialSum (g : ℕ → X → ℂ) (N : ℕ) (x : X) : ℂ :=
  ∑ n ∈ range N, g n x

def shift (g : ℕ → X → ℂ) (M : ℕ) (n : ℕ) : X → ℂ := g (M + n)

lemma prefix_add (g : ℕ → X → ℂ) (M N : ℕ) (x : X) :
    partialSum g (M + N) x = partialSum g M x + partialSum (shift g M) N x := by
  simp [partialSum, shift, sum_range_add]

/-- Every aligned dyadic block contributes its squared norm once. -/
noncomputable def energy (g : ℕ → X → ℂ) : ℕ → X → ℝ
  | 0 => fun x => ‖partialSum g 1 x‖ ^ 2
  | k + 1 => fun x =>
    energy g k x + energy (shift g (2 ^ k)) k x + ‖partialSum g (2 ^ (k + 1)) x‖ ^ 2

lemma energy_nonneg (g : ℕ → X → ℂ) (k : ℕ) (x : X) : 0 ≤ energy g k x := by
  induction k generalizing g with
  | zero => exact sq_nonneg _
  | succ k ih => exact add_nonneg (add_nonneg (ih _) (ih _)) (sq_nonneg _)

lemma root_energy (g : ℕ → X → ℂ) (k : ℕ) (x : X) :
    ‖partialSum g (2 ^ k) x‖ ^ 2 ≤ energy g k x := by
  cases k with
  | zero => exact le_rfl
  | succ k =>
    rw [energy]
    exact le_add_of_nonneg_left (add_nonneg (energy_nonneg _ _ _) (energy_nonneg _ _ _))

lemma pointwise (g : ℕ → X → ℂ) (k N : ℕ) (hN : N ≤ 2 ^ k) (x : X) :
    ‖partialSum g N x‖ ^ 2 ≤ (k + 1 : ℝ) * energy g k x := by
  induction k generalizing N g with
  | zero =>
    simp only [pow_zero] at hN
    rcases (show N = 0 ∨ N = 1 by omega) with rfl | rfl
    · simp [partialSum, energy]
    · simp [energy]
  | succ k ih =>
    let M : ℕ := 2 ^ k
    have hn : N ≤ M + M := by simpa [M, pow_succ, Nat.mul_two] using hN
    rw [energy]
    by_cases hfull : N = 2 ^ (k + 1)
    · rw [hfull]
      have hbase := root_energy g (k + 1) x
      rw [energy] at hbase
      exact hbase.trans (le_mul_of_one_le_left
        (add_nonneg (add_nonneg (energy_nonneg _ _ _) (energy_nonneg _ _ _)) (sq_nonneg _))
        (by push_cast; linarith [show (0 : ℝ) ≤ k by positivity]))
    by_cases hleft : N ≤ M
    · refine (ih g N hleft).trans (mul_le_mul ?_ ?_ (energy_nonneg _ _ _) (by positivity))
      · push_cast
        linarith
      · calc
          energy g k x ≤ energy g k x + energy (shift g M) k x :=
            le_add_of_nonneg_right (energy_nonneg _ _ _)
          _ ≤ _ := le_add_of_nonneg_right (sq_nonneg _)
    have hsplit : N = M + (N - M) := by omega
    let a := ‖partialSum g M x‖
    let b := ‖partialSum (shift g M) (N - M) x‖
    let p : ℝ := k + 1
    have hp : 0 < p := by dsimp [p]; positivity
    have ha : a ^ 2 ≤ energy g k x := root_energy g k x
    have hb : b ^ 2 ≤ p * energy (shift g M) k x := ih _ _ (by omega)
    have htriangle : ‖partialSum g N x‖ ≤ a + b := by
      conv_lhs => rw [hsplit, prefix_add]
      exact norm_add_le _ _
    have hsq : ‖partialSum g N x‖ ^ 2 ≤ (a + b) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htriangle 2
    have hcs : p * (a + b) ^ 2 ≤ (p + 1) * (p * a ^ 2 + b ^ 2) := by
      nlinarith [sq_nonneg (p * a - b)]
    have hjoin : (p + 1) * (p * a ^ 2 + b ^ 2) ≤
        p * ((p + 1) * (energy g k x + energy (shift g M) k x +
          ‖partialSum g (2 ^ (k + 1)) x‖ ^ 2)) := by
      calc
        _ ≤ (p + 1) * (p * energy g k x + p * energy (shift g M) k x) :=
          mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left ha hp.le) hb) (by linarith)
        _ ≤ _ := by
          have h := mul_nonneg (mul_nonneg hp.le (show 0 ≤ p + 1 by linarith))
            (sq_nonneg ‖partialSum g (2 ^ (k + 1)) x‖)
          linarith only [h]
    have := (le_of_mul_le_mul_left ((mul_le_mul_of_nonneg_left hsq hp.le).trans
      (hcs.trans hjoin)) hp)
    simpa [p, M, Nat.cast_succ, add_assoc] using this

variable [MeasurableSpace X] {μ : Measure X}

lemma prefix_integral (g : ℕ → X → ℂ) (N : ℕ)
    (hg : ∀ n < N, MemLp (g n) 2 μ)
    (ho : ∀ m < N, ∀ n < N, m ≠ n → ∫ x, g m x * conj (g n x) ∂μ = 0) :
    (∫ x, ‖partialSum g N x‖ ^ 2 ∂μ) = ∑ n ∈ range N, ∫ x, ‖g n x‖ ^ 2 ∂μ := by
  have hint (m : ℕ) (hm : m ∈ range N) (n : ℕ) (hn : n ∈ range N) :
      Integrable (fun x => g m x * conj (g n x)) μ :=
    MemLp.integrable_mul (p := 2) (q := 2) (hg m (mem_range.mp hm)) (hg n (mem_range.mp hn)).star
  have hsum : Integrable (fun x => ∑ m ∈ range N, ∑ n ∈ range N, g m x * conj (g n x)) μ :=
    integrable_finsetSum _ (fun m hm => integrable_finsetSum _ (hint m hm))
  have hre (z : ℂ) : (z * conj z).re = ‖z‖ ^ 2 := by
    rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  calc
    _ = ∫ x, (∑ m ∈ range N, ∑ n ∈ range N, g m x * conj (g n x)).re ∂μ := by
      congr 1; funext x
      rw [← hre, partialSum, map_sum, sum_mul]
      simp only [mul_sum]
    _ = (∫ x, ∑ m ∈ range N, ∑ n ∈ range N, g m x * conj (g n x) ∂μ).re :=
      integral_re hsum
    _ = (∑ m ∈ range N, ∑ n ∈ range N, ∫ x, g m x * conj (g n x) ∂μ).re := by
      rw [integral_finsetSum _ (fun m hm => integrable_finsetSum _ (hint m hm))]
      congr 1; apply sum_congr rfl
      intro m hm
      exact integral_finsetSum _ (hint m hm)
    _ = _ := by
      change Complex.reCLM (∑ m ∈ range N, ∑ n ∈ range N, ∫ x, g m x * conj (g n x) ∂μ) = _
      rw [map_sum (Complex.reCLM : ℂ →L[ℝ] ℝ)]
      apply sum_congr rfl
      intro m hm
      rw [sum_eq_single m]
      · change (∫ x, g m x * conj (g m x) ∂μ).re = _
        calc
          _ = ∫ x, (g m x * conj (g m x)).re ∂μ := (integral_re (hint m hm m hm)).symm
          _ = _ := by simp only [hre]
      · intro n hn hne
        exact ho m (mem_range.mp hm) n (mem_range.mp hn) hne.symm
      · exact fun h => (h hm).elim

lemma prefix_measurable (g : ℕ → X → ℂ) (N : ℕ)
    (hg : ∀ n < N, Measurable (g n)) : Measurable (partialSum g N) :=
  Finset.measurable_sum _ fun n hn => hg n (mem_range.mp hn)

lemma prefix_lp (g : ℕ → X → ℂ) (N : ℕ) (hg : ∀ n < N, MemLp (g n) 2 μ) :
    MemLp (partialSum g N) 2 μ := by
  induction N with
  | zero =>
    change MemLp (fun x => ∑ n ∈ range 0, g n x) 2 μ
    simp
  | succ N ih =>
    have he : partialSum g (N + 1) = fun x => partialSum g N x + g N x := by
      funext x; exact sum_range_succ _ _
    rw [he]
    exact (ih fun n hn => hg n (by omega)).add (hg N (by omega))

lemma sum_energy (g : ℕ → X → ℂ) (k : ℕ)
    (hg : ∀ n < 2 ^ k, MemLp (g n) 2 μ)
    (ho : ∀ m < 2 ^ k, ∀ n < 2 ^ k, m ≠ n → ∫ x, g m x * conj (g n x) ∂μ = 0) :
    Integrable (energy g k) μ ∧
      (∫ x, energy g k x ∂μ) = (k + 1 : ℝ) * ∑ n ∈ range (2 ^ k), ∫ x, ‖g n x‖ ^ 2 ∂μ := by
  induction k generalizing g with
  | zero =>
    exact ⟨(prefix_lp g 1 hg).integrable_norm_pow two_ne_zero, by
      simpa only [energy, Nat.cast_zero, zero_add, one_mul, pow_zero] using prefix_integral g 1 hg ho⟩
  | succ k ih =>
    let M : ℕ := 2 ^ k
    have hM : 2 ^ (k + 1) = M + M := by simp [M, pow_succ, Nat.mul_two]
    have hleft (n : ℕ) (hn : n < M) : n < 2 ^ (k + 1) := by rw [hM]; omega
    have hright (n : ℕ) (hn : n < M) : M + n < 2 ^ (k + 1) := by rw [hM]; omega
    obtain ⟨iL, eL⟩ := ih g (fun n hn => hg n (hleft n hn))
      (fun m hm n hn h => ho m (hleft m hm) n (hleft n hn) h)
    obtain ⟨iR, eR⟩ := ih (shift g M) (fun n hn => hg _ (hright n hn))
      (fun m hm n hn h => ho _ (hright m hm) _ (hright n hn) (by omega))
    have iT := (prefix_lp g _ hg).integrable_norm_pow two_ne_zero
    have eT := prefix_integral g _ hg ho
    have eSplit : (∑ n ∈ range (2 ^ (k + 1)), ∫ x, ‖g n x‖ ^ 2 ∂μ) =
        (∑ n ∈ range M, ∫ x, ‖g n x‖ ^ 2 ∂μ) +
          ∑ n ∈ range M, ∫ x, ‖shift g M n x‖ ^ 2 ∂μ := by
      rw [hM, sum_range_add]; simp [shift, Nat.add_comm]
    refine ⟨(iL.add iR).add iT, ?_⟩
    change (∫ x, (energy g k + energy (shift g M) k) x +
      ‖partialSum g (2 ^ (k + 1)) x‖ ^ 2 ∂μ) = _
    have hadd : (∫ x, (energy g k + energy (shift g M) k) x ∂μ) =
        (∫ x, energy g k x ∂μ) + ∫ x, energy (shift g M) k x ∂μ :=
      integral_add iL iR
    rw [integral_add (iL.add iR) iT, hadd, eL, eR, eT, eSplit, Nat.cast_succ]
    change (_ : ℝ) = _
    ring

noncomputable def largest (g : ℕ → X → ℂ) : ℕ → X → ℝ
  | 0 => fun x => ‖partialSum g 0 x‖ ^ 2
  | M + 1 => fun x => max (largest g M x) (‖partialSum g (M + 1) x‖ ^ 2)

omit [MeasurableSpace X] in
lemma largest_bound (g : ℕ → X → ℂ) (M : ℕ) (x : X) (r : ℝ) :
    largest g M x ≤ r ↔ ∀ N ≤ M, ‖partialSum g N x‖ ^ 2 ≤ r := by
  induction M with
  | zero => simp [largest]
  | succ M ih =>
    rw [largest, max_le_iff, ih]
    constructor
    · rintro ⟨h, hM⟩ N hn
      rcases lt_or_eq_of_le hn with hN | rfl
      · exact h N (by omega)
      · exact hM
    · exact fun h => ⟨fun n hn => h n (by omega), h _ le_rfl⟩

omit [MeasurableSpace X] in
lemma bound_largest (g : ℕ → X → ℂ) (M N : ℕ) (hN : N ≤ M) (x : X) :
    ‖partialSum g N x‖ ^ 2 ≤ largest g M x := (largest_bound g M x _).mp le_rfl N hN

omit [MeasurableSpace X] in
lemma largest_attained (g : ℕ → X → ℂ) (M : ℕ) (x : X) :
    ∃ N ≤ M, largest g M x = ‖partialSum g N x‖ ^ 2 := by
  induction M with
  | zero => exact ⟨0, le_rfl, rfl⟩
  | succ M ih =>
    rw [largest]
    rcases le_total (largest g M x) (‖partialSum g (M + 1) x‖ ^ 2) with h | h
    · exact ⟨M + 1, le_rfl, max_eq_right h⟩
    · obtain ⟨N, hN, e⟩ := ih
      exact ⟨N, hN.trans (Nat.le_succ _), (max_eq_left h).trans e⟩

lemma largest_measurable (g : ℕ → X → ℂ) (M : ℕ) (hg : ∀ n < M, Measurable (g n)) :
    Measurable (largest g M) := by
  induction M with
  | zero => simp [largest, partialSum]
  | succ M ih =>
    exact (ih fun n hn => hg n (by omega)).max ((prefix_measurable g (M + 1) hg).norm.pow_const 2)

/-- ana.fourier-mean.halving.proof. The squared maximal norm for the full dyadic list. -/
theorem certificate (k : ℕ) (g : ℕ → X → ℂ)
    (hm : ∀ n < 2 ^ k, Measurable (g n))
    (hg : ∀ n < 2 ^ k, Integrable (fun x => ‖g n x‖ ^ 2) μ)
    (ho : ∀ m < 2 ^ k, ∀ n < 2 ^ k, m ≠ n → ∫ x, g m x * conj (g n x) ∂μ = 0) :
    (∫ x, largest g (2 ^ k) x ∂μ) ≤
      (k + 1 : ℝ) ^ 2 * ∑ n ∈ range (2 ^ k), ∫ x, ‖g n x‖ ^ 2 ∂μ := by
  have hLp n hn := (memLp_two_iff_integrable_sq_norm (hm n hn).aestronglyMeasurable).mpr (hg n hn)
  obtain ⟨hi, he⟩ := sum_energy g k hLp ho
  have hmajor := hi.const_mul (k + 1 : ℝ)
  have hbound (x : X) := (largest_bound g (2 ^ k) x _).mpr fun N hN => pointwise g k N hN x
  have hnonneg (x : X) : 0 ≤ largest g (2 ^ k) x :=
    (sq_nonneg _).trans (bound_largest g _ 0 (Nat.zero_le _) x)
  have hmax : Integrable (largest g (2 ^ k)) μ := hmajor.mono'
    (largest_measurable g _ hm).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by simpa [Real.norm_of_nonneg (hnonneg x)] using hbound x)
  calc
    _ ≤ ∫ x, (k + 1 : ℝ) * energy g k x ∂μ := integral_mono hmax hmajor hbound
    _ = _ := by rw [integral_const_mul, he]; ring

end Arche.Lessons.Astra.AnaFourierMeanCarleson1.Halving
