import Arche.Lessons.Astra.AnaFourierMeanCarleson1.Halving
import Mathlib

open MeasureTheory Finset
open scoped ComplexConjugate
open Arche.Lessons.Astra.AnaFourierMeanCarleson1.Halving

namespace Arche.Lessons.Astra.ClaimsDevAnaFourierTilesCutsThatMove1.FewPlaces

noncomputable section

/-- Only the requested stops, numbered 1 to 2^k. -/
def cutMaximum {X : Type*} (g : ℕ → X → ℂ) (N : ℕ → ℕ) (k : ℕ) (x : X) : ℝ :=
  (Icc 1 (2 ^ k : ℕ)).sup' (nonempty_Icc.mpr (Nat.one_le_two_pow)) fun i =>
    ‖partialSum g (N i) x‖ ^ 2

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Successive cuts delimit disjoint blocks of the original list. -/
def block (g : ℕ → X → ℂ) (N : ℕ → ℕ) (i : ℕ) (x : X) : ℂ :=
  ∑ n ∈ Ico (N i) (N (i + 1)), g n x

private lemma cuts_mono {N : ℕ → ℕ} {r : ℕ} (hstep : ∀ i < r, N i < N (i + 1))
    {i j : ℕ} (h : i ≤ j) (hj : j ≤ r) : N i ≤ N j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (hstep j hj).le

omit [MeasurableSpace X] in
lemma block_prefix (g : ℕ → X → ℂ) (N : ℕ → ℕ) {r : ℕ}
    (hzero : N 0 = 0) (hstep : ∀ i < r, N i < N (i + 1)) (i : ℕ) (hi : i ≤ r) :
    partialSum (block g N) i = partialSum g (N i) := by
  funext x
  induction i with
  | zero => simp [partialSum, hzero]
  | succ i ih =>
    change (∑ j ∈ range (i+1), block g N j x) = _
    rw [sum_range_succ, show (∑ j ∈ range i, block g N j x) = _ from ih (by omega)]
    exact sum_range_add_sum_Ico (fun n => g n x) (hstep i hi).le

lemma block_orthogonal {g : ℕ → X → ℂ} {N : ℕ → ℕ} {M r : ℕ}
    (hg : ∀ n < M, MemLp (g n) 2 μ)
    (ho : ∀ m < M, ∀ n < M, m ≠ n → ∫ x, g m x * conj (g n x) ∂μ = 0)
    (hstep : ∀ i < r, N i < N (i + 1)) (hlast : N r = M) :
    (∀ i < r, MemLp (block g N i) 2 μ) ∧
    ∀ i < r, ∀ j < r, i ≠ j → ∫ x, block g N i x * conj (block g N j x) ∂μ = 0 := by
  let B (i : ℕ) := Ico (N i) (N (i+1))
  have within {i n : ℕ} (hi : i < r) (hn : n ∈ B i) : n < M :=
    (mem_Ico.mp hn).2.trans_le ((cuts_mono hstep hi le_rfl).trans_eq hlast)
  refine ⟨fun i hi => memLp_finsetSum (B i) (fun n hn => hg n (within hi hn)), ?_⟩
  intro i hi j hj hij
  have sep (m : ℕ) (hm : m ∈ B i) (n : ℕ) (hn : n ∈ B j) : m ≠ n := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact ((mem_Ico.mp hm).2.trans_le ((cuts_mono hstep h hj.le).trans (mem_Ico.mp hn).1)).ne
    · exact ((mem_Ico.mp hn).2.trans_le ((cuts_mono hstep h hi.le).trans (mem_Ico.mp hm).1)).ne'
  have hint (m : ℕ) (hm : m ∈ B i) (n : ℕ) (hn : n ∈ B j) :
      Integrable (fun x => g m x * conj (g n x)) μ :=
    MemLp.integrable_mul (p := 2) (q := 2)
      (hg m (within hi hm)) (hg n (within hj hn)).star
  calc
    _ = ∫ x, ∑ m ∈ B i, ∑ n ∈ B j, g m x * conj (g n x) ∂μ := by
      simp only [block, B, map_sum, sum_mul]
      simp only [mul_sum]
    _ = 0 := by
      rw [integral_finsetSum _ (fun m hm => integrable_finsetSum _ (hint m hm))]
      refine sum_eq_zero fun m hm => ?_
      rw [integral_finsetSum _ (hint m hm)]
      exact sum_eq_zero fun n hn => ho m (within hi hm) n (within hj hn) (sep m hm n hn)

omit [MeasurableSpace X] in
/-- The extra empty prefix in the all-cuts lemma cannot increase this maximum. -/
lemma cutMaximum_eq_largest (g : ℕ → X → ℂ) (N : ℕ → ℕ) (k : ℕ)
    (hzero : N 0 = 0) (hstep : ∀ i < 2 ^ k, N i < N (i + 1)) :
    cutMaximum g N k = largest (block g N) (2 ^ k) := by
  funext x
  have stop (i : ℕ) (hi : i ∈ Icc 1 (2 ^ k : ℕ)) :
      ‖partialSum g (N i) x‖ ^ 2 ≤ cutMaximum g N k x :=
    le_sup' (fun j => ‖partialSum g (N j) x‖ ^ 2) hi
  apply le_antisymm
  · apply (sup'_le_iff _ _).mpr
    intro i hi
    have hut := (mem_Icc.mp hi).2
    simpa only [block_prefix g N hzero hstep i hut] using
      bound_largest (block g N) _ i hut x
  · apply (largest_bound _ _ _ _).mpr
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · have hnn := (sq_nonneg _).trans (stop 1 (mem_Icc.mpr ⟨le_rfl, Nat.one_le_two_pow⟩))
      simpa only [partialSum, range_zero, sum_empty, norm_zero, zero_pow (by decide : 2 ≠ 0)] using hnn
    rw [block_prefix g N hzero hstep i hi]
    exact stop i (mem_Icc.mpr ⟨hpos, hi⟩)

private lemma integrable_largest (G : ℕ → X → ℂ) (r : ℕ)
    (hG : ∀ i < r, MemLp (G i) 2 μ) : Integrable (largest G r) μ := by
  induction r with
  | zero =>
    exact (prefix_lp G 0 hG).integrable_norm_pow two_ne_zero
  | succ r ih =>
    rw [largest]
    exact (ih (fun i hi => hG i (by omega))).sup
      ((prefix_lp G (r+1) hG).integrable_norm_pow two_ne_zero)

/-- m6. Group an arbitrary orthogonal list at the prescribed stops. -/
theorem few_places {X : Type*} [MeasurableSpace X] (μ : Measure X) (k M : ℕ)
    (g : ℕ → X → ℂ) (hg : ∀ n < M, MemLp (g n) 2 μ)
    (ho : ∀ m < M, ∀ n < M, m ≠ n → ∫ x, g m x * conj (g n x) ∂μ = 0)
    (N : ℕ → ℕ) (hzero : N 0 = 0) (hstep : ∀ i < 2 ^ k, N i < N (i + 1))
    (hlast : N (2 ^ k) = M) :
    Integrable (cutMaximum g N k) μ ∧
      (∫ x, cutMaximum g N k x ∂μ) ≤
        (k + 1 : ℝ) ^ 2 * ∫ x, ‖partialSum g M x‖ ^ 2 ∂μ := by
  obtain ⟨hG, horth⟩ := block_orthogonal hg ho hstep hlast
  let G := block g N
  have hfull : partialSum G (2 ^ k) = partialSum g M :=
    (block_prefix g N hzero hstep _ le_rfl).trans (congrArg (partialSum g) hlast)
  rw [cutMaximum_eq_largest g N k hzero hstep]
  have hi := integrable_largest G _ hG
  refine ⟨hi, ?_⟩
  -- Apply the dyadic all-cuts proof to G. Its energy lemmas only need MemLp.
  obtain ⟨he, heq⟩ := sum_energy G k hG horth
  have hd := prefix_integral G _ hG horth
  rw [hfull] at hd
  calc
    _ ≤ ∫ x, (k + 1 : ℝ) * energy G k x ∂μ := by
      exact integral_mono hi (he.const_mul _) (fun x =>
        (largest_bound G (2 ^ k) x _).mpr fun i hi' => pointwise G k i hi' x)
    _ = _ := by
      rw [integral_const_mul, heq, ← hd]
      ring

end

end Arche.Lessons.Astra.ClaimsDevAnaFourierTilesCutsThatMove1.FewPlaces
