import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic

set_option autoImplicit false

/-! Certificates for what the assignments in `library/inquiries/statistics.yaml`, `straight-line.yaml`
and `chance-as-answer.yaml` assert. -/

namespace Arche.Drills.Claims.ChanceAndLines

open Finset

/-! ### How many fish are in the lake? -/

section Fish

/-- The catches of `30` different fish out of `N` that contain exactly four of the marked fish `S`. -/
def catches {N : ℕ} (S : Finset (Fin N)) : Finset (Finset (Fin N)) :=
  {T ∈ powersetCard 30 univ | #(T ∩ S) = 4}

/-- The chance of four marked fish among thirty, if there are `N` fish and `20` of them are marked. -/
def fish (N : ℕ) : ℚ := (Nat.choose 20 4 * Nat.choose (N - 20) 26 : ℕ) / (Nat.choose N 30 : ℕ)

/-- Assignment `count-the-fish`: the number of catches with exactly four of the twenty marked fish. -/
theorem card_catches {N : ℕ} (S : Finset (Fin N)) (hS : #S = 20) :
    #(catches S) = Nat.choose 20 4 * Nat.choose (N - 20) 26 := by
  have h : #(catches S) = #(powersetCard 4 S ×ˢ powersetCard 26 Sᶜ) := by
    refine card_nbij' (fun T => (T ∩ S, T \ S)) (fun P => P.1 ∪ P.2) ?_ ?_ ?_ ?_
    · intro T hT
      simp only [catches, coe_filter, mem_powersetCard, Set.mem_ofPred_eq] at hT
      have := card_inter_add_card_sdiff T S
      simp only [coe_product, Set.mem_prod, mem_coe, mem_powersetCard]
      refine ⟨⟨inter_subset_right, hT.2⟩, ?_, by omega⟩
      intro a ha
      simp only [mem_sdiff] at ha
      simpa using ha.2
    · rintro ⟨A, B⟩ hP
      simp only [coe_product, Set.mem_prod, mem_coe, mem_powersetCard] at hP
      obtain ⟨⟨hA, hA4⟩, hB, hB26⟩ := hP
      have hBS : Disjoint B S := by
        rw [← le_compl_iff_disjoint_right]; exact hB
      have hAB : Disjoint A B := (hBS.mono_right hA).symm
      simp only [catches, coe_filter, mem_powersetCard, Set.mem_ofPred_eq]
      refine ⟨⟨subset_univ _, by rw [card_union_of_disjoint hAB]; omega⟩, ?_⟩
      rw [union_inter_distrib_right, inter_eq_left.2 hA, disjoint_iff_inter_eq_empty.1 hBS,
        union_empty, hA4]
    · intro T _
      ext a
      simp only [mem_union, mem_inter, mem_sdiff]
      tauto
    · rintro ⟨A, B⟩ hP
      simp only [coe_product, Set.mem_prod, mem_coe, mem_powersetCard] at hP
      obtain ⟨⟨hA, -⟩, hB, -⟩ := hP
      have hB' : ∀ a ∈ B, a ∉ S := fun a ha => by simpa using hB ha
      ext a
      · simp only [mem_union, mem_inter]
        exact ⟨fun h => h.1.resolve_right fun hb => hB' a hb h.2, fun h => ⟨Or.inl h, hA h⟩⟩
      · simp only [mem_union, mem_sdiff]
        exact ⟨fun h => h.1.resolve_left fun ha => h.2 (hA ha), fun h => ⟨Or.inr h, hB' a h⟩⟩
  rw [h, card_product, card_powersetCard, card_powersetCard, hS, card_compl, Fintype.card_fin, hS]

/-- Assignment `count-the-fish`: `fish N` is the share of the catches with exactly four marked fish among
all sets of thirty fish. -/
theorem fish_eq_share {N : ℕ} (S : Finset (Fin N)) (hS : #S = 20) :
    fish N = (#(catches S) : ℚ) / #(powersetCard 30 (univ : Finset (Fin N))) := by
  rw [card_catches S hS, card_powersetCard, card_univ, Fintype.card_fin, fish]

/-- With fewer than `46` fish the result is impossible. -/
theorem fish_eq_zero {N : ℕ} (h : N < 46) : fish N = 0 := by
  have : Nat.choose (N - 20) 26 = 0 := Nat.choose_eq_zero_of_lt (by omega)
  simp [fish, this]

theorem fish_pos {N : ℕ} (h : 46 ≤ N) : 0 < fish N := by
  have h1 : 0 < Nat.choose (N - 20) 26 := Nat.choose_pos (by omega)
  have h2 : 0 < Nat.choose N 30 := Nat.choose_pos (by omega)
  have h3 : 0 < Nat.choose 20 4 := Nat.choose_pos (by omega)
  unfold fish
  positivity

/-- From `N` to `N + 1` fish the chance is multiplied by `(N - 19)(N - 29) / ((N - 45)(N + 1))`. -/
theorem fish_succ {N : ℕ} (h : 46 ≤ N) :
    fish (N + 1) * (((N : ℚ) - 45) * (N + 1)) = fish N * (((N : ℚ) - 19) * (N - 29)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  have e1 := Nat.choose_mul_succ_eq (46 + m - 20) 26
  have e2 := Nat.choose_mul_succ_eq (46 + m) 30
  have h2 : (0 : ℚ) < Nat.choose (46 + m) 30 := by exact_mod_cast Nat.choose_pos (by omega)
  have h3 : (0 : ℚ) < Nat.choose (46 + m + 1) 30 := by exact_mod_cast Nat.choose_pos (by omega)
  rw [show 46 + m - 20 + 1 = 46 + m + 1 - 20 by omega,
    show 46 + m + 1 - 20 - 26 = m + 1 by omega] at e1
  rw [show 46 + m + 1 - 30 = m + 17 by omega] at e2
  rw [show 46 + m + 1 - 20 = m + 27 by omega] at e1
  have q1 : (Nat.choose (46 + m - 20) 26 : ℚ) * (m + 27) = Nat.choose (m + 27) 26 * (m + 1) := by
    exact_mod_cast e1
  have q2 : (Nat.choose (46 + m) 30 : ℚ) * (46 + m + 1) = Nat.choose (46 + m + 1) 30 * (m + 17) := by
    exact_mod_cast e2
  unfold fish
  rw [show 46 + m + 1 - 20 = m + 27 by omega]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff h3.ne' h2.ne']
  push_cast
  linear_combination (-(Nat.choose 20 4 : ℚ) * (46 + m + 1) * Nat.choose (46 + m) 30) * q1 +
    ((Nat.choose 20 4 : ℚ) * Nat.choose (46 + m - 20) 26 * (m + 27)) * q2

theorem fish_lt_succ {N : ℕ} (h : 46 ≤ N) (h' : N < 149) : fish N < fish (N + 1) := by
  have e := fish_succ h
  have p := fish_pos h
  have a : (46 : ℚ) ≤ N := by exact_mod_cast h
  have b : (N : ℚ) < 149 := by exact_mod_cast h'
  have c : (0 : ℚ) < ((N : ℚ) - 45) * (N + 1) := by apply mul_pos <;> linarith
  refine lt_of_mul_lt_mul_right ?_ c.le
  rw [e]
  exact mul_lt_mul_of_pos_left (by nlinarith) p

theorem fish_succ_lt {N : ℕ} (h : 150 ≤ N) : fish (N + 1) < fish N := by
  have e := fish_succ (show 46 ≤ N by omega)
  have p := fish_pos (show 46 ≤ N by omega)
  have a : (150 : ℚ) ≤ N := by exact_mod_cast h
  have c : (0 : ℚ) < ((N : ℚ) - 45) * (N + 1) := by apply mul_pos <;> linarith
  refine lt_of_mul_lt_mul_right ?_ c.le
  rw [e]
  exact mul_lt_mul_of_pos_left (by nlinarith) p

/-- Assignment `count-the-fish`: the chance of the result is the same for `149` and for `150` fish. -/
theorem fish_tie : fish 149 = fish 150 := by
  have e := fish_succ (show 46 ≤ 149 by omega)
  norm_num at e
  linarith

/-- Assignment `count-the-fish`: for every other number of fish the chance is smaller. -/
theorem fish_lt {N : ℕ} (h : N ≠ 149) (h' : N ≠ 150) : fish N < fish 149 := by
  rcases lt_or_ge N 46 with h1 | h1
  · rw [fish_eq_zero h1]; exact fish_pos (by omega)
  rcases lt_or_ge N 149 with h2 | h2
  · have key : ∀ M, N + 1 ≤ M → M ≤ 149 → fish N < fish M := by
      intro M hM
      induction M, hM using Nat.le_induction with
      | base => exact fun _ => fish_lt_succ h1 h2
      | succ M hM ih => exact fun h3 => (ih (by omega)).trans (fish_lt_succ (by omega) (by omega))
    exact key 149 (by omega) le_rfl
  · rw [fish_tie]
    have key : ∀ M, 151 ≤ M → fish M < fish 150 := by
      intro M hM
      induction M, hM using Nat.le_induction with
      | base => exact fish_succ_lt le_rfl
      | succ M hM ih => exact (fish_succ_lt (by omega)).trans ih
    exact key N (by omega)

/-- Assignment `count-the-fish`: the simple proportion gives `150`. -/
theorem proportion {N : ℚ} (h : 4 / 30 = 20 / N) : N = 150 := by
  have hN : N ≠ 0 := by rintro rfl; norm_num at h
  field_simp at h
  linarith

end Fish

/-! ### Does the promise hold? -/

/-- Assignment `promise-kept`: ten tosses with the chance `0.01` of heads show no heads with the chance
`0.904`, rounded to three places. -/
theorem no_heads : |((1 : ℝ) - 0.01) ^ 10 - 0.904| < 0.0005 := by
  rw [abs_lt]; constructor <;> norm_num

/-- The interval of the assignment `promise-kept` for the share `p` of heads in `n` tosses. -/
noncomputable def promised (p : ℝ) (n : ℕ) : Set ℝ :=
  Set.Icc (p - 1.96 * √(p * (1 - p) / n)) (p + 1.96 * √(p * (1 - p) / n))

/-- Assignment `promise-kept`: without heads in ten tosses the interval is the single point `0`. -/
theorem promised_zero : promised 0 10 = {0} := by simp [promised]

/-! ### Where should one measure? -/

section Measure

open MeasureTheory ProbabilityTheory

variable {ι : Type*} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω]

/-- Errors with mean `0` and variance `σ²`, any two of them uncorrelated. -/
structure Errors (μ : Measure Ω) (ε : ι → Ω → ℝ) (σ : ℝ) : Prop where
  memLp : ∀ i, MemLp (ε i) 2 μ
  mean : ∀ i, ∫ ω, ε i ω ∂μ = 0
  var : ∀ i, Var[ε i; μ] = σ ^ 2
  uncorrelated : ∀ i j, i ≠ j → cov[ε i, ε j; μ] = 0

/-- The linear estimate with the weights `w`, from measurements with the true values `m` and errors `ε`. -/
def estimate (w m : ι → ℝ) (ε : ι → Ω → ℝ) (ω : Ω) : ℝ := ∑ i, w i * (m i + ε i ω)

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {ε : ι → Ω → ℝ} {σ : ℝ}

/-- The mean of a linear estimate. -/
theorem mean_estimate (h : Errors μ ε σ) (w m : ι → ℝ) :
    ∫ ω, estimate w m ε ω ∂μ = ∑ i, w i * m i := by
  have hi : ∀ i, Integrable (ε i) μ := fun i => (h.memLp i).integrable (by norm_num)
  unfold estimate
  have hi' : ∀ i, Integrable (fun ω => w i * (m i + ε i ω)) μ := fun i =>
    ((integrable_const _).add (hi i)).const_mul _
  rw [integral_finsetSum _ fun i _ => hi' i]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, integral_add (integrable_const _) (hi i), h.mean i]
  simp

/-- Assignment `where-to-measure`: the variance of a linear estimate is `σ²` times the sum of the squares
of its weights. -/
theorem variance_estimate (h : Errors μ ε σ) (w m : ι → ℝ) :
    Var[estimate w m ε; μ] = σ ^ 2 * ∑ i, w i ^ 2 := by
  classical
  have e : estimate w m ε = fun ω => ∑ i, w i * m i + ∑ i, w i * ε i ω := by
    funext ω
    simp only [estimate, mul_add, sum_add_distrib]
  have hw : ∀ i, MemLp (fun ω => w i * ε i ω) 2 μ := fun i => (h.memLp i).const_mul _
  rw [e, variance_const_add (memLp_finsetSum _ fun i _ => hw i).aestronglyMeasurable,
    variance_fun_sum hw, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single i]
  · rw [covariance_const_mul_left, covariance_const_mul_right,
      covariance_self (h.memLp i).aemeasurable, h.var i]
    ring
  · intro j _ hj
    rw [covariance_const_mul_left, covariance_const_mul_right, h.uncorrelated i j hj.symm]
    ring
  · simp

/-- The weights `w` estimate the slope of a line from the places `x` without bias. -/
def ForSlope (x w : ι → ℝ) : Prop := ∑ i, w i = 0 ∧ ∑ i, w i * x i = 1

/-- The weights `w` estimate the number `e` of a parabola `c + d x + e x²` without bias. -/
def ForSquare (x w : ι → ℝ) : Prop :=
  ∑ i, w i = 0 ∧ ∑ i, w i * x i = 0 ∧ ∑ i, w i * x i ^ 2 = 1

/-- `ForSlope` says that the mean of the estimate is the slope of the line, whatever the line is. -/
theorem forSlope_iff (h : Errors μ ε σ) (x w : ι → ℝ) :
    ForSlope x w ↔ ∀ c d : ℝ, ∫ ω, estimate w (fun i => c + d * x i) ε ω ∂μ = d := by
  have e : ∀ c d : ℝ, ∑ i, w i * (c + d * x i) = c * ∑ i, w i + d * ∑ i, w i * x i := by
    intro c d
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  simp only [mean_estimate h, e, ForSlope]
  constructor
  · rintro ⟨h0, h1⟩ c d
    rw [h0, h1]; ring
  · intro H
    have h0 := H 1 0
    have h1 := H 0 1
    constructor <;> linarith

/-- `ForSquare` says that the mean of the estimate is `e`, whatever the parabola is. -/
theorem forSquare_iff (h : Errors μ ε σ) (x w : ι → ℝ) :
    ForSquare x w ↔
      ∀ c d e : ℝ, ∫ ω, estimate w (fun i => c + d * x i + e * x i ^ 2) ε ω ∂μ = e := by
  have e : ∀ c d e : ℝ, ∑ i, w i * (c + d * x i + e * x i ^ 2) =
      c * ∑ i, w i + d * ∑ i, w i * x i + e * ∑ i, w i * x i ^ 2 := by
    intro c d e
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  simp only [mean_estimate h, e, ForSquare]
  constructor
  · rintro ⟨h0, h1, h2⟩ c d e
    rw [h0, h1, h2]; ring
  · intro H
    have h0 := H 1 0 0
    have h1 := H 0 1 0
    have h2 := H 0 0 1
    refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- Assignment `where-to-measure`: for the slope from six places between `-1` and `1` the sum of the
squares of the weights is at least `1/6`. -/
theorem slope_bound (x w : Fin 6 → ℝ) (hx : ∀ i, x i ∈ Set.Icc (-1) 1) (h : ForSlope x w) :
    1 / 6 ≤ ∑ i, w i ^ 2 := by
  have cs := sum_mul_sq_le_sq_mul_sq univ w x
  have b : ∑ i, x i ^ 2 ≤ 6 := by
    calc ∑ i, x i ^ 2 ≤ ∑ _i : Fin 6, (1 : ℝ) :=
          sum_le_sum fun i _ => by nlinarith [(hx i).1, (hx i).2]
      _ = 6 := by simp
  rw [h.2] at cs
  have p : 0 ≤ ∑ i, w i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  nlinarith

/-- Assignment `where-to-measure`: three measurements at each end reach `1/6`. -/
theorem slope_reached : ∃ x w : Fin 6 → ℝ, (∀ i, x i ∈ Set.Icc (-1) 1) ∧ ForSlope x w ∧
    ∑ i, w i ^ 2 = 1 / 6 := by
  refine ⟨![-1, -1, -1, 1, 1, 1], ![-1/6, -1/6, -1/6, 1/6, 1/6, 1/6], ?_, ⟨?_, ?_⟩, ?_⟩
  · intro i; fin_cases i <;> simp
  all_goals simp [Fin.sum_univ_succ]
  all_goals norm_num

/-- Assignment `where-to-measure`: for the number `e` of a parabola from eight places between `-1` and `1`
the sum of the squares of the weights is at least `1/2`. -/
theorem square_bound (x w : Fin 8 → ℝ) (hx : ∀ i, x i ∈ Set.Icc (-1) 1) (h : ForSquare x w) :
    1 / 2 ≤ ∑ i, w i ^ 2 := by
  have cs := sum_mul_sq_le_sq_mul_sq univ w fun i => x i ^ 2 - 1 / 2
  have e : ∑ i, w i * (x i ^ 2 - 1 / 2) = 1 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul]
    rw [h.1, h.2.2]; ring
  have b : ∑ i, (x i ^ 2 - 1 / 2) ^ 2 ≤ 2 := by
    calc ∑ i, (x i ^ 2 - 1 / 2) ^ 2 ≤ ∑ _i : Fin 8, (1 / 4 : ℝ) := by
          refine sum_le_sum fun i _ => ?_
          have h1 : x i ^ 2 ≤ 1 := by nlinarith [(hx i).1, (hx i).2]
          nlinarith [sq_nonneg (x i)]
      _ = 2 := by simp; norm_num
  rw [e] at cs
  have p : 0 ≤ ∑ i, w i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  nlinarith

/-- Assignment `where-to-measure`: two, four and two measurements at `-1`, `0` and `1` reach `1/2`. -/
theorem square_reached : ∃ w : Fin 8 → ℝ, ForSquare ![-1, -1, 0, 0, 0, 0, 1, 1] w ∧
    ∑ i, w i ^ 2 = 1 / 2 := by
  refine ⟨![1/4, 1/4, -1/4, -1/4, -1/4, -1/4, 1/4, 1/4], ⟨?_, ?_, ?_⟩, ?_⟩
  all_goals simp [Fin.sum_univ_succ]
  all_goals norm_num

/-- Eight places at equal distances from `-1` to `1`. -/
noncomputable def evenly (i : Fin 8) : ℝ := -1 + 2 * (i : ℝ) / 7

/-- Assignment `where-to-measure`: for eight places at equal distances from `-1` to `1` the least sum of
the squares of the weights for `e` is `343/384`. -/
theorem evenly_least : IsLeast {v | ∃ w, ForSquare evenly w ∧ v = ∑ i, w i ^ 2} (343 / 384) := by
  constructor
  · refine ⟨fun i => 343 / 384 * (evenly i ^ 2 - 3 / 7), ⟨?_, ?_, ?_⟩, ?_⟩
    all_goals simp [Fin.sum_univ_succ, evenly]
    all_goals norm_num
  · rintro v ⟨w, h, rfl⟩
    have cs := sum_mul_sq_le_sq_mul_sq univ w fun i => evenly i ^ 2 - 3 / 7
    have e : ∑ i, w i * (evenly i ^ 2 - 3 / 7) = 1 := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul]
      rw [h.1, h.2.2]; ring
    have b : ∑ i, (evenly i ^ 2 - 3 / 7) ^ 2 = 384 / 343 := by
      simp [Fin.sum_univ_succ, evenly]
      norm_num
    rw [e, b] at cs
    linarith

/-- Assignment `where-to-measure`: that is `0.89`, rounded to two places. -/
theorem evenly_rounded : |(343 / 384 : ℝ) - 0.89| < 0.005 := by
  rw [abs_lt]; constructor <;> norm_num

/-- Assignment `where-to-measure`: among all choices of six places between `-1` and `1` and all unbiased
linear estimates of the slope of a line, the least variance is `σ² / 6`. -/
theorem slope_least {ε : Fin 6 → Ω → ℝ} (h : Errors μ ε σ) :
    IsLeast {v | ∃ x w : Fin 6 → ℝ, (∀ i, x i ∈ Set.Icc (-1) 1) ∧
      (∀ c d : ℝ, ∫ ω, estimate w (fun i => c + d * x i) ε ω ∂μ = d) ∧
      ∀ c d : ℝ, Var[estimate w (fun i => c + d * x i) ε; μ] = v} (σ ^ 2 / 6) := by
  simp only [← forSlope_iff h, variance_estimate h]
  constructor
  · obtain ⟨x, w, hx, hw, e⟩ := slope_reached
    exact ⟨x, w, hx, hw, fun _ _ => by rw [e]; ring⟩
  · rintro v ⟨x, w, hx, hw, e⟩
    rw [← e 0 0]
    nlinarith [mul_le_mul_of_nonneg_left (slope_bound x w hx hw) (sq_nonneg σ)]

/-- Assignment `where-to-measure`: among all choices of eight places between `-1` and `1` and all unbiased
linear estimates of the number `e` of a parabola, the least variance is `σ² / 2`. -/
theorem square_least {ε : Fin 8 → Ω → ℝ} (h : Errors μ ε σ) :
    IsLeast {v | ∃ x w : Fin 8 → ℝ, (∀ i, x i ∈ Set.Icc (-1) 1) ∧
      (∀ c d e : ℝ, ∫ ω, estimate w (fun i => c + d * x i + e * x i ^ 2) ε ω ∂μ = e) ∧
      ∀ c d e : ℝ, Var[estimate w (fun i => c + d * x i + e * x i ^ 2) ε; μ] = v} (σ ^ 2 / 2) := by
  simp only [← forSquare_iff h, variance_estimate h]
  constructor
  · obtain ⟨w, hw, e⟩ := square_reached
    refine ⟨_, w, fun i => ?_, hw, fun _ _ _ => by rw [e]; ring⟩
    fin_cases i <;> simp
  · rintro v ⟨x, w, hx, hw, e⟩
    rw [← e 0 0 0]
    nlinarith [mul_le_mul_of_nonneg_left (square_bound x w hx hw) (sq_nonneg σ)]

/-- Assignment `where-to-measure`: for eight places at equal distances from `-1` to `1` the least variance
of an unbiased linear estimate of `e` is `343/384 σ²`. -/
theorem evenly_least_variance {ε : Fin 8 → Ω → ℝ} (h : Errors μ ε σ) :
    IsLeast {v | ∃ w : Fin 8 → ℝ,
      (∀ c d e : ℝ, ∫ ω, estimate w (fun i => c + d * evenly i + e * evenly i ^ 2) ε ω ∂μ = e) ∧
      ∀ c d e : ℝ, Var[estimate w (fun i => c + d * evenly i + e * evenly i ^ 2) ε; μ] = v}
      (343 / 384 * σ ^ 2) := by
  simp only [← forSquare_iff h, variance_estimate h]
  obtain ⟨⟨w, hw, e⟩, H⟩ := evenly_least
  constructor
  · exact ⟨w, hw, fun _ _ _ => by rw [← e]; ring⟩
  · rintro v ⟨w, hw, e⟩
    rw [← e 0 0 0]
    nlinarith [mul_le_mul_of_nonneg_left (H ⟨w, hw, rfl⟩) (sq_nonneg σ)]

end Measure

/-! ### Which symmetries make a test? -/

section Shuffled

/-- The ways to choose the three plants with more light. -/
def choices : Finset (Finset (Fin 6)) := powersetCard 3 univ

/-- The average height of the plants in `A` minus the average height of the three others. -/
noncomputable def difference (h : Fin 6 → ℝ) (A : Finset (Fin 6)) : ℝ :=
  (∑ i ∈ A, h i) / 3 - (∑ i ∈ Aᶜ, h i) / 3

/-- Assignment `shuffled`: there are `20` ways to choose the three plants. -/
theorem card_choices : #choices = 20 := by
  rw [choices, card_powersetCard]; rfl

theorem compl_mem_choices {A : Finset (Fin 6)} (hA : A ∈ choices) : Aᶜ ∈ choices := by
  simp only [choices, mem_powersetCard_univ] at hA ⊢
  rw [card_compl, hA]; rfl

theorem difference_compl (h : Fin 6 → ℝ) (A : Finset (Fin 6)) :
    difference h Aᶜ = -difference h A := by
  simp only [difference, compl_compl]; ring

theorem difference_eq (h : Fin 6 → ℝ) (A : Finset (Fin 6)) :
    difference h A = (2 * ∑ i ∈ A, h i - ∑ i, h i) / 3 := by
  rw [difference, ← sum_add_sum_compl A h]; ring

/-- If `A` has a largest difference, a plant in `A` is not smaller than a plant outside. -/
theorem le_of_largest {h : Fin 6 → ℝ} {A : Finset (Fin 6)} (hA : A ∈ choices)
    (H : ∀ B ∈ choices, difference h B ≤ difference h A) {a b : Fin 6} (ha : a ∈ A) (hb : b ∉ A) :
    h b ≤ h a := by
  have hb' : b ∉ A.erase a := fun h => hb (mem_of_mem_erase h)
  have hB : insert b (A.erase a) ∈ choices := by
    simp only [choices, mem_powersetCard_univ] at hA ⊢
    rw [card_insert_of_notMem hb', card_erase_of_mem ha, hA]
  have := H _ hB
  rw [difference_eq, difference_eq, sum_insert hb'] at this
  have := add_sum_erase A h ha
  linarith

/-- If all heights are different, one choice has a larger difference than all others. -/
theorem exists_largest {h : Fin 6 → ℝ} (hh : Function.Injective h) :
    ∃ A ∈ choices, (∀ B ∈ choices, difference h B ≤ difference h A) ∧
      ∀ B ∈ choices, difference h B = difference h A → B = A := by
  obtain ⟨A, hA, H⟩ := exists_max_image choices (difference h)
    (card_pos.1 (by rw [card_choices]; norm_num))
  refine ⟨A, hA, H, fun B hB e => ?_⟩
  by_contra hne
  have cA : #A = 3 := by simpa [choices] using hA
  have cB : #B = 3 := by simpa [choices] using hB
  have n1 : ¬ A ⊆ B := fun s => hne (eq_of_subset_of_card_le s (by omega)).symm
  have n2 : ¬ B ⊆ A := fun s => hne (eq_of_subset_of_card_le s (by omega))
  obtain ⟨a, ha, haB⟩ := not_subset.1 n1
  obtain ⟨b, hb, hbA⟩ := not_subset.1 n2
  have h1 := le_of_largest hA H ha hbA
  have h2 := le_of_largest hB (fun C hC => e ▸ H C hC) hb haB
  exact hbA (hh (le_antisymm h1 h2) ▸ ha)

/-- Assignment `shuffled`: if all heights are different, exactly one of the `20` choices has the largest
difference. -/
theorem one_largest {h : Fin 6 → ℝ} (hh : Function.Injective h) :
    #{A ∈ choices | ∀ B ∈ choices, difference h B ≤ difference h A} = 1 := by
  obtain ⟨A, hA, H, U⟩ := exists_largest hh
  rw [card_eq_one]
  refine ⟨A, ?_⟩
  ext B
  simp only [mem_filter, mem_singleton]
  constructor
  · rintro ⟨hB, HB⟩
    exact U B hB (le_antisymm (H B hB) (HB A hA))
  · rintro rfl; exact ⟨hA, H⟩

/-- Assignment `shuffled`: if all heights are different, exactly two of the `20` choices have the largest
difference in both directions. -/
theorem two_largest {h : Fin 6 → ℝ} (hh : Function.Injective h) :
    #{A ∈ choices | ∀ B ∈ choices, |difference h B| ≤ |difference h A|} = 2 := by
  obtain ⟨A, hA, H, U⟩ := exists_largest hh
  have hA' := compl_mem_choices hA
  have p : 0 ≤ difference h A := by
    have := H _ hA'
    rw [difference_compl] at this
    linarith
  have H' : ∀ B ∈ choices, |difference h B| ≤ difference h A := by
    intro B hB
    have h1 := H _ (compl_mem_choices hB)
    rw [difference_compl] at h1
    exact abs_le.2 ⟨by linarith, H B hB⟩
  have hne : A ≠ Aᶜ := by
    intro e
    obtain ⟨a, ha⟩ : A.Nonempty := by
      rw [← card_pos, show #A = 3 by simpa [choices] using hA]; norm_num
    exact (mem_compl.1 (e ▸ ha)) ha
  rw [card_eq_two]
  refine ⟨A, Aᶜ, hne, ?_⟩
  ext B
  simp only [mem_filter, mem_insert, mem_singleton]
  constructor
  · rintro ⟨hB, HB⟩
    have e : |difference h B| = difference h A :=
      le_antisymm (H' B hB) (abs_of_nonneg p ▸ HB A hA)
    rcases abs_choice (difference h B) with c | c <;> rw [c] at e
    · exact Or.inl (U B hB e)
    · right
      rw [← difference_compl] at e
      rw [← U _ (compl_mem_choices hB) e, compl_compl]
  · rintro (rfl | rfl)
    · exact ⟨hA, fun B hB => (H' B hB).trans (le_abs_self _)⟩
    · refine ⟨hA', fun B hB => ?_⟩
      rw [difference_compl, abs_neg]
      exact (H' B hB).trans (le_abs_self _)

/-- The chance, under shuffling, that the number `f` is at least as large as for the choice `A`. -/
noncomputable def shuffleChance (f : Finset (Fin 6) → ℝ) (A : Finset (Fin 6)) : ℚ :=
  #{B ∈ choices | f A ≤ f B} / #choices

/-- For a choice with the largest value, the choices that count are those with the largest value. -/
theorem shuffleChance_largest {f : Finset (Fin 6) → ℝ} {A : Finset (Fin 6)} {n : ℕ}
    (hA : A ∈ choices) (H : ∀ B ∈ choices, f B ≤ f A)
    (hn : #{A ∈ choices | ∀ B ∈ choices, f B ≤ f A} = n) : shuffleChance f A = n / 20 := by
  have e : ({B ∈ choices | f A ≤ f B} : Finset _) = {A ∈ choices | ∀ B ∈ choices, f B ≤ f A} := by
    refine filter_congr fun B _ => ⟨fun h C hC => (H C hC).trans h, fun h => h A hA⟩
  rw [shuffleChance, e, hn, card_choices]; rfl

/-- Assignment `shuffled`: if all heights are different, the rarest result in one direction has the chance
`1/20`. -/
theorem rarest_one_direction {h : Fin 6 → ℝ} (hh : Function.Injective h) :
    IsLeast {c | ∃ A ∈ choices, c = shuffleChance (difference h) A} (1 / 20) := by
  constructor
  · obtain ⟨A, hA, H, -⟩ := exists_largest hh
    exact ⟨A, hA, by rw [shuffleChance_largest hA H (one_largest hh)]; norm_num⟩
  · rintro _ ⟨A, hA, rfl⟩
    have : 1 ≤ #{B ∈ choices | difference h A ≤ difference h B} :=
      card_pos.2 ⟨A, mem_filter.2 ⟨hA, le_rfl⟩⟩
    rw [shuffleChance, card_choices]
    have : (1 : ℚ) ≤ #{B ∈ choices | difference h A ≤ difference h B} := by exact_mod_cast this
    push_cast
    linarith

/-- Assignment `shuffled`: if all heights are different, the rarest result in both directions has the
chance `2/20`. -/
theorem rarest_both_directions {h : Fin 6 → ℝ} (hh : Function.Injective h) :
    IsLeast {c | ∃ A ∈ choices, c = shuffleChance (fun B => |difference h B|) A} (2 / 20) := by
  constructor
  · obtain ⟨A, hA, H⟩ := exists_max_image choices (fun B => |difference h B|)
      (card_pos.1 (by rw [card_choices]; norm_num))
    exact ⟨A, hA, by rw [shuffleChance_largest hA H (two_largest hh)]; norm_num⟩
  · rintro _ ⟨A, hA, rfl⟩
    have hne : A ≠ Aᶜ := by
      intro e
      obtain ⟨a, ha⟩ : A.Nonempty := by
        rw [← card_pos, show #A = 3 by simpa [choices] using hA]; norm_num
      exact (mem_compl.1 (e ▸ ha)) ha
    have : 2 ≤ #{B ∈ choices | |difference h A| ≤ |difference h B|} := by
      rw [← card_pair hne]
      refine card_le_card fun B hB => ?_
      rcases mem_insert.1 hB with rfl | hB
      · exact mem_filter.2 ⟨hA, le_rfl⟩
      · rw [mem_singleton.1 hB]
        exact mem_filter.2 ⟨compl_mem_choices hA, by rw [difference_compl, abs_neg]⟩
    rw [shuffleChance, card_choices]
    have : (2 : ℚ) ≤ #{B ∈ choices | |difference h A| ≤ |difference h B|} := by exact_mod_cast this
    push_cast
    linarith

/-- The number of ways to choose one half of `2k` plants does not decrease with `k`. -/
theorem halves_mono : Monotone fun k : ℕ => Nat.choose (2 * k) k := by
  refine monotone_nat_of_le_succ fun k => ?_
  have e := Nat.succ_mul_centralBinom_succ k
  simp only [Nat.centralBinom_eq_two_mul_choose] at e
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.succ_pos k)
  rw [Nat.succ_eq_add_one, e]
  exact Nat.mul_le_mul_right _ (by omega)

/-- Assignment `shuffled`: with two groups of `k` plants the chance of the rarest result, in one direction,
is less than `1/100` exactly if `k` is at least five, that is, from ten plants on. -/
theorem ten_plants_one_direction (k : ℕ) :
    (1 : ℚ) / Nat.choose (2 * k) k < 1 / 100 ↔ 5 ≤ k := by
  have p : (0 : ℚ) < Nat.choose (2 * k) k := by exact_mod_cast Nat.choose_pos (by omega)
  rw [div_lt_div_iff₀ p (by norm_num)]
  constructor
  · intro h
    by_contra hk
    have : Nat.choose (2 * k) k ≤ 70 := halves_mono (show k ≤ 4 by omega)
    have : (Nat.choose (2 * k) k : ℚ) ≤ 70 := by exact_mod_cast this
    linarith
  · intro hk
    have : 252 ≤ Nat.choose (2 * k) k := halves_mono hk
    have : (252 : ℚ) ≤ Nat.choose (2 * k) k := by exact_mod_cast this
    linarith

/-- Assignment `shuffled`: the same holds in both directions, where the rarest result has twice the
chance. -/
theorem ten_plants_both_directions (k : ℕ) :
    (2 : ℚ) / Nat.choose (2 * k) k < 1 / 100 ↔ 5 ≤ k := by
  have p : (0 : ℚ) < Nat.choose (2 * k) k := by exact_mod_cast Nat.choose_pos (by omega)
  rw [div_lt_div_iff₀ p (by norm_num)]
  constructor
  · intro h
    by_contra hk
    have : Nat.choose (2 * k) k ≤ 70 := halves_mono (show k ≤ 4 by omega)
    have : (Nat.choose (2 * k) k : ℚ) ≤ 70 := by exact_mod_cast this
    linarith
  · intro hk
    have : 252 ≤ Nat.choose (2 * k) k := halves_mono hk
    have : (252 : ℚ) ≤ Nat.choose (2 * k) k := by exact_mod_cast this
    linarith

end Shuffled

/-! ### One function, looked at from outside -/

section Family

/-- The sum of all `w(x) e^(η x)` for `x` in the finite set `s`. -/
noncomputable def Z (s : Finset ℝ) (w : ℝ → ℝ) (η : ℝ) : ℝ := ∑ x ∈ s, w x * Real.exp (η * x)

/-- The function `A` of the assignment, the logarithm of that sum. -/
noncomputable def A (s : Finset ℝ) (w : ℝ → ℝ) (η : ℝ) : ℝ := Real.log (Z s w η)

/-- The chance of `x` in the family. -/
noncomputable def law (s : Finset ℝ) (w : ℝ → ℝ) (η x : ℝ) : ℝ := w x * Real.exp (η * x) / Z s w η

/-- The possible totals. -/
noncomputable def totals (s t : Finset ℝ) : Finset ℝ := (s ×ˢ t).image fun p => p.1 + p.2

/-- The weight of a total `z`: the sum of the products of the weights over all `x + y = z`. -/
noncomputable def totalWeight (s t : Finset ℝ) (v w : ℝ → ℝ) (z : ℝ) : ℝ :=
  ∑ p ∈ s ×ˢ t with p.1 + p.2 = z, v p.1 * w p.2

theorem Z_pos {s : Finset ℝ} {w : ℝ → ℝ} (hs : s.Nonempty) (hw : ∀ x ∈ s, 0 < w x) (η : ℝ) :
    0 < Z s w η := sum_pos (fun x hx => mul_pos (hw x hx) (Real.exp_pos _)) hs

/-- For the total of two families the sums are multiplied. -/
theorem Z_total (s t : Finset ℝ) (v w : ℝ → ℝ) (η : ℝ) :
    Z (totals s t) (totalWeight s t v w) η = Z s v η * Z t w η := by
  have e : ∀ z ∈ totals s t, totalWeight s t v w z * Real.exp (η * z) =
      ∑ p ∈ s ×ˢ t with p.1 + p.2 = z, v p.1 * Real.exp (η * p.1) * (w p.2 * Real.exp (η * p.2)) := by
    intro z _
    rw [totalWeight, sum_mul]
    refine sum_congr rfl fun p hp => ?_
    rw [← (mem_filter.1 hp).2, mul_add, Real.exp_add]
    ring
  rw [Z, sum_congr rfl e, totals, sum_fiberwise_of_maps_to fun p hp => mem_image_of_mem _ hp,
    sum_product, Z, Z, sum_mul_sum]

/-- Assignment `one-family-many-faces`: the function `A` of the total is the sum of the two functions. -/
theorem A_total {s t : Finset ℝ} {v w : ℝ → ℝ} (hs : s.Nonempty) (ht : t.Nonempty)
    (hv : ∀ x ∈ s, 0 < v x) (hw : ∀ x ∈ t, 0 < w x) (η : ℝ) :
    A (totals s t) (totalWeight s t v w) η = A s v η + A t w η := by
  rw [A, Z_total, Real.log_mul (Z_pos hs hv η).ne' (Z_pos ht hw η).ne', A, A]

/-- Assignment `one-family-many-faces`: for the total of two dice with the same weights the function `A` is
twice the function of one die. -/
theorem A_two_dice {s : Finset ℝ} {w : ℝ → ℝ} (hs : s.Nonempty) (hw : ∀ x ∈ s, 0 < w x) (η : ℝ) :
    A (totals s s) (totalWeight s s w w) η = 2 * A s w η := by
  rw [A_total hs hs hw hw, two_mul]

theorem Z_double (s : Finset ℝ) (w : ℝ → ℝ) (η : ℝ) : Z s (fun x => 2 * w x) η = 2 * Z s w η := by
  simp only [Z, mul_sum, mul_assoc]

/-- Assignment `one-family-many-faces`: if all weights are doubled, `A` grows by `log 2`. -/
theorem A_double {s : Finset ℝ} {w : ℝ → ℝ} (hs : s.Nonempty) (hw : ∀ x ∈ s, 0 < w x) (η : ℝ) :
    A s (fun x => 2 * w x) η = A s w η + Real.log 2 := by
  rw [A, Z_double, Real.log_mul two_ne_zero (Z_pos hs hw η).ne', A, add_comm]

/-- Assignment `one-family-many-faces`: if all weights are doubled, the law stays the same. -/
theorem law_double (s : Finset ℝ) (w : ℝ → ℝ) (η x : ℝ) :
    law s (fun x => 2 * w x) η x = law s w η x := by
  rw [law, law, Z_double, mul_assoc, mul_div_mul_left _ _ two_ne_zero]

/-- The function `A` of the coin with the values `0` and `1` and both weights `1`. -/
theorem A_coin (η : ℝ) : A {0, 1} (fun _ => 1) η = Real.log (1 + Real.exp η) := by
  rw [A, Z, sum_pair zero_ne_one]; simp

/-- The values of `η u - A(η)` for the coin, over all real `η`. -/
noncomputable def coinValues (u : ℝ) : Set ℝ := Set.range fun η => η * u - A {0, 1} (fun _ => 1) η

/-- Assignment `one-family-many-faces`: for `0 < u < 1` the greatest value is
`u log u + (1 - u) log (1 - u)`. -/
theorem coin_greatest {u : ℝ} (h0 : 0 < u) (h1 : u < 1) :
    IsGreatest (coinValues u) (u * Real.log u + (1 - u) * Real.log (1 - u)) := by
  have h1' : 0 < 1 - u := by linarith
  constructor
  · refine ⟨Real.log (u / (1 - u)), ?_⟩
    simp only [A_coin]
    rw [Real.exp_log (by positivity), show 1 + u / (1 - u) = (1 - u)⁻¹ by field_simp; ring,
      Real.log_inv, Real.log_div h0.ne' h1'.ne']
    ring
  · rintro _ ⟨η, rfl⟩
    simp only [A_coin]
    have E := Real.exp_pos η
    have D : 0 < 1 + Real.exp η := by linarith
    have a := Real.log_le_sub_one_of_pos (show 0 < Real.exp η / (1 + Real.exp η) / u by positivity)
    have b := Real.log_le_sub_one_of_pos (show 0 < 1 / (1 + Real.exp η) / (1 - u) by positivity)
    rw [Real.log_div (by positivity) h0.ne', Real.log_div E.ne' D.ne', Real.log_exp] at a
    rw [Real.log_div (by positivity) h1'.ne', Real.log_div one_ne_zero D.ne', Real.log_one] at b
    have a' := mul_le_mul_of_nonneg_left a h0.le
    have b' := mul_le_mul_of_nonneg_left b h1'.le
    have s : u * (Real.exp η / (1 + Real.exp η) / u - 1) +
        (1 - u) * (1 / (1 + Real.exp η) / (1 - u) - 1) = 0 := by
      field_simp; ring
    linarith

/-- Assignment `one-family-many-faces`: for `u = 0` the supremum is `0`, and it is not reached. -/
theorem coin_zero : IsLUB (coinValues 0) 0 ∧ 0 ∉ coinValues 0 := by
  have neg : ∀ η : ℝ, η * 0 - A {0, 1} (fun _ => 1) η < 0 := fun η => by
    have := Real.log_pos (show 1 < 1 + Real.exp η by linarith [Real.exp_pos η])
    rw [A_coin]; linarith
  refine ⟨⟨?_, fun b hb => ?_⟩, ?_⟩
  · rintro _ ⟨η, rfl⟩; exact (neg η).le
  · have lim : Filter.Tendsto (fun η : ℝ => η * 0 - A {0, 1} (fun _ => 1) η) Filter.atBot
        (nhds 0) := by
      have h1 : Filter.Tendsto (fun η : ℝ => 1 + Real.exp η) Filter.atBot (nhds (1 + 0)) :=
        tendsto_const_nhds.add Real.tendsto_exp_atBot
      have h2 := (h1.log (by norm_num)).neg
      simpa [A_coin] using h2
    exact le_of_tendsto lim (Filter.Eventually.of_forall fun η => hb ⟨η, rfl⟩)
  · rintro ⟨η, h⟩; exact (neg η).ne h

/-- The two sides of the coin can be exchanged. -/
theorem coinValues_one : coinValues 1 = coinValues 0 := by
  have e : ∀ η : ℝ, η * 1 - A {0, 1} (fun _ => 1) η = -η * 0 - A {0, 1} (fun _ => 1) (-η) := by
    intro η
    rw [A_coin, A_coin, show 1 + Real.exp η = Real.exp η * (1 + Real.exp (-η)) by
      rw [mul_add, ← Real.exp_add]; simp [add_comm], Real.log_mul (Real.exp_pos _).ne'
        (by positivity), Real.log_exp]
    ring
  ext v
  constructor
  · rintro ⟨η, rfl⟩; exact ⟨-η, (e η).symm⟩
  · rintro ⟨η, rfl⟩; exact ⟨-η, by simpa using e (-η)⟩

/-- Assignment `one-family-many-faces`: for `u = 1` the supremum is `0`, and it is not reached. -/
theorem coin_one : IsLUB (coinValues 1) 0 ∧ 0 ∉ coinValues 1 := coinValues_one ▸ coin_zero

end Family

/-! ### Who is the best player? -/

section Players

/-- The chance to win with an advantage `t` in strength. -/
noncomputable def sigma (t : ℝ) : ℝ := 1 / (1 + Real.exp (-t))

/-- The chance of one result: `b` says whether the player with the advantage `t` wins. The other player has
the advantage `-t`. -/
noncomputable def game (b : Bool) (t : ℝ) : ℝ := if b then sigma t else sigma (-t)

/-- The chance of a list of results of three independent games: `r i` says whether player `i` wins against
the next player, where the player after the last one is the first one. -/
noncomputable def chance (r : Fin 3 → Bool) (s : Fin 3 → ℝ) : ℝ := ∏ i, game (r i) (s i - s (i + 1))

/-- There are strengths at which the chance of the list of results is greatest. -/
def HasBest (r : Fin 3 → Bool) : Prop := ∃ s, ∀ t, chance r t ≤ chance r s

theorem sigma_pos (t : ℝ) : 0 < sigma t := by unfold sigma; positivity

theorem sigma_strictMono : StrictMono sigma := by
  intro a b h
  unfold sigma
  have := Real.exp_lt_exp.2 (neg_lt_neg h)
  exact one_div_lt_one_div_of_lt (by positivity) (by linarith)

/-- The two players of a game win with chances that add up to one. -/
theorem sigma_add (t : ℝ) : sigma t + sigma (-t) = 1 := by
  unfold sigma
  have : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
  rw [neg_neg]
  field_simp
  linarith

theorem game_pos (b : Bool) (t : ℝ) : 0 < game b t := by
  cases b <;> simp [game, sigma_pos]

theorem chance_eq (r : Fin 3 → Bool) (a b c : ℝ) :
    chance r ![a, b, c] = game (r 0) (a - b) * game (r 1) (b - c) * game (r 2) (c - a) := by
  simp [chance, Fin.prod_univ_three]

/-- Three advantages round a circle add up to zero, and then the product is at most `1/8`. -/
theorem circle_le {a b c : ℝ} (h : a + b + c = 0) : sigma a * sigma b * sigma c ≤ 1 / 8 := by
  have k : ∀ t : ℝ, 2 * Real.exp (-t / 2) ≤ 1 + Real.exp (-t) := fun t => by
    have : Real.exp (-t) = Real.exp (-t / 2) ^ 2 := by rw [← Real.exp_natCast_mul]; congr 1; ring
    nlinarith [sq_nonneg (Real.exp (-t / 2) - 1)]
  have e : Real.exp (-a / 2) * Real.exp (-b / 2) * Real.exp (-c / 2) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add, show -a / 2 + -b / 2 + -c / 2 = 0 by linarith, Real.exp_zero]
  have m : (8 : ℝ) ≤ (1 + Real.exp (-a)) * (1 + Real.exp (-b)) * (1 + Real.exp (-c)) := by
    calc (8 : ℝ) = 2 * Real.exp (-a / 2) * (2 * Real.exp (-b / 2)) * (2 * Real.exp (-c / 2)) := by
          linear_combination (-8) * e
      _ ≤ _ := by gcongr <;> exact k _
  unfold sigma
  rw [one_div_mul_one_div, one_div_mul_one_div]
  exact one_div_le_one_div_of_le (by norm_num) m

/-- If all three games go round in the same direction, equal strengths are best. -/
theorem hasBest_circle (b : Bool) : HasBest fun _ => b := by
  refine ⟨0, fun t => ?_⟩
  have e : chance (fun _ => b) 0 = 1 / 8 := by
    cases b <;> simp [chance, game, sigma] <;> norm_num
  rw [e, chance, Fin.prod_univ_three]
  cases b
  · simp only [game, Bool.false_eq_true, ite_false]
    exact circle_le (by simp only [Fin.isValue, zero_add, Fin.reduceAdd]; ring)
  · simp only [game, ite_true]
    exact circle_le (by simp only [Fin.isValue, zero_add, Fin.reduceAdd]; ring)

/-- If two of three positive factors grow, the product grows. -/
theorem grow {x y x' y' z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (h : x < x') (h' : y < y') :
    x * y * z < x' * y' * z :=
  mul_lt_mul_of_pos_right (mul_lt_mul'' h h' hx.le hy.le) hz

/-- If the three games do not go round, one player wins both games, and more strength for this player
makes the chance of the results larger. -/
theorem not_hasBest {r : Fin 3 → Bool} (h : ¬ ∃ b, r = fun _ => b) : ¬ HasBest r := by
  rintro ⟨s, hs⟩
  -- the player with the advantage wins, and the advantage grows
  have won : ∀ x y : ℝ, x < y → game true x < game true y := fun x y h => by
    simpa [game] using sigma_strictMono h
  -- the player with the advantage `x` loses, and the advantage becomes smaller
  have lost : ∀ x y : ℝ, y < x → game false x < game false y := fun x y h => by
    simpa [game] using sigma_strictMono (neg_lt_neg h)
  have key : ∃ a b c : ℝ, chance r ![s 0, s 1, s 2] < chance r ![a, b, c] := by
    have P := game_pos
    simp only [chance_eq]
    have zero : r 0 = true → r 2 = false → ∃ a b c : ℝ,
        game (r 0) (s 0 - s 1) * game (r 1) (s 1 - s 2) * game (r 2) (s 2 - s 0) <
          game (r 0) (a - b) * game (r 1) (b - c) * game (r 2) (c - a) := fun h0 h2 => by
      refine ⟨s 0 + 1, s 1, s 2, ?_⟩
      rw [h0, h2]
      have := grow (P _ _) (P _ _) (P (r 1) (s 1 - s 2))
        (won (s 0 - s 1) (s 0 + 1 - s 1) (by linarith))
        (lost (s 2 - s 0) (s 2 - (s 0 + 1)) (by linarith))
      linarith
    have one : r 1 = true → r 0 = false → ∃ a b c : ℝ,
        game (r 0) (s 0 - s 1) * game (r 1) (s 1 - s 2) * game (r 2) (s 2 - s 0) <
          game (r 0) (a - b) * game (r 1) (b - c) * game (r 2) (c - a) := fun h1 h0 => by
      refine ⟨s 0, s 1 + 1, s 2, ?_⟩
      rw [h0, h1]
      exact grow (P _ _) (P _ _) (P (r 2) (s 2 - s 0))
        (lost (s 0 - s 1) (s 0 - (s 1 + 1)) (by linarith))
        (won (s 1 - s 2) (s 1 + 1 - s 2) (by linarith))
    have two : r 2 = true → r 1 = false → ∃ a b c : ℝ,
        game (r 0) (s 0 - s 1) * game (r 1) (s 1 - s 2) * game (r 2) (s 2 - s 0) <
          game (r 0) (a - b) * game (r 1) (b - c) * game (r 2) (c - a) := fun h2 h1 => by
      refine ⟨s 0, s 1, s 2 + 1, ?_⟩
      rw [h1, h2]
      have := grow (P _ _) (P _ _) (P (r 0) (s 0 - s 1))
        (lost (s 1 - s 2) (s 1 - (s 2 + 1)) (by linarith))
        (won (s 2 - s 0) (s 2 + 1 - s 0) (by linarith))
      linarith
    rcases h0 : r 0 <;> rcases h1 : r 1 <;> rcases h2 : r 2 <;> simp only [h0, h1, h2] at zero one two
    · exact absurd ⟨false, by ext i; fin_cases i <;> simp [h0, h1, h2]⟩ h
    · exact two trivial trivial
    · exact one trivial trivial
    · exact one trivial trivial
    · exact zero trivial trivial
    · exact two trivial trivial
    · exact zero trivial trivial
    · exact absurd ⟨true, by ext i; fin_cases i <;> simp [h0, h1, h2]⟩ h
  have es : s = ![s 0, s 1, s 2] := by ext i; fin_cases i <;> rfl
  obtain ⟨a, b, c, h⟩ := key
  rw [← es] at h
  exact absurd (hs _) (not_le.2 h)

/-- Assignment `rank-the-players`: exactly the two circles have best strengths. -/
theorem hasBest_iff (r : Fin 3 → Bool) : HasBest r ↔ ∃ b, r = fun _ => b := by
  constructor
  · intro h
    by_contra h'
    exact not_hasBest h' h
  · rintro ⟨b, rfl⟩; exact hasBest_circle b

/-- Assignment `rank-the-players`: there are eight lists of results, and for exactly two of them there are
best strengths. -/
theorem two_of_eight : Fintype.card (Fin 3 → Bool) = 8 ∧ Nat.card {r // HasBest r} = 2 := by
  refine ⟨by simp, ?_⟩
  have e : {r | HasBest r} = Set.range fun (b : Bool) (_ : Fin 3) => b := by
    ext r
    simp only [Set.mem_ofPred_eq, hasBest_iff, Set.mem_range, eq_comm]
  have inj : Function.Injective fun (b : Bool) (_ : Fin 3) => b := fun a b h => congrFun h 0
  change Nat.card ↥{r | HasBest r} = 2
  rw [e, Nat.card_range_of_injective inj]
  simp

end Players

end Arche.Drills.Claims.ChanceAndLines
