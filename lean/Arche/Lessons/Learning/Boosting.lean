import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Basic.Real.Sign
import Mathlib.Tactic

/-!
# AdaBoost and its margins

`prob.learning.boosting.proof`. The rounds are counted from `0`.
-/

namespace Arche.Lessons.Learning.Boosting

open Finset

variable {X : Type*} {n : ℕ}

open Classical in
/-- The weighted error of the function `h` for the weights `D`. -/
noncomputable def werr (x : Fin n → X) (y : Fin n → ℝ) (h : X → ℝ) (D : Fin n → ℝ) : ℝ :=
  ∑ i with h (x i) ≠ y i, D i

/-- The coefficient `α` for the error `ε`. -/
noncomputable def coeff (ε : ℝ) : ℝ := 1 / 2 * Real.log ((1 - ε) / ε)

/-- The normalising factor of a round with the coefficient `α`. -/
noncomputable def norma (x : Fin n → X) (y : Fin n → ℝ) (h : X → ℝ) (D : Fin n → ℝ) (α : ℝ) : ℝ :=
  ∑ i, D i * Real.exp (-α * y i * h (x i))

/-- The weights of AdaBoost: they start with `1 / n`. -/
noncomputable def D (x : Fin n → X) (y : Fin n → ℝ) (h : ℕ → X → ℝ) : ℕ → Fin n → ℝ
  | 0 => fun _ => 1 / n
  | t + 1 => fun i =>
      D x y h t i * Real.exp (-coeff (werr x y (h t) (D x y h t)) * y i * h t (x i)) /
        norma x y (h t) (D x y h t) (coeff (werr x y (h t) (D x y h t)))

section

variable (x : Fin n → X) (y : Fin n → ℝ) (h : ℕ → X → ℝ)

/-- The error `ε_t`. -/
noncomputable def err (t : ℕ) : ℝ := werr x y (h t) (D x y h t)

/-- The coefficient `α_t`. -/
noncomputable def α (t : ℕ) : ℝ := coeff (err x y h t)

/-- The normalising factor `Z_t`. -/
noncomputable def Z (t : ℕ) : ℝ := norma x y (h t) (D x y h t) (α x y h t)

/-- The number `G_i = y_i ∑ α_t h_t (x_i)` after `T` rounds. -/
noncomputable def G (T : ℕ) (i : Fin n) : ℝ := y i * ∑ t ∈ range T, α x y h t * h t (x i)

/-- The margin of the example `i` after `T` rounds. -/
noncomputable def margin (T : ℕ) (i : Fin n) : ℝ := G x y h T i / ∑ t ∈ range T, α x y h t

open Classical in
/-- The share of the examples with a margin of at most `θ`. -/
noncomputable def share (T : ℕ) (θ : ℝ) : ℝ := (#{i | margin x y h T i ≤ θ} : ℝ) / n

end

variable {x : Fin n → X} {y : Fin n → ℝ} {h : ℕ → X → ℝ}

theorem coeff_pos {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 2) : 0 < coeff ε := by
  have : 1 < (1 - ε) / ε := (one_lt_div h0).2 (by linarith)
  have := Real.log_pos this
  unfold coeff
  linarith

theorem exp_coeff {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) : Real.exp (coeff ε) = √((1 - ε) / ε) := by
  have : 0 < (1 - ε) / ε := div_pos (by linarith) h0
  rw [coeff, Real.sqrt_eq_rpow, Real.rpow_def_of_pos this, mul_comm]

theorem D_succ (t : ℕ) (i : Fin n) :
    D x y h (t + 1) i = D x y h t i * Real.exp (-α x y h t * y i * h t (x i)) / Z x y h t := rfl

/-- Step 1, for weights with the sum `1`. -/
theorem norma_eq (y : Fin n → ℝ) (hy : ∀ i, y i = 1 ∨ y i = -1) (g : X → ℝ)
    (hg : ∀ a, g a = 1 ∨ g a = -1) (w : Fin n → ℝ) (hw : ∑ i, w i = 1)
    (h0 : 0 < werr x y g w) (h1 : werr x y g w < 1) :
    norma x y g w (coeff (werr x y g w)) = 2 * √(werr x y g w * (1 - werr x y g w)) := by
  classical
  set ε := werr x y g w with hε
  have hc : ∑ i with ¬ g (x i) ≠ y i, w i = 1 - ε := by
    have := sum_filter_add_sum_filter_not univ (fun i => g (x i) ≠ y i) w
    rw [hw] at this
    have e : ∑ i with g (x i) ≠ y i, w i = ε := by rw [hε, werr]
    linarith
  have e1 : ∑ i with g (x i) ≠ y i, w i * Real.exp (-coeff ε * y i * g (x i)) =
      ε * Real.exp (coeff ε) := by
    have e : ∑ i with g (x i) ≠ y i, w i = ε := by rw [hε, werr]
    rw [← e, sum_mul, e]
    refine sum_congr rfl fun i hi => ?_
    have hne := (mem_filter.1 hi).2
    congr 2
    rcases hy i with a | a <;> rcases hg (x i) with b | b <;> rw [a, b] at hne ⊢ <;> simp at hne ⊢
  have e2 : ∑ i with ¬ g (x i) ≠ y i, w i * Real.exp (-coeff ε * y i * g (x i)) =
      (1 - ε) * Real.exp (-coeff ε) := by
    rw [← hc, sum_mul]
    refine sum_congr rfl fun i hi => ?_
    have heq := not_not.1 (mem_filter.1 hi).2
    congr 2
    rw [heq]
    rcases hy i with a | a <;> rw [a] <;> ring
  have h1' : 0 < 1 - ε := by linarith
  rw [norma, ← sum_filter_add_sum_filter_not univ (fun i => g (x i) ≠ y i), e1, e2, Real.exp_neg,
    exp_coeff h0 h1, Real.sqrt_div h1'.le, Real.sqrt_mul h0.le]
  have s1 := Real.sq_sqrt h0.le
  have s2 := Real.sq_sqrt h1'.le
  have p1 := Real.sqrt_pos.2 h0
  have p2 := Real.sqrt_pos.2 h1'
  field_simp
  rw [s1, s2]
  ring

/-- All weights have the sum `1`, as long as the errors lie between `0` and `1`. -/
theorem sum_D (hn : 1 ≤ n) (hy : ∀ i, y i = 1 ∨ y i = -1) (hh : ∀ t a, h t a = 1 ∨ h t a = -1)
    (T : ℕ) (hε : ∀ t < T, 0 < err x y h t ∧ err x y h t < 1) :
    ∀ t ≤ T, ∑ i, D x y h t i = 1 := by
  intro t
  induction t with
  | zero =>
    intro _
    have : (n : ℝ) ≠ 0 := by positivity
    simp [D, this]
  | succ t ih =>
    intro ht
    obtain ⟨h0, h1⟩ := hε t (by omega)
    have hz : Z x y h t = _ := norma_eq y hy (h t) (hh t) (D x y h t) (ih (by omega)) h0 h1
    have hpos : 0 < Z x y h t := by
      rw [hz]
      have h1' : werr x y (h t) (D x y h t) < 1 := h1
      exact mul_pos two_pos (Real.sqrt_pos.2 (mul_pos h0 (by linarith)))
    simp only [D_succ]
    rw [← sum_div]
    exact div_self hpos.ne'

/-- Step 1: `Z_t = 2 √(ε_t (1 - ε_t))`. -/
theorem Z_eq (hn : 1 ≤ n) (hy : ∀ i, y i = 1 ∨ y i = -1) (hh : ∀ t a, h t a = 1 ∨ h t a = -1)
    (T : ℕ) (hε : ∀ t < T, 0 < err x y h t ∧ err x y h t < 1) (t : ℕ) (ht : t < T) :
    Z x y h t = 2 * √(err x y h t * (1 - err x y h t)) :=
  norma_eq y hy (h t) (hh t) (D x y h t) (sum_D hn hy hh T hε t ht.le) (hε t ht).1 (hε t ht).2

theorem Z_pos (hn : 1 ≤ n) (hy : ∀ i, y i = 1 ∨ y i = -1) (hh : ∀ t a, h t a = 1 ∨ h t a = -1)
    (T : ℕ) (hε : ∀ t < T, 0 < err x y h t ∧ err x y h t < 1) (t : ℕ) (ht : t < T) :
    0 < Z x y h t := by
  rw [Z_eq hn hy hh T hε t ht]
  exact mul_pos two_pos (Real.sqrt_pos.2 (mul_pos (hε t ht).1 (by linarith [(hε t ht).2])))

/-- Step 2, the weights: `D_{T+1} (i)` is `e ^ {-G_i} / n` divided by the product of the `Z_t`. -/
theorem D_eq (T : ℕ) (hZ : ∀ t < T, 0 < Z x y h t) (i : Fin n) :
    ∀ t ≤ T, D x y h t i = 1 / n * Real.exp (-G x y h t i) / ∏ s ∈ range t, Z x y h s := by
  intro t
  induction t with
  | zero => intro _; simp [D, G]
  | succ t ih =>
    intro ht
    have hz := (hZ t (by omega)).ne'
    have hp : ∏ s ∈ range t, Z x y h s ≠ 0 :=
      prod_ne_zero_iff.2 fun s hs => (hZ s (by have := mem_range.1 hs; omega)).ne'
    have e : Real.exp (-G x y h (t + 1) i) =
        Real.exp (-G x y h t i) * Real.exp (-α x y h t * y i * h t (x i)) := by
      rw [← Real.exp_add]
      congr 1
      simp only [G, sum_range_succ]
      ring
    rw [D_succ, ih (by omega), prod_range_succ, e]
    field_simp

/-- Step 2: the mean of `e ^ {-G_i}` is the product of the `Z_t`. -/
theorem mean_exp (hn : 1 ≤ n) (hy : ∀ i, y i = 1 ∨ y i = -1)
    (hh : ∀ t a, h t a = 1 ∨ h t a = -1) (T : ℕ)
    (hε : ∀ t < T, 0 < err x y h t ∧ err x y h t < 1) :
    1 / (n : ℝ) * ∑ i, Real.exp (-G x y h T i) = ∏ t ∈ range T, Z x y h t := by
  have hZ := Z_pos hn hy hh T hε
  have hp : ∏ s ∈ range T, Z x y h s ≠ 0 :=
    prod_ne_zero_iff.2 fun s hs => (hZ s (mem_range.1 hs)).ne'
  have h1 := sum_D hn hy hh T hε T le_rfl
  rw [sum_congr rfl fun i _ => D_eq T hZ i T le_rfl, ← sum_div, ← mul_sum, div_eq_one_iff_eq hp] at h1
  exact h1

/-- The factor of one round in part (a). -/
noncomputable def factor (θ ε : ℝ) : ℝ := 2 * √(ε ^ (1 - θ) * (1 - ε) ^ (1 + θ))

theorem factor_eq {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) (θ : ℝ) :
    Real.exp (θ * coeff ε) * (2 * √(ε * (1 - ε))) = factor θ ε := by
  have h1' : 0 < 1 - ε := by linarith
  have e : ∀ a : ℝ, 0 < a → √a = Real.exp (1 / 2 * Real.log a) := by
    intro a ha
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos ha, mul_comm]
  rw [factor, e _ (mul_pos h0 h1'), e _ (mul_pos (Real.rpow_pos_of_pos h0 _)
    (Real.rpow_pos_of_pos h1' _)), Real.log_mul h0.ne' h1'.ne', Real.log_mul
    (Real.rpow_pos_of_pos h0 _).ne' (Real.rpow_pos_of_pos h1' _).ne', Real.log_rpow h0,
    Real.log_rpow h1', coeff, Real.log_div h1'.ne' h0.ne', mul_left_comm, ← Real.exp_add]
  congr 2
  ring

theorem sum_α_pos {T : ℕ} (hT : 1 ≤ T) (hε : ∀ t < T, 0 < err x y h t ∧ err x y h t < 1 / 2) :
    0 < ∑ t ∈ range T, α x y h t :=
  sum_pos (fun t ht => coeff_pos (hε t (mem_range.1 ht)).1 (hε t (mem_range.1 ht)).2)
    ⟨0, mem_range.2 hT⟩

/-- Step 3, part (a). -/
theorem share_le (hn : 1 ≤ n) (hy : ∀ i, y i = 1 ∨ y i = -1)
    (hh : ∀ t a, h t a = 1 ∨ h t a = -1) {T : ℕ} (hT : 1 ≤ T)
    (hε : ∀ t < T, 0 < err x y h t ∧ err x y h t < 1 / 2) (θ : ℝ) :
    share x y h T θ ≤ ∏ t ∈ range T, factor θ (err x y h t) := by
  classical
  have hε' : ∀ t < T, 0 < err x y h t ∧ err x y h t < 1 := fun t ht =>
    ⟨(hε t ht).1, (hε t ht).2.trans (by norm_num)⟩
  set a := ∑ t ∈ range T, α x y h t with ha
  have hapos : 0 < a := sum_α_pos hT hε
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  calc share x y h T θ
      = 1 / n * ∑ i, if margin x y h T i ≤ θ then (1 : ℝ) else 0 := by
        rw [share, sum_boole]; ring
    _ ≤ 1 / n * ∑ i, Real.exp (θ * a - G x y h T i) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (by positivity)
        split_ifs with hm
        · have : G x y h T i ≤ θ * a := (div_le_iff₀ hapos).1 hm
          exact Real.one_le_exp (by linarith)
        · exact (Real.exp_pos _).le
    _ = Real.exp (θ * a) * (1 / n * ∑ i, Real.exp (-G x y h T i)) := by
        rw [mul_left_comm, mul_sum (a := Real.exp (θ * a))]
        congr 1
        refine sum_congr rfl fun i _ => ?_
        rw [← Real.exp_add, sub_eq_add_neg]
    _ = ∏ t ∈ range T, Real.exp (θ * α x y h t) * Z x y h t := by
        rw [mean_exp hn hy hh T hε', ha, mul_sum, Real.exp_sum, prod_mul_distrib]
    _ = _ := by
        refine prod_congr rfl fun t ht => ?_
        have ht := mem_range.1 ht
        rw [Z_eq hn hy hh T hε' t ht, α, factor_eq (hε' t ht).1 (hε' t ht).2]

/-- The logarithm of the square of the factor, as a function of `s = 1 - 2 ε`. -/
noncomputable def lam (θ s : ℝ) : ℝ := (1 - θ) * Real.log (1 - s) + (1 + θ) * Real.log (1 + s)

/-- The number `ρ` of part (b). -/
noncomputable def rho (θ γ : ℝ) : ℝ := √((1 - 2 * γ) ^ (1 - θ) * (1 + 2 * γ) ^ (1 + θ))

theorem sqrt_eq_exp_lam {s : ℝ} (h0 : 0 < 1 - s) (h1 : 0 < 1 + s) (θ : ℝ) :
    √((1 - s) ^ (1 - θ) * (1 + s) ^ (1 + θ)) = Real.exp (lam θ s / 2) := by
  have p1 := Real.rpow_pos_of_pos h0 (1 - θ)
  have p2 := Real.rpow_pos_of_pos h1 (1 + θ)
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (mul_pos p1 p2), Real.log_mul p1.ne' p2.ne',
    Real.log_rpow h0, Real.log_rpow h1, lam]
  congr 1
  ring

theorem factor_eq_exp_lam {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) (θ : ℝ) :
    factor θ ε = Real.exp (lam θ (1 - 2 * ε) / 2) := by
  have h1' : 0 < 1 - ε := by linarith
  rw [← sqrt_eq_exp_lam (by linarith) (by linarith), factor,
    show 1 - (1 - 2 * ε) = 2 * ε by ring, show 1 + (1 - 2 * ε) = 2 * (1 - ε) by ring,
    Real.mul_rpow two_pos.le h0.le, Real.mul_rpow two_pos.le h1'.le, mul_mul_mul_comm,
    ← Real.rpow_add two_pos, show 1 - θ + (1 + θ) = 2 by ring, Real.rpow_two,
    Real.sqrt_mul (sq_nonneg (2 : ℝ)), Real.sqrt_sq two_pos.le]

theorem hasDerivAt_log_sub {s : ℝ} (h : s < 1) :
    HasDerivAt (fun s : ℝ => Real.log (1 - s)) (-1 / (1 - s)) s :=
  ((hasDerivAt_id s).const_sub 1).log (by simp only [id]; linarith)

theorem hasDerivAt_log_add {s : ℝ} (h : -1 < s) :
    HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 / (1 + s)) s :=
  ((hasDerivAt_id s).const_add 1).log (by simp only [id]; linarith)

theorem hasDerivAt_lam (θ : ℝ) {s : ℝ} (h0 : -1 < s) (h1 : s < 1) :
    HasDerivAt (lam θ) (2 * (θ - s) / (1 - s ^ 2)) s := by
  have h := ((hasDerivAt_log_sub h1).const_mul (1 - θ)).add
    ((hasDerivAt_log_add h0).const_mul (1 + θ))
  refine h.congr_deriv ?_
  have a : 1 - s ≠ 0 := by linarith
  have b : 1 + s ≠ 0 := by linarith
  have c : 1 - s ^ 2 ≠ 0 := by
    rw [show 1 - s ^ 2 = (1 - s) * (1 + s) by ring]; exact mul_ne_zero a b
  field_simp
  ring

/-- Step 4: the logarithm decreases beyond `θ`. -/
theorem lam_le {θ r s : ℝ} (hθ : -1 < θ) (h1 : θ ≤ r) (h2 : r ≤ s) (h3 : s < 1) :
    lam θ s ≤ lam θ r := by
  have anti : AntitoneOn (lam θ) (Set.Ico θ 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ico θ 1)
    · exact fun z hz =>
        (hasDerivAt_lam θ (hθ.trans_le hz.1) hz.2).continuousAt.continuousWithinAt
    · rw [interior_Ico]
      exact fun z hz =>
        (hasDerivAt_lam θ (hθ.trans hz.1) hz.2).differentiableAt.differentiableWithinAt
    · rw [interior_Ico]
      intro z hz
      rw [(hasDerivAt_lam θ (hθ.trans hz.1) hz.2).deriv]
      apply div_nonpos_of_nonpos_of_nonneg
      · linarith [hz.1]
      · nlinarith [hz.1, hz.2]
  exact anti ⟨h1, h2.trans_lt h3⟩ ⟨h1.trans h2, h3⟩ h2

/-- The function `κ` of the last step. -/
noncomputable def kap (s : ℝ) : ℝ :=
  Real.log (1 - s) + Real.log (1 + s) + s / 2 * (Real.log (1 + s) - Real.log (1 - s))

/-- The derivative of `κ`. -/
noncomputable def kap' (s : ℝ) : ℝ :=
  1 / 2 * (Real.log (1 + s) - Real.log (1 - s)) - s / (1 - s ^ 2)

theorem hasDerivAt_kap {s : ℝ} (h0 : -1 < s) (h1 : s < 1) : HasDerivAt kap (kap' s) s := by
  have h := ((hasDerivAt_log_sub h1).add (hasDerivAt_log_add h0)).add
    (((hasDerivAt_id s).div_const 2).mul ((hasDerivAt_log_add h0).sub (hasDerivAt_log_sub h1)))
  refine h.congr_deriv ?_
  have a : 1 - s ≠ 0 := by linarith
  have b : 1 + s ≠ 0 := by linarith
  have c : 1 - s ^ 2 ≠ 0 := by
    rw [show 1 - s ^ 2 = (1 - s) * (1 + s) by ring]; exact mul_ne_zero a b
  simp only [kap', id, Pi.sub_apply]
  field_simp
  ring

theorem hasDerivAt_kap' {s : ℝ} (h0 : -1 < s) (h1 : s < 1) :
    HasDerivAt kap' (-(2 * s ^ 2) / (1 - s ^ 2) ^ 2) s := by
  have a : 1 - s ≠ 0 := by linarith
  have b : 1 + s ≠ 0 := by linarith
  have c : 1 - s ^ 2 ≠ 0 := by
    rw [show 1 - s ^ 2 = (1 - s) * (1 + s) by ring]; exact mul_ne_zero a b
  have h := (((hasDerivAt_log_add h0).sub (hasDerivAt_log_sub h1)).const_mul (1 / 2)).sub
    ((hasDerivAt_id' s).div ((hasDerivAt_pow 2 s).const_sub 1) c)
  refine h.congr_deriv ?_
  field_simp
  ring

/-- A function with the value `0` at `0` and a negative derivative on `(0, 1)` is negative there. -/
theorem neg_of_deriv {f f' : ℝ → ℝ} (hf : ∀ s, 0 ≤ s → s < 1 → HasDerivAt f (f' s) s)
    (h0 : f 0 = 0) (hneg : ∀ s, 0 < s → s < 1 → f' s < 0) {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    f s < 0 := by
  have anti : StrictAntiOn f (Set.Ico 0 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Ico 0 1)
    · exact fun z hz => (hf z hz.1 hz.2).continuousAt.continuousWithinAt
    · rw [interior_Ico]
      intro z hz
      rw [(hf z hz.1.le hz.2).deriv]
      exact hneg z hz.1 hz.2
  rw [← h0]
  exact anti ⟨le_rfl, one_pos⟩ ⟨hs.le, hs1⟩ hs

theorem kap_neg {s : ℝ} (hs : 0 < s) (hs1 : s < 1) : kap s < 0 := by
  refine neg_of_deriv (fun z h0 h1 => hasDerivAt_kap (by linarith) h1) (by simp [kap]) ?_ hs hs1
  intro z hz hz1
  refine neg_of_deriv (fun z h0 h1 => hasDerivAt_kap' (by linarith) h1) (by simp [kap']) ?_ hz hz1
  intro w hw hw1
  have : 0 < 1 - w ^ 2 := by nlinarith
  exact div_neg_of_neg_of_pos (by nlinarith) (by positivity)

/-- Step 4: `ρ < 1`. -/
theorem rho_lt_one {θ γ : ℝ} (hγ : 0 < γ) (hγ1 : γ < 1 / 2) (hθ : θ ≤ γ) : rho θ γ < 1 := by
  rw [rho, sqrt_eq_exp_lam (by linarith) (by linarith), Real.exp_lt_one_iff]
  have h1 : lam θ (2 * γ) ≤ kap (2 * γ) := by
    have hl : Real.log (1 - 2 * γ) ≤ Real.log (1 + 2 * γ) :=
      Real.log_le_log (by linarith) (by linarith)
    have := mul_le_mul_of_nonneg_right hθ (sub_nonneg.2 hl)
    unfold lam kap
    linarith
  have h2 := kap_neg (s := 2 * γ) (by linarith) (by linarith)
  linarith

/-- For `θ = 0` the number `ρ` is `√(1 - 4 γ ^ 2)`, and this is at most `e ^ {-2 γ ^ 2}`. -/
theorem rho_zero {γ : ℝ} : rho 0 γ = √(1 - 4 * γ ^ 2) ∧ rho 0 γ ≤ Real.exp (-2 * γ ^ 2) := by
  have e : rho 0 γ = √(1 - 4 * γ ^ 2) := by
    rw [rho, sub_zero, add_zero, Real.rpow_one, Real.rpow_one]
    congr 1
    ring
  refine ⟨e, ?_⟩
  rw [e]
  apply Real.sqrt_le_iff.2 ⟨(Real.exp_pos _).le, ?_⟩
  have := Real.add_one_le_exp (-(4 * γ ^ 2))
  rw [← Real.exp_natCast_mul]
  calc 1 - 4 * γ ^ 2 ≤ Real.exp (-(4 * γ ^ 2)) := by linarith
    _ = _ := by congr 1; push_cast; ring

/-- The margin lies in `[-1, 1]`. It is positive if and only if the vote has the sign `y_i`. -/
theorem margin_facts (hy : ∀ i, y i = 1 ∨ y i = -1) (hh : ∀ t a, h t a = 1 ∨ h t a = -1) {T : ℕ}
    (hT : 1 ≤ T) (hε : ∀ t < T, 0 < err x y h t ∧ err x y h t < 1 / 2) (i : Fin n) :
    |margin x y h T i| ≤ 1 ∧
      (0 < margin x y h T i ↔ Real.sign (∑ t ∈ range T, α x y h t * h t (x i)) = y i) := by
  have ha := sum_α_pos hT hε
  have hy1 : |y i| = 1 := by rcases hy i with e | e <;> simp [e]
  constructor
  · rw [margin, abs_div, abs_of_pos ha, div_le_one ha, G, abs_mul, hy1, one_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t ht => ?_)
    have h1 : |h t (x i)| = 1 := by rcases hh t (x i) with e | e <;> simp [e]
    have h2 := coeff_pos (hε t (mem_range.1 ht)).1 (hε t (mem_range.1 ht)).2
    rw [abs_mul, h1, mul_one, α, abs_of_pos h2]
  · rw [margin, div_pos_iff_of_pos_right ha, G]
    set v := ∑ t ∈ range T, α x y h t * h t (x i)
    rcases lt_trichotomy v 0 with hv | hv | hv
    · rw [Real.sign_of_neg hv]
      rcases hy i with e | e <;> rw [e]
      · constructor <;> intro h' <;> linarith
      · constructor
        · intro _; rfl
        · intro _; linarith
    · rw [hv, Real.sign_zero]
      rcases hy i with e | e <;> rw [e] <;> norm_num
    · rw [Real.sign_of_pos hv]
      rcases hy i with e | e <;> rw [e]
      · constructor
        · intro _; rfl
        · intro _; linarith
      · constructor <;> intro h' <;> linarith

/-- If the share is below `1 / n`, then all margins exceed `θ`. -/
theorem margin_gt (hn : 1 ≤ n) {T : ℕ} {θ : ℝ} (hs : share x y h T θ < 1 / n) (i : Fin n) :
    θ < margin x y h T i := by
  classical
  by_contra hc
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [share, div_lt_div_iff_of_pos_right hn0] at hs
  have h1 : 1 ≤ #{i | margin x y h T i ≤ θ} := card_pos.2 ⟨i, by simpa using hc⟩
  have : (1 : ℝ) ≤ #{i | margin x y h T i ≤ θ} := by exact_mod_cast h1
  exact absurd hs (not_lt.2 (by convert this))

/-- `prob.learning.boosting.proof`. Part (a) holds for every real `θ`. Part (b) holds with
`ρ < 1`, and it implies that all margins exceed `θ` if `ρ ^ T < 1 / n`. For `θ = 0` all votes have
the right sign as soon as `T > ln n / (2 γ ^ 2)`. -/
theorem boosting (hn : 1 ≤ n) (x : Fin n → X) (y : Fin n → ℝ) (hy : ∀ i, y i = 1 ∨ y i = -1)
    (h : ℕ → X → ℝ) (hh : ∀ t a, h t a = 1 ∨ h t a = -1) (T : ℕ) (hT : 1 ≤ T)
    (hε : ∀ t < T, 0 < err x y h t ∧ err x y h t < 1 / 2) :
    (∀ θ : ℝ, share x y h T θ ≤
      ∏ t ∈ range T, 2 * √(err x y h t ^ (1 - θ) * (1 - err x y h t) ^ (1 + θ))) ∧
    ∀ γ : ℝ, 0 < γ → γ < 1 / 2 → (∀ t < T, err x y h t ≤ 1 / 2 - γ) →
      (∀ θ : ℝ, 0 ≤ θ → θ ≤ γ → rho θ γ < 1 ∧ share x y h T θ ≤ rho θ γ ^ T ∧
        (rho θ γ ^ T < 1 / n → ∀ i, θ < margin x y h T i)) ∧
      (Real.log n / (2 * γ ^ 2) < T →
        ∀ i, Real.sign (∑ t ∈ range T, α x y h t * h t (x i)) = y i) := by
  refine ⟨share_le hn hy hh hT hε, fun γ hγ hγ1 hεγ => ?_⟩
  have b : ∀ θ : ℝ, 0 ≤ θ → θ ≤ γ → share x y h T θ ≤ rho θ γ ^ T := by
    intro θ h0 h1
    refine (share_le hn hy hh hT hε θ).trans ?_
    have : ∏ _t ∈ range T, rho θ γ = rho θ γ ^ T := by rw [prod_const, card_range]
    rw [← this]
    refine prod_le_prod₀ (fun t _ => mul_nonneg two_pos.le (Real.sqrt_nonneg _)) fun t ht => ?_
    obtain ⟨e0, e1⟩ := hε t (mem_range.1 ht)
    have e2 := hεγ t (mem_range.1 ht)
    rw [factor_eq_exp_lam e0 (by linarith), rho, sqrt_eq_exp_lam (by linarith) (by linarith)]
    have := lam_le (θ := θ) (r := 2 * γ) (s := 1 - 2 * err x y h t) (by linarith) (by linarith)
      (by linarith) (by linarith)
    exact Real.exp_le_exp.2 (by linarith)
  refine ⟨fun θ h0 h1 => ⟨rho_lt_one hγ hγ1 h1, b θ h0 h1, fun hr =>
    margin_gt hn ((b θ h0 h1).trans_lt hr)⟩, fun hlog i => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  refine (margin_facts hy hh hT hε i).2.1 (margin_gt hn ((b 0 le_rfl hγ.le).trans_lt ?_) i)
  calc rho 0 γ ^ T ≤ Real.exp (-2 * γ ^ 2) ^ T := pow_le_pow_left₀ (Real.sqrt_nonneg _) rho_zero.2 T
    _ = Real.exp (-(T * (2 * γ ^ 2))) := by rw [← Real.exp_natCast_mul]; congr 1; ring
    _ < Real.exp (-Real.log n) := by
        rw [div_lt_iff₀ (by positivity)] at hlog
        exact Real.exp_lt_exp.2 (by linarith)
    _ = 1 / n := by rw [Real.exp_neg, Real.exp_log hn0, one_div]

/-- The last remark of the statement: if an error is `0`, then the function `h_t` is right on all
examples. The weights are positive, because the earlier errors were not `0`. -/
theorem right_of_err_zero (hn : 1 ≤ n) (hy : ∀ i, y i = 1 ∨ y i = -1)
    (hh : ∀ t a, h t a = 1 ∨ h t a = -1) (t : ℕ)
    (hε : ∀ s < t, 0 < err x y h s ∧ err x y h s < 1 / 2) (h0 : err x y h t = 0) (i : Fin n) :
    h t (x i) = y i := by
  classical
  have hZ := Z_pos hn hy hh t fun s hs => ⟨(hε s hs).1, (hε s hs).2.trans (by norm_num)⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hD : ∀ j, 0 < D x y h t j := by
    intro j
    rw [D_eq t hZ j t le_rfl]
    have := prod_pos fun s hs => hZ s (mem_range.1 hs)
    have := Real.exp_pos (-G x y h t j)
    positivity
  by_contra hne
  have h1 : 0 < err x y h t := by
    unfold err werr
    exact sum_pos (fun j _ => hD j) ⟨i, by simpa using hne⟩
  exact h1.ne' h0

end Arche.Lessons.Learning.Boosting
