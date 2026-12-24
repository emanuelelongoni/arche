import Mathlib
import Arche.Lessons.Mixing.Distance

open Matrix Finset
open Arche.Lessons.Positive.Stationary Arche.Lessons.Positive.Convergence
open Arche.Lessons.Mixing.Shared Arche.Lessons.Mixing.Distance
noncomputable section
namespace Arche.Lessons.Mixing.MixingTime
variable {S : Type*} [Fintype S] {μ ν : S → ℝ} {P Q : Matrix S S ℝ} {π : S → ℝ}

/-- The distance is half of a norm, so it satisfies the triangle inequality. -/
lemma tv_triangle {α β γ : S → ℝ} (hα : α ∈ simplex S) (hβ : β ∈ simplex S)
    (hγ : γ ∈ simplex S) : tv α γ ≤ tv α β + tv β γ := by
  rw [tv_eq_half hα hγ, tv_eq_half hα hβ, tv_eq_half hβ hγ, ← mul_add, ← sum_add_distrib]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => abs_sub_le _ _ _) (by norm_num)

/-- Averages with the weights `μ_x ν_y`: the distance of `μ Q` and `ν Q` is at most the average
of the distances of the rows. -/
lemma tv_average (hQ : Chain Q) (hμ : μ ∈ simplex S) (hν : ν ∈ simplex S) :
    tv (μ ᵥ* Q) (ν ᵥ* Q) ≤ ∑ x, ∑ y, μ x * ν y * tv (Q x) (Q y) := by
  have first (z : S) : (μ ᵥ* Q) z = ∑ x, ∑ y, μ x * ν y * Q x z := by
    simp only [vecMul, dotProduct]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_mul, ← mul_sum, hν.2, mul_one]
  have second (z : S) : (ν ᵥ* Q) z = ∑ x, ∑ y, μ x * ν y * Q y z := by
    simp only [vecMul, dotProduct]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [← sum_mul, ← sum_mul, hμ.2, one_mul]
  rw [tv_eq_half (move hQ hμ) (move hQ hν)]
  calc
    _ ≤ 1 / 2 * ∑ z, ∑ x, ∑ y, μ x * ν y * |Q x z - Q y z| := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => ?_) (by norm_num)
      rw [first, second, ← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
      rw [← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
      rw [← mul_sub, abs_mul, abs_of_nonneg (mul_nonneg (hμ.1 x) (hν.1 y))]
    _ = _ := by
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun y _ => ?_
      rw [tv_eq_half (row_mem hQ x) (row_mem hQ y), ← mul_sum]; ring

variable [DecidableEq S] [Nonempty S]

/-- Step 1: `‖μ P^t - ν P^t‖ ≤ d̄(t)` for all distributions. -/
lemma tv_le_dbar (hP : Chain P) (hμ : μ ∈ simplex S) (hν : ν ∈ simplex S) (t : ℕ) :
    tv (μ ᵥ* P ^ t) (ν ᵥ* P ^ t) ≤ dbar P t := by
  refine (tv_average (powers hP t) hμ hν).trans ?_
  calc
    _ ≤ ∑ x, ∑ y, μ x * ν y * dbar P t := sum_le_sum fun x _ => sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_left (rows_le_dbar P t x y) (mul_nonneg (hμ.1 x) (hν.1 y))
    _ = dbar P t := by
      simp_rw [← sum_mul, ← mul_sum, hν.2, mul_one, hμ.2, one_mul]

omit [Fintype S] [Nonempty S] in
/-- The distribution concentrated at `x`. -/
def point (x : S) : S → ℝ := Pi.single x 1

omit [Nonempty S] in
lemma point_mem (x : S) : point x ∈ simplex S := by
  refine ⟨fun i => ?_, by simp [point]⟩
  by_cases h : i = x
  · subst h; simp [point]
  · simp [point, h]

omit [Nonempty S] in
lemma point_vecMul (Q : Matrix S S ℝ) (x : S) : point x ᵥ* Q = Q x := by
  ext y; simp [point, Matrix.row]

/-- (a), first inequality. -/
lemma d_le_dbar (hP : Chain P) (hπ : π ∈ simplex S) (st : π ᵥ* P = π) (t : ℕ) :
    d P π t ≤ dbar P t := d_le fun x => by
  have := tv_le_dbar hP (point_mem x) hπ t
  rwa [point_vecMul, invariant st] at this

/-- (a), second inequality: the triangle inequality for `P^t_x, π, P^t_y`. -/
lemma dbar_le_two (hP : Chain P) (hπ : π ∈ simplex S) (t : ℕ) :
    dbar P t ≤ 2 * d P π t := dbar_le fun x y => by
  have h := tv_triangle (pow_row_mem hP t x) hπ (pow_row_mem hP t y)
  have hx := row_le_d P π t x
  have hy := row_le_d P π t y
  rw [tv_comm] at hy
  linarith

omit [DecidableEq S] [Nonempty S] in
/-- The rescaled positive part of `μ - ν` is a distribution. -/
lemma rescaled_mem (hμ : μ ∈ simplex S) (hν : ν ∈ simplex S) (h : 0 < tv μ ν) :
    (fun z => max (μ z - ν z) 0 / tv μ ν) ∈ simplex S := by
  refine ⟨fun z => div_nonneg (le_max_right _ _) h.le, ?_⟩
  rw [← sum_div, ← tv_eq_pos hμ hν, div_self h.ne']

/-- Step 2, one factor: `‖μ P^t - ν P^t‖ ≤ ‖μ - ν‖ d̄(t)`. -/
lemma tv_contract (hP : Chain P) (hμ : μ ∈ simplex S) (hν : ν ∈ simplex S) (t : ℕ) :
    tv (μ ᵥ* P ^ t) (ν ᵥ* P ^ t) ≤ tv μ ν * dbar P t := by
  rcases (tv_nonneg μ ν).eq_or_lt with h | h
  · rw [(tv_eq_zero hμ hν).mp h.symm, tv_self, tv_self, zero_mul]
  set δ := tv μ ν with hδ
  let μ' (z : S) : ℝ := max (μ z - ν z) 0 / δ
  let ν' (z : S) : ℝ := max (ν z - μ z) 0 / δ
  have hμ' : μ' ∈ simplex S := rescaled_mem hμ hν h
  have hν' : ν' ∈ simplex S := by
    have := rescaled_mem hν hμ (by rwa [tv_comm])
    rwa [tv_comm ν μ] at this
  have diff : μ - ν = δ • (μ' - ν') := by
    funext z
    simp only [μ', ν', Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [← sub_div, mul_div_cancel₀ _ h.ne']
    rcases le_total (μ z) (ν z) with q | q
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
  have hp := powers hP t
  have key : tv (μ ᵥ* P ^ t) (ν ᵥ* P ^ t) = δ * tv (μ' ᵥ* P ^ t) (ν' ᵥ* P ^ t) := by
    rw [tv_eq_mass (move hp hμ) (move hp hν), tv_eq_mass (move hp hμ') (move hp hν'),
      ← sub_vecMul, ← sub_vecMul, diff, smul_vecMul]
    simp only [mass, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos h, ← mul_sum]
    ring
  rw [key]
  exact mul_le_mul_of_nonneg_left (tv_le_dbar hP hμ' hν' t) h.le

omit [Nonempty S] in
lemma pow_add_row (P : Matrix S S ℝ) (s t : ℕ) (x : S) :
    (P ^ (s + t)) x = (P ^ s) x ᵥ* P ^ t := by
  rw [pow_add]; rfl

/-- (b): submultiplicativity. -/
lemma dbar_add (hP : Chain P) (s t : ℕ) : dbar P (s + t) ≤ dbar P s * dbar P t :=
  dbar_le fun x y => by
    rw [pow_add_row, pow_add_row]
    exact (tv_contract hP (pow_row_mem hP s x) (pow_row_mem hP s y) t).trans
      (mul_le_mul_of_nonneg_right (rows_le_dbar P s x y) (dbar_nonneg P t))

/-- (b): `d` does not increase. -/
lemma d_succ (hP : Chain P) (hπ : π ∈ simplex S) (st : π ᵥ* P = π) (t : ℕ) :
    d P π (t + 1) ≤ d P π t := d_le fun x => by
  refine le_trans ?_ (row_le_d P π t x)
  have hx := pow_row_mem hP t x
  have e : (P ^ (t + 1)) x - π = ((P ^ t) x - π) ᵥ* P := by
    rw [sub_vecMul, st, pow_add_row, pow_one]
  rw [tv_eq_mass (pow_row_mem hP _ x) hπ, tv_eq_mass hx hπ, e]
  have := estimate hP.1 hP.2 ((P ^ t) x - π)
  linarith

lemma d_antitone (hP : Chain P) (hπ : π ∈ simplex S) (st : π ᵥ* P = π) :
    Antitone (d P π) := antitone_nat_of_succ_le (d_succ hP hπ st)

lemma d_le_one (hP : Chain P) (hπ : π ∈ simplex S) (t : ℕ) : d P π t ≤ 1 :=
  d_le fun x => tv_le_one (pow_row_mem hP t x) hπ

lemma dbar_mul (hP : Chain P) (t k : ℕ) : dbar P ((k + 1) * t) ≤ dbar P t ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [add_mul (k + 1), one_mul, pow_succ]
    exact (dbar_add hP _ _).trans (mul_le_mul_of_nonneg_right ih (dbar_nonneg P t))

/-- (c): halving. -/
lemma halving (hP : Chain P) (hπ : π ∈ simplex S) (st : π ᵥ* P = π) {t : ℕ}
    (ht : d P π t ≤ 1 / 4) (k : ℕ) : d P π (k * t) ≤ (1 / 2) ^ k := by
  cases k with
  | zero => simpa using d_le_one hP hπ 0
  | succ k =>
    have h : dbar P t ≤ 1 / 2 := by linarith [dbar_le_two hP hπ t]
    exact (d_le_dbar hP hπ st _).trans ((dbar_mul hP t k).trans
      (pow_le_pow_left₀ (dbar_nonneg P t) h _))

/-- The mixing time: the least `t` with `d(t) ≤ ε` (meaningful if there is one). -/
def tmix (P : Matrix S S ℝ) (π : S → ℝ) (ε : ℝ) : ℕ := sInf {t | d P π t ≤ ε}

/-- `t_mix(ε) ≤ t` exactly if `d(t) ≤ ε`, when some time has this property. -/
lemma tmix_le_iff (hP : Chain P) (hπ : π ∈ simplex S) (st : π ᵥ* P = π) {ε : ℝ}
    (ex : ∃ t, d P π t ≤ ε) (t : ℕ) : tmix P π ε ≤ t ↔ d P π t ≤ ε :=
  ⟨fun h => (d_antitone hP hπ st h).trans (Nat.sInf_mem (s := {t | d P π t ≤ ε}) ex),
    fun h => Nat.sInf_le h⟩

/-- prob.mixing.time.proof -/
theorem mixingTime (hP : Chain P) (hπ : π ∈ simplex S) (st : π ᵥ* P = π) :
    (∀ t, d P π t ≤ dbar P t ∧ dbar P t ≤ 2 * d P π t) ∧
    ((∀ s t, dbar P (s + t) ≤ dbar P s * dbar P t) ∧ ∀ t, d P π (t + 1) ≤ d P π t) ∧
    (∀ t, d P π t ≤ 1 / 4 → ∀ k : ℕ, d P π (k * t) ≤ (1 / 2) ^ k) ∧
    ((∃ t, d P π t ≤ 1 / 4) → ∀ (ε : ℝ) (k : ℕ), (1 / 2) ^ k ≤ ε →
      (∃ t, d P π t ≤ ε) ∧ tmix P π ε ≤ k * tmix P π (1 / 4)) := by
  refine ⟨fun t => ⟨d_le_dbar hP hπ st t, dbar_le_two hP hπ t⟩,
    ⟨dbar_add hP, d_succ hP hπ st⟩, fun t ht => halving hP hπ st ht, fun ex ε k hk => ?_⟩
  have h := (halving hP hπ st (Nat.sInf_mem (s := {t | d P π t ≤ 1 / 4}) ex) k).trans hk
  exact ⟨⟨_, h⟩, Nat.sInf_le h⟩

end Arche.Lessons.Mixing.MixingTime
