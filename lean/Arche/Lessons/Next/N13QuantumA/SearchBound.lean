import Arche.Lessons.Next.N13QuantumA.Methods

/-! ana.quantum.search-bound.proof: no method searches faster than about the root. -/

open scoped InnerProductSpace
open Finset
open Arche.Lessons.Next.N13QuantumA.Methods

noncomputable section
namespace Arche.Lessons.Next.N13QuantumA.SearchBound

variable {N T : ℕ} {A : Type} [Fintype A]

/-- The table that has a 1 only at the place `x`. -/
def only (x : Fin N) : Fin N → Bool := fun i => decide (i = x)

/-- The empty table. -/
def empty (N : ℕ) : Fin N → Bool := fun _ => false

/-- For the empty table the question is the operator 1. -/
theorem ask_empty {J : Type} [Fintype J] (v : Sp N J) : ask (empty N) v = v := by
  ext ⟨p, j⟩
  cases p <;> simp [ask_apply, sign, empty]

/-- The table with a 1 only at `x` differs from the empty table exactly at `x`. -/
theorem differ (x i : Fin N) : only x i ≠ empty N i ↔ i ∈ ({x} : Finset (Fin N)) := by
  simp [only, empty]

/-- Step 1. `|ψ^x - φ'| ≤ 2 ∑_t |P_x φ_t|`, where the `φ_t` are the states before the questions in the
run for the empty table. -/
theorem step1 (M : Method N T A) (x : Fin N) :
    ‖M.final (only x) - M.final (empty N)‖ ≤
      2 * ∑ t ∈ range T, ‖part {x} (M.state (empty N) t)‖ :=
  compare M (differ x) T

/-- Step 2. `∑_x |ψ^x - φ'|² ≤ 4T²`. -/
theorem step2 (M : Method N T A) :
    ∑ x : Fin N, ‖M.final (only x) - M.final (empty N)‖ ^ 2 ≤ 4 * (T : ℝ) ^ 2 := by
  have h1 (x : Fin N) : ‖M.final (only x) - M.final (empty N)‖ ^ 2 ≤
      4 * (T * ∑ t ∈ range T, ‖part {x} (M.state (empty N) t)‖ ^ 2) := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (step1 M x) 2
    have h' := sq_sum_le_card_mul_sum_sq (s := range T)
      (f := fun t => ‖part {x} (M.state (empty N) t)‖)
    rw [card_range] at h'
    rw [mul_pow] at h
    exact h.trans (by nlinarith)
  calc _ ≤ ∑ x : Fin N, 4 * (T * ∑ t ∈ range T, ‖part {x} (M.state (empty N) t)‖ ^ 2) :=
        Finset.sum_le_sum fun x _ => h1 x
    _ = 4 * T * ∑ t ∈ range T, ∑ x : Fin N, ‖part {x} (M.state (empty N) t)‖ ^ 2 := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm, mul_assoc]
    _ ≤ 4 * T * ∑ t ∈ range T, 1 := by
        gcongr with t _
        have h := part_sum (B := fun x : Fin N => ({x} : Finset (Fin N)))
          (fun x y hxy => by simpa using hxy) (M.state (empty N) t)
        simpa [M.norm_state] using h
    _ = _ := by simp; ring

/-- The triangle inequality in `ℝ^N`. -/
theorem triangle (a b : Fin N → ℝ) :
    √(∑ x, (a x + b x) ^ 2) ≤ √(∑ x, a x ^ 2) + √(∑ x, b x ^ 2) := by
  have h := norm_add_le (WithLp.toLp 2 a : EuclideanSpace ℝ (Fin N)) (WithLp.toLp 2 b)
  simpa [EuclideanSpace.norm_eq] using h

/-- Step 3. The bound. -/
theorem step3 (M : Method N T A) (place : Fin N ↪ A) :
    ∑ x : Fin N, M.prob (only x) (place x) ≤ (2 * (T : ℝ) + 1) ^ 2 := by
  choose S _ hS using fun a => exists_root (M.meas.pos a)
  -- `p_x = |√E_x ψ^x|²`
  have hp (x : Fin N) : M.prob (only x) (place x) = ‖S (place x) (M.final (only x))‖ ^ 2 := by
    rw [Method.prob, (hS _ _).1, Complex.ofReal_re]
  have hq (a : A) (v : Sp N M.J) : ‖S a v‖ ^ 2 = (⟪v, M.E a v⟫_ℂ).re := by
    rw [(hS _ _).1, Complex.ofReal_re]
  -- `E_x ≤ 1`, so `√E_x` does not make vectors longer
  have hc (a : A) (v : Sp N M.J) : ‖S a v‖ ≤ ‖v‖ := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    rw [← meas_sum M.meas v]
    simp only [← hq]
    exact Finset.single_le_sum (f := fun a => ‖S a v‖ ^ 2) (fun a _ => by positivity) (mem_univ a)
  have h1 (x : Fin N) : ‖S (place x) (M.final (only x))‖ ≤
      ‖S (place x) (M.final (empty N))‖ + ‖M.final (only x) - M.final (empty N)‖ := by
    calc _ = ‖S (place x) (M.final (empty N)) +
          S (place x) (M.final (only x) - M.final (empty N))‖ := by
          rw [← map_add, add_sub_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (by gcongr; exact hc _ _)
  have h2 : ∑ x : Fin N, ‖S (place x) (M.final (empty N))‖ ^ 2 ≤ 1 := by
    calc _ = ∑ a ∈ univ.map place, ‖S a (M.final (empty N))‖ ^ 2 := by rw [Finset.sum_map]
      _ ≤ ∑ a, ‖S a (M.final (empty N))‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun a _ _ => by positivity
      _ = 1 := by
          simp only [hq]
          rw [meas_sum M.meas, Method.final, M.norm_state, one_pow]
  have h3 : √(∑ x : Fin N, M.prob (only x) (place x)) ≤ 1 + 2 * T := by
    calc _ ≤ √(∑ x : Fin N, (‖S (place x) (M.final (empty N))‖ +
            ‖M.final (only x) - M.final (empty N)‖) ^ 2) := by
          refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun x _ => ?_)
          rw [hp]
          exact pow_le_pow_left₀ (norm_nonneg _) (h1 x) 2
      _ ≤ _ := triangle _ _
      _ ≤ 1 + 2 * T := by
          refine add_le_add (Real.sqrt_le_one.2 h2) (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩)
          exact (step2 M).trans (by ring_nf; rfl)
  have h4 := (Real.sqrt_le_left (by positivity)).1 h3
  linarith [h4]

/-- ana.quantum.search-bound.proof. The outcomes include the places, by the injection `place`. The last
part is the first remark: among a million places a chance of `1/2` needs at least 354 questions. -/
theorem search_bound (hN : 1 ≤ N) (M : Method N T A) (place : Fin N ↪ A) :
    ∑ x : Fin N, M.prob (only x) (place x) ≤ (2 * (T : ℝ) + 1) ^ 2 ∧
    ∑ x : Fin N, 1 / (N : ℝ) * M.prob (only x) (place x) ≤ (2 * (T : ℝ) + 1) ^ 2 / N ∧
    (N = 10 ^ 6 → 1 / 2 ≤ ∑ x : Fin N, 1 / (N : ℝ) * M.prob (only x) (place x) → 354 ≤ T) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h : ∑ x : Fin N, 1 / (N : ℝ) * M.prob (only x) (place x) ≤ (2 * (T : ℝ) + 1) ^ 2 / N := by
    rw [← Finset.mul_sum, one_div, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (step3 M place) hN'.le
  refine ⟨step3 M place, h, fun e hh => ?_⟩
  have h1 := hh.trans h
  rw [le_div_iff₀ hN', e] at h1
  by_contra hT
  have : (T : ℝ) ≤ 353 := by exact_mod_cast (by omega : T ≤ 353)
  have h0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  norm_num at h1
  nlinarith

end Arche.Lessons.Next.N13QuantumA.SearchBound
