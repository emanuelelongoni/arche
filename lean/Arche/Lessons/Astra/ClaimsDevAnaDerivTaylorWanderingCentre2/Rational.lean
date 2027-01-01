import Mathlib
import Arche.Developments.WanderingCentre.Claim2

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevAnaDerivTaylorWanderingCentre2.Rational

open Polynomial Filter Topology Arche.Developments.WanderingCentre
open scoped ContDiff
noncomputable section

def f (x : ℝ) : ℝ := 1 / (1 + x ^ 2)

private lemma smooth : ContDiff ℝ ∞ f :=
  contDiff_const.div (contDiff_const.add (contDiff_id.pow 2)) (fun x => by
    change 1 + x ^ 2 ≠ 0
    positivity)

private def poly (m : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.range (m + 1), C ((-1 : ℝ) ^ j) * X ^ (2 * j)

private lemma value (m : ℕ) (x : ℝ) :
    (poly m).eval x = ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j * x ^ (2 * j) := by
  simp [poly, eval_finsetSum]

/-- The finite geometric identity holds even outside the interval of convergence. -/
private lemma rest (m : ℕ) (x : ℝ) :
    f x - (poly m).eval x = (-1 : ℝ) ^ (m + 1) * x ^ (2 * m + 2) / (1 + x ^ 2) := by
  rw [value]
  have h : 1 + x ^ 2 ≠ 0 := by positivity
  induction m with
  | zero =>
    simp [f]
    field_simp
    ring
  | succ m ih =>
    rw [Finset.sum_range_succ _ (m + 1), ← sub_sub, ih]
    field_simp
    ring

/-- The error has a factor of order 2m+2, so the first 2m+1 derivatives agree at zero. -/
private lemma taylor_eq (m n : ℕ) (lo : 2 * m ≤ n) (hi : n ≤ 2 * m + 1) (x : ℝ) :
    taylorPoly f n 0 x = (poly m).eval x := by
  have deg : (poly m).natDegree ≤ n := by
    unfold poly
    refine natDegree_sum_le_of_forall_le _ _ fun j hj => (natDegree_C_mul_X_pow_le _ _).trans ?_
    have := Finset.mem_range.mp hj
    omega
  suffices same : ∀ k ≤ n, iteratedDeriv k (fun y => (poly m).eval y) 0 = iteratedDeriv k f 0 by
    exact (((Claim2.certificate f n 0).2.1 (poly m) deg same).2.2 x).symm
  intro k hk
  let g := fun y : ℝ => (-1 : ℝ) ^ (m + 1) * f y
  have hg : ContDiffAt ℝ k g 0 :=
    (contDiff_const.mul smooth).contDiffAt.of_le (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤))
  have he : f - (fun y => (poly m).eval y) = (fun y : ℝ => y ^ (2 * m + 2)) * g := by
    funext y
    rw [Pi.sub_apply, rest, Pi.mul_apply]
    dsimp [g, f]
    ring
  have hp : ContDiffAt ℝ k (fun y => (poly m).eval y) 0 := by
    simp_rw [value]
    fun_prop
  symm
  apply sub_eq_zero.mp
  rw [← iteratedDeriv_sub (smooth.contDiffAt.of_le (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤))) hp, he,
    iteratedDeriv_mul (by fun_prop) hg]
  refine Finset.sum_eq_zero fun j hj => ?_
  have := Finset.mem_range.mp hj
  have ne : j ≠ 2 * m + 2 := by omega
  rw [iteratedDeriv_fun_pow_zero, ite_eq_right ne, Nat.cast_zero, mul_zero, zero_mul]

private lemma size (n : ℕ) (x : ℝ) :
    |f x - taylorPoly f n 0 x| = |x| ^ (2 * (n / 2) + 2) / (1 + x ^ 2) := by
  rw [taylor_eq (n / 2) n (by omega) (by omega), rest, abs_div, abs_mul, abs_pow,
    abs_neg, abs_one, one_pow, one_mul, abs_pow, abs_of_pos (by positivity : 0 < 1 + x ^ 2)]

/-- Claim m13, including the error for each parity and the limits through all degrees. -/
theorem certificate :
    ContDiff ℝ ∞ f ∧
    (∀ (m : ℕ) (x : ℝ), ∀ n ∈ ({2 * m, 2 * m + 1} : Finset ℕ),
      taylorPoly f n 0 x = ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j * x ^ (2 * j) ∧
      f x - taylorPoly f n 0 x = (-1 : ℝ) ^ (m + 1) * x ^ (2 * m + 2) / (1 + x ^ 2)) ∧
    (∀ x : ℝ, |x| < 1 → Tendsto (fun n => taylorPoly f n 0 x) atTop (𝓝 (f x))) ∧
    (∀ x : ℝ, |x| = 1 → ∀ n, |f x - taylorPoly f n 0 x| = 1 / 2) ∧
    (∀ x : ℝ, 1 < |x| → Tendsto (fun n => |f x - taylorPoly f n 0 x|) atTop atTop) := by
  have order : Tendsto (fun n : ℕ => 2 * (n / 2) + 2) atTop atTop :=
    tendsto_atTop_mono (f := fun n : ℕ => n) (fun n => by omega) tendsto_id
  refine ⟨smooth, fun m x n hn => ?_, fun x hx => ?_, fun x hx n => ?_, fun x hx => ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rw [taylor_eq m n (by omega) (by omega)]
    exact ⟨value m x, rest m x⟩
  · have h : Tendsto (fun n => f x - taylorPoly f n 0 x) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_abs_tendsto_zero]
      change Tendsto (fun n => |f x - taylorPoly f n 0 x|) atTop (𝓝 0)
      simp_rw [size]
      simpa only [Function.comp_def, zero_div] using
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg x) hx).comp order).div_const (1 + x ^ 2)
    simpa using h.const_sub (f x)
  · rw [size, ← sq_abs x, hx, one_pow, one_pow]
    norm_num
  · simp_rw [size]
    exact ((tendsto_pow_atTop_atTop_of_one_lt hx).comp order).atTop_div_const (by positivity)

end
end Arche.Lessons.Astra.ClaimsDevAnaDerivTaylorWanderingCentre2.Rational
