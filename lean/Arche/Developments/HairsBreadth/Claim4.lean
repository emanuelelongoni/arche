import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.HairsBreadth.Claim4

/-!
Certificate for the claim `m4` of `dev.ana.operators.bounded.hairs-breadth`, stated in the pause of
the section "Finitely many directions" and in the paragraph after it.
-/

open Polynomial Set Module

/-- The coefficients of `(x + x²)ⁿ` are not negative. -/
theorem coeff_nonneg (n i : ℕ) : 0 ≤ ((X + X ^ 2 : ℝ[X]) ^ n).coeff i := by
  have : (X + X ^ 2 : ℝ[X]) ^ n = ((X + X ^ 2 : ℕ[X]) ^ n).map (Nat.castRingHom ℝ) := by simp
  rw [this, coeff_map]
  exact Nat.cast_nonneg _

/-- Without signs the coefficients of `(x - x²)ⁿ` are those of `(x + x²)ⁿ`. -/
theorem abs_coeff (n i : ℕ) :
    |((X - X ^ 2 : ℝ[X]) ^ n).coeff i| = ((X + X ^ 2 : ℝ[X]) ^ n).coeff i := by
  have : (X - X ^ 2 : ℝ[X]) ^ n = C ((-1) ^ n) * ((X + X ^ 2) ^ n).comp (C (-1) * X) := by
    simp only [pow_comp, add_comp, X_comp, C_pow, C_neg, C_1, ← mul_pow]
    ring
  rw [this, coeff_C_mul, comp_C_mul_X_coeff]
  simp [abs_mul, abs_of_nonneg (coeff_nonneg n i)]

/-- The sum of the absolute values of the coefficients. -/
theorem sum_abs (n : ℕ) : (((X - X ^ 2 : ℝ[X]) ^ n).sum fun _ a => |a|) = 2 ^ n := by
  let p := (X - X ^ 2 : ℝ[X]) ^ n
  let q := (X + X ^ 2 : ℝ[X]) ^ n
  let N := max p.natDegree q.natDegree + 1
  have hp : p.natDegree < N := Nat.lt_succ_of_le (le_max_left _ _)
  have hq : q.natDegree < N := Nat.lt_succ_of_le (le_max_right _ _)
  change p.sum (fun _ a => |a|) = 2 ^ n
  rw [p.sum_over_range' (fun _ => abs_zero) N hp]
  have : q.eval 1 = 2 ^ n := by simp [q]; norm_num
  rw [← this, eval_eq_sum_range' hq]
  exact Finset.sum_congr rfl fun i _ => by rw [one_pow, mul_one]; exact abs_coeff n i

/-- The claim `m4`. The members `b₁, b₂, …` are `b (e 0), b (e 1), …` with an injective `e`, so the
number of `b (e n)` is `n + 1`. -/
theorem certificate :
    -- the polynomials `(x - x²)ⁿ` are small
    (∀ n : ℕ, ∀ x ∈ Icc (0 : ℝ) 1, |((X - X ^ 2 : ℝ[X]) ^ n).eval x| ≤ 1 / 4 ^ n) ∧
    -- and have large coordinates
    (∀ n : ℕ, (((X - X ^ 2 : ℝ[X]) ^ n).sum fun _ a => |a|) = 2 ^ n) ∧
    -- a linear map to the numbers with no factor, from an infinite basis
    (∀ (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (ι : Type*) (b : Basis ι ℝ V),
      (Infinite ι → ∃ e : ℕ → ι, Function.Injective e) ∧
      ∀ e : ℕ → ι, Function.Injective e → ∃ f : V →ₗ[ℝ] ℝ,
        (∀ n, f (b (e n)) = (n + 1 : ℕ) * ‖b (e n)‖) ∧ (∀ i ∉ range e, f (b i) = 0) ∧
        ¬ ∃ C : ℝ, ∀ x, |f x| ≤ C * ‖x‖) := by
  refine ⟨fun n x hx => ?_, sum_abs, fun V _ _ ι b =>
    ⟨fun _ => ⟨_, (Infinite.natEmbedding ι).injective⟩, fun e he => ?_⟩⟩
  · have h0 : 0 ≤ x - x ^ 2 := by nlinarith [hx.1, hx.2]
    have h1 : x - x ^ 2 ≤ 1 / 4 := by nlinarith [sq_nonneg (x - 1 / 2)]
    simp only [eval_pow, eval_sub, eval_X, abs_pow, abs_of_nonneg h0]
    rw [← one_div_pow]
    exact pow_le_pow_left₀ h0 h1 n
  · let value : ι → ℝ := Function.extend e (fun n => ((n + 1 : ℕ) : ℝ) * ‖b (e n)‖) 0
    have hf : ∀ i, b.constr ℝ value (b i) = value i := b.constr_basis ℝ value
    have hv : ∀ n, b.constr ℝ value (b (e n)) = ((n + 1 : ℕ) : ℝ) * ‖b (e n)‖ := fun n => by
      rw [hf]; exact he.extend_apply _ _ n
    refine ⟨b.constr ℝ value, hv, fun i hi => ?_, ?_⟩
    · rw [hf]; exact Function.extend_apply' _ _ _ hi
    · rintro ⟨C, hC⟩
      obtain ⟨n, hn⟩ := exists_nat_gt C
      have pos : 0 < ‖b (e n)‖ := norm_pos_iff.2 (b.ne_zero _)
      have := hC (b (e n))
      rw [hv, abs_of_nonneg (by positivity)] at this
      have := le_of_mul_le_mul_right this pos
      push_cast at this
      linarith

end Arche.Developments.HairsBreadth.Claim4
