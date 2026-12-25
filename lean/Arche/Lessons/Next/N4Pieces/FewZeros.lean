import Arche.Lessons.Next.N4Pieces.Holes
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Topology.Algebra.MvPolynomial

/-!
A function of two variables with countably many zeros does not change its sign, so each zero is a
lowest or a highest point, and at a zero of such a polynomial both partial derivatives are zero.
-/

namespace Arche.Lessons.Next.N4Pieces.FewZeros
open Set Filter MvPolynomial
open Arche.Lessons.Next.N4Pieces.Holes

/-- Step 1, part (a). -/
theorem one_sign {f : Space 2 → ℝ} (hf : Continuous f) (hz : {x | f x = 0}.Countable) :
    (∀ x, 0 ≤ f x) ∨ ∀ x, f x ≤ 0 := by
  by_contra h
  push Not at h
  obtain ⟨⟨p, hp⟩, q, hq⟩ := h
  exact (countable_holes 2 le_rfl).2.1 f hf 0 ⟨p, hp⟩ ⟨q, hq⟩ hz

/-- Step 2. At a least value the difference quotient is at least `0` on the right and at most `0` on
the left, so its limit is `0`. -/
theorem least {g : ℝ → ℝ} {d x₀ : ℝ} (hg : HasDerivAt g d x₀) (h0 : ∀ x, g x₀ ≤ g x) : d = 0 := by
  have hl := hg.tendsto_slope_zero
  apply le_antisymm
  · refine le_of_tendsto (hl.mono_left (nhdsWithin_mono _ (s := Iio 0) fun h hh => ne_of_lt hh)) ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : h < 0)
    exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr hh.le) (sub_nonneg.mpr (h0 _))
  · refine ge_of_tendsto (hl.mono_left (nhdsWithin_mono _ (s := Ioi 0) fun h hh => ne_of_gt hh)) ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    exact mul_nonneg (inv_nonneg.mpr hh.le) (sub_nonneg.mpr (h0 _))

/-- The partial derivative of a polynomial is the derivative in one variable while the other is
fixed. -/
theorem partial_deriv (P : MvPolynomial (Fin 2) ℝ) (x : Fin 2 → ℝ) (i : Fin 2) :
    HasDerivAt (fun s => eval (Function.update x i s) P) (eval x (pderiv i P)) (x i) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const (x i) a
  | add P Q hP hQ => simpa using hP.fun_add hQ
  | mul_X P j hP =>
    have hj : HasDerivAt (fun s => Function.update x i s j) (eval x (pderiv i (X j))) (x i) := by
      by_cases h : j = i
      · subst h
        simpa using hasDerivAt_id' (x j)
      · simpa [Function.update_of_ne h, pderiv_X_of_ne h] using hasDerivAt_const (x i) (x j)
    have := hP.fun_mul hj
    simp only [Function.update_eq_self] at this
    simpa [Derivation.leibniz, mul_comm, add_comm] using this

/-- Step 2, part (b). -/
theorem flat {P : MvPolynomial (Fin 2) ℝ} (hz : {x : Space 2 | eval x P = 0}.Countable)
    {x₀ : Space 2} (h0 : eval x₀ P = 0) (i : Fin 2) : eval x₀ (pderiv i P) = 0 := by
  have hc : Continuous fun x : Space 2 => eval x P :=
    (MvPolynomial.continuous_eval P).comp (PiLp.continuous_ofLp 2 _)
  have hd := partial_deriv P x₀ i
  rcases one_sign hc hz with h | h
  · refine least hd fun s => ?_
    simpa [h0] using h (WithLp.toLp 2 (Function.update x₀ i s))
  · refine neg_eq_zero.mp (least hd.neg fun s => ?_)
    simpa [h0] using h (WithLp.toLp 2 (Function.update x₀ i s))

/-- Step 3, part (c). The polynomial has the values `1` at `(1,0)` and `-1` at `(-1,0)`. -/
theorem cubes : ¬ {x : Space 2 | x 0 ^ 3 - 2 * x 1 ^ 3 = 0}.Countable := by
  intro hz
  rcases one_sign (f := fun x => x 0 ^ 3 - 2 * x 1 ^ 3) (by fun_prop) hz with h | h
  · have := h !₂[-1, 0]
    norm_num at this
  · have := h !₂[1, 0]
    norm_num at this

/-- `x.top.connected.few-zeros.solution`: (a) a continuous function of two variables with countably
many zeros is nowhere negative or nowhere positive, (b) at a zero of a polynomial with countably
many zeros both partial derivatives are zero, (c) the polynomial `x³ - 2y³` has
uncountably many real
zeros. -/
theorem few_zeros :
    (∀ f : Space 2 → ℝ, Continuous f → {x | f x = 0}.Countable →
      (∀ x, 0 ≤ f x) ∨ ∀ x, f x ≤ 0) ∧
    (∀ P : MvPolynomial (Fin 2) ℝ, {x : Space 2 | eval x P = 0}.Countable →
      ∀ x₀ : Space 2, eval x₀ P = 0 → eval x₀ (pderiv 0 P) = 0 ∧ eval x₀ (pderiv 1 P) = 0) ∧
    ¬ {x : Space 2 | eval x (X 0 ^ 3 - C 2 * X 1 ^ 3 : MvPolynomial (Fin 2) ℝ) = 0}.Countable :=
  ⟨fun _ => one_sign, fun _ hz _ h0 => ⟨flat hz h0 0, flat hz h0 1⟩, by simpa using cubes⟩

end Arche.Lessons.Next.N4Pieces.FewZeros
