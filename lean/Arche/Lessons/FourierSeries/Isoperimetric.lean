import Mathlib
import Arche.Lessons.FourierSeries.Wirtinger
open MeasureTheory Filter Topology ComplexConjugate
open scoped Real
noncomputable section
namespace Arche.Lessons.FourierSeries.Isoperimetric
open Arche.Lessons.FourierSeries.Wirtinger
open Arche.Lessons.FourierSeries.Smooth

def area (f g : F) := (1/2 : ℝ) * ∫ x, (g x * conj (f x)).im ∂μ

lemma cross (f g : F) : HasSum (fun n => a g n * conj (a f n))
    (∫ x, g x * conj (f x) ∂μ) := by
  have h := AddCircle.fourierBasis.hasSum_inner_mul_inner (L f) (L g)
  have coord (u : F) (n : ℤ) : inner ℂ (AddCircle.fourierBasis n) (L u) = a u n := by
    rw [← HilbertBasis.repr_apply_apply, AddCircle.fourierBasis_repr]
    exact AddCircle.fourierCoeff_toLp u n
  simp only [L, MeasureTheory.ContinuousMap.inner_toLp] at h
  convert h using 1
  funext n
  rw [← coord, ← coord, inner_conj_symm, mul_comm]

lemma areaSeries {f g : F} (h : D f g) :
    HasSum (fun n : ℤ => π * (n : ℝ) * ‖a f n‖^2) (area f g) := by
  have hi : Integrable (fun x => g x * conj (f x)) μ :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)
  have hi' : (∫ x, (g x * conj (f x)).im ∂μ) = (∫ x, g x * conj (f x) ∂μ).im :=
    integral_im hi
  rw [area, hi']
  convert (Complex.hasSum_im (cross f g)).mul_left (1/2) using 1
  funext n
  rw [parts h, mul_assoc (w * n), Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp [w, Complex.mul_im, Complex.mul_re]
  simp [sq, Complex.mul_re]
  ring

lemma radius {f g : F} {l : ℝ} (h : D f g) (speed : ∀ x, ‖g x‖ = l)
    (c r : ℂ) (he : f = c • e 0 + r • e 1) : ‖r‖ = l / (2 * π) := by
  have hd := h 0
  rw [he] at hd
  have h' : HasDerivAt (fun y : ℝ => c + r * e 1 (y : T)) (r * w) 0 := by
    simpa [e, w] using ((AddCircle.hasDerivAt_fourier 1 1 0).const_mul r).const_add c
  have heq : g ((0 : ℝ) : T) = r * w := by
    apply HasDerivAt.unique _ h'
    simpa [e] using hd
  have hv := speed ((0 : ℝ) : T)
  rw [heq, norm_mul] at hv
  rw [eq_div_iff (by positivity)]
  simpa [w, abs_of_pos Real.pi_pos] using hv

/-- ana.fourier.isoperimetric.proof. Signed area and the equality case at constant speed. -/
theorem isoperimetric {f g : F} {l : ℝ} (h : D f g) (speed : ∀ x, ‖g x‖ = l) :
    4 * π * area f g ≤ l^2 ∧ (0 < l →
      (4 * π * area f g = l^2 ↔ ∃ c r : ℂ, f = c • e 0 + r • e 1 ∧ ‖r‖ = l / (2 * π))) := by
  have len : energy g = l^2 := by simp [energy, speed, μ]
  let b (n : ℤ) := 4 * π^2 * ((n : ℝ)^2 - n) * ‖a f n‖^2
  have hs : HasSum b (l^2 - 4 * π * area f g) := by
    rw [← len]
    convert (weighted h).sub ((areaSeries h).mul_left (4 * π)) using 1
    funext n
    unfold b
    ring
  have pos (n : ℤ) (hi : n ≠ 0) (hj : n ≠ 1) :
      0 < 4 * π^2 * ((n : ℝ)^2 - n) := by
    have hn' : (n : ℝ) < (n : ℝ)^2 := by
      exact_mod_cast (show n < n^2 by
        rcases show n ≤ -1 ∨ 2 ≤ n by omega with h'|h' <;> nlinarith)
    exact mul_pos (by positivity) (sub_pos.mpr hn')
  obtain ⟨le,eq⟩ := gap hs (by
    intro n
    by_cases hi : n = 0
    · simp [b, hi]
    by_cases hj : n = 1
    · simp [b, hj]
    exact mul_nonneg (pos n hi hj).le (sq_nonneg _))
  refine ⟨sub_nonneg.mp le, fun _ => ?_⟩
  rw [eq_comm, ← sub_eq_zero, eq]
  have iff := modes f 0 1 (by decide)
  constructor
  · intro he
    obtain ⟨c,r,hf⟩ := iff.mp fun n hi hj => by simpa [b, (pos n hi hj).ne'] using he n
    exact ⟨c,r,hf,radius h speed c r hf⟩
  · rintro ⟨c,r,hf,_⟩ n
    by_cases hi : n = 0
    · simp [b, hi]
    by_cases hj : n = 1
    · simp [b, hj]
    simp [b, iff.mpr ⟨c,r,hf⟩ n hi hj]
