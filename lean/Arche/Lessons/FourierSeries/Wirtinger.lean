import Mathlib
import Arche.Lessons.FourierSeries.Smooth
open MeasureTheory Filter Topology ComplexConjugate
open scoped Real
noncomputable section
namespace Arche.Lessons.FourierSeries.Wirtinger
open Arche.Lessons.FourierSeries.Smooth

def energy (f : F) := ∫ x, ‖f x‖ ^ 2 ∂μ

lemma parseval (f : F) : HasSum (fun n => ‖a f n‖ ^ 2) (energy f) := by
  have h := AddCircle.hasSum_sq_fourierCoeff (L f)
  simp only [L, μ, AddCircle.fourierCoeff_toLp] at h
  unfold energy
  suffices (∫ x, ‖L f x‖ ^ 2 ∂μ) = ∫ x, ‖f x‖ ^ 2 ∂μ by rw [← this]; exact h
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ f] with x hx
  rw [show L f x = f x from hx]

lemma modes (f : F) (i j : ℤ) (hij : i ≠ j) :
    (∀ n, n ≠ i → n ≠ j → a f n = 0) ↔
    ∃ c d : ℂ, f = c • e i + d • e j := by
  have formula (c d : ℂ) (n : ℤ) :
      a (c • e i + d • e j) n = (if n = i then c else 0) + (if n = j then d else 0) := by
    change AddCircle.fourierCoeff ((fun x => c * e i x) + (fun x => d * e j x)) n = _
    rw [AddCircle.fourierCoeff_add (f := fun x => c * e i x) (g := fun x => d * e j x)
      (Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _))
      (Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _))]
    simp only [Pi.add_apply, AddCircle.fourierCoeff_const_mul, e, AddCircle.fourierCoeff_fourier, Pi.single_apply]
    simp [mul_ite]
  constructor
  · intro h
    refine ⟨a f i, a f j, Smooth.unique ?_⟩
    funext n
    rw [formula]
    split_ifs with hi hj hj
    · exact (hij (hi.symm.trans hj)).elim
    · simp [hi]
    · simp [hj]
    · simp [h n hi hj]
  · rintro ⟨c,d,rfl⟩ n hi hj
    simp [formula, hi, hj]

lemma gap {b : ℤ → ℝ} {s : ℝ} (hs : HasSum b s) (hb : ∀ i, 0 ≤ b i) :
    0 ≤ s ∧ (s = 0 ↔ ∀ i, b i = 0) := by
  have le (i : ℤ) : b i ≤ s := by
    simpa using sum_le_hasSum ({i} : Finset ℤ) (fun j _ => hb j) hs
  refine ⟨(hb 0).trans (le 0), fun h i => le_antisymm ((le i).trans_eq h) (hb i), ?_⟩
  intro h
  exact hs.unique (by rw [show b = fun _ => 0 from funext h]; exact hasSum_zero)

lemma weighted {f g : F} (h : D f g) :
    HasSum (fun n : ℤ => 4 * π^2 * (n : ℝ)^2 * ‖a f n‖^2) (energy g) := by
  convert parseval g using 1
  funext n
  simp [parts h, w, abs_of_pos Real.pi_pos, mul_pow]
  ring_nf
  simp

/-- ana.fourier.wirtinger.proof. Parseval leaves a nonnegative gap off the first harmonics. -/
theorem wirtinger {f g : F} (h : D f g) (hm : (∫ x, f x ∂μ) = 0) :
    energy f ≤ 1 / (4 * π^2) * energy g ∧
    (energy f = 1 / (4 * π^2) * energy g ↔ ∃ c d : ℂ, f = c • e 1 + d • e (-1)) := by
  have hz : a f 0 = 0 := by simpa [a, AddCircle.fourierCoeff, μ] using hm
  let b (n : ℤ) := 4 * π^2 * ((n : ℝ)^2 - 1) * ‖a f n‖^2
  have hs : HasSum b (energy g - 4 * π^2 * energy f) := by
    convert (weighted h).sub ((parseval f).mul_left (4 * π^2)) using 1
    funext n
    unfold b
    ring
  have pos (n : ℤ) (hn : n ≠ 0) (hi : n ≠ 1) (hj : n ≠ -1) :
      0 < 4 * π^2 * ((n : ℝ)^2 - 1) := by
    have hn' : 1 < (n : ℝ)^2 := by
      exact_mod_cast (show (1 : ℤ) < n^2 by
        rcases show n ≤ -2 ∨ 2 ≤ n by omega with h'|h' <;> nlinarith)
    exact mul_pos (by positivity) (sub_pos.mpr hn')
  obtain ⟨le,eq⟩ := gap hs (by
    intro n
    by_cases hn : n = 0
    · simp [b, hn, hz]
    by_cases hi : n = 1
    · simp [b, hi]
    by_cases hj : n = -1
    · simp [b, hj]
    exact mul_nonneg (pos n hn hi hj).le (sq_nonneg _))
  rw [one_div, le_inv_mul_iff₀ (by positivity), show (energy f = (4 * π^2)⁻¹ * energy g) ↔ 4 * π^2 * energy f = energy g by field_simp,
    ← modes f 1 (-1) (by decide)]
  refine ⟨sub_nonneg.mp le, ?_⟩
  rw [eq_comm, ← sub_eq_zero, eq]
  constructor
  · intro he n hi hj
    by_cases hn : n = 0
    · exact hn ▸ hz
    simpa [b, (pos n hn hi hj).ne'] using he n
  · intro he n
    by_cases hi : n = 1
    · simp [b, hi]
    by_cases hj : n = -1
    · simp [b, hj]
    simp [b, he n hi hj]
