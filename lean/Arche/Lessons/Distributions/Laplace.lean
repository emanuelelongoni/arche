import Arche.Lessons.Distributions.FundamentalLine
import Arche.Lessons.Pde.MeanValue
open Set Filter TopologicalSpace MeasureTheory
open scoped Topology ContDiff
open Arche.Lessons.Distributions.Partial Arche.Lessons.Distributions.TestFunctions
open Arche.Lessons.Distributions.Shared Arche.Lessons.Distributions.Higher
open Arche.Lessons.Distributions.FundamentalLine
namespace Arche.Lessons.Distributions.Laplace

/-!
# The Laplacian

`Δ = ∂₁² + ⋯ + ∂ₙ²` for distributions and for complex functions, and the comparison with the
Laplacian of real functions in the certificate of `ana.pde.mean-value`.
-/

variable {n : ℕ}

/-- `ℝⁿ`. -/
abbrev R (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- `ΔT = ∑ ∂_i² T`. -/
noncomputable def lapD {U : Opens (R n)} (T : Distr U) : Distr U := ∑ i, dD i (dD i T)

/-- `Δf = ∑ ∂_i² f`. -/
noncomputable def lap (f : R n → ℂ) (x : R n) : ℂ := ∑ i, pd i (pd i f) x

/-- The coefficients of `Δ`: `a_α = 1` for `α = 2e_i` and `a_α = 0` for the others. -/
def lapCoef (α : Fin n → ℕ) : ℂ := ∑ i, if α = Pi.single i 2 then 1 else 0

lemma word_two (i : Fin n) : (word (Pi.single i 2 : Fin n → ℕ)).Perm [i, i] :=
  word_perm fun j => by
    by_cases h : i = j
    · subst h; simp
    · simp [h]

lemma DD_two {U : Opens (R n)} (T : Distr U) (i : Fin n) :
    DD (Pi.single i 2 : Fin n → ℕ) T = dD i (dD i T) := by
  rw [DD, List.perm_replicate (n := 2) (a := i) |>.1 (word_two i)]
  rfl

/-- `Δ` is the operator `∑_{|α| ≤ 2} a_α ∂^α` with these coefficients. -/
lemma opD_lap {U : Opens (R n)} (T : Distr U) : opD 2 lapCoef T = lapD T := by
  unfold opD lapD lapCoef
  simp only [Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have ho : order (Pi.single i 2 : Fin n → ℕ) ≤ 2 := by simp [order]
  rw [Finset.sum_eq_single_of_mem ⟨Pi.single i 2, ho⟩ (Finset.mem_univ _) fun α _ hα => by
    rw [ite_eq_right fun h => hα (Subtype.ext h), zero_smul]]
  rw [ite_eq_left rfl, one_smul, DD_two]

/-- The directions are the unit vectors. -/
lemma e_eq (i : Fin n) : (e i : R n) = Pde.MeanValue.e i := by
  simp [e, Coord.basis, Pde.MeanValue.e]

/-- Partial derivatives of the real and of the imaginary part. -/
lemma D_part (L : ℂ →L[ℝ] ℝ) {f : R n → ℂ} {x : R n} (hf : DifferentiableAt ℝ f x) (i : Fin n) :
    Pde.MeanValue.D (fun x => L (f x)) i x = L (pd i f x) := by
  have := L.hasFDerivAt.comp x hf.hasFDerivAt
  rw [Pde.MeanValue.D, ← e_eq]
  exact congrArg (· (e i)) this.fderiv

/-- The Laplacian of the real and of the imaginary part. -/
lemma lap_part (L : ℂ →L[ℝ] ℝ) {U : Set (R n)} (hU : IsOpen U) {f : R n → ℂ}
    (hf : ContDiffOn ℝ ∞ f U) {x : R n} (hx : x ∈ U) :
    ∑ i, Pde.MeanValue.D (Pde.MeanValue.D (fun x => L (f x)) i) i x = L (lap f x) := by
  rw [lap, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : Pde.MeanValue.D (fun x => L (f x)) i =ᶠ[𝓝 x] fun x => L (pd i f x) :=
    eventually_of_mem (hU.mem_nhds hx) fun y hy => D_part L (diffAt hU hf hy) i
  rw [Pde.MeanValue.D, h.fderiv_eq]
  exact D_part L (diffAt hU (pd_smoothOn hU hf i) hx) i

end Arche.Lessons.Distributions.Laplace
