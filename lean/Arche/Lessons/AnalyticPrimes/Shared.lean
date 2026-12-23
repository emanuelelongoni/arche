import Mathlib
import Arche.Lessons.AnalyticPrimes.Characters

/-! Auxiliary lemmas for the two proofs of nt.analytic.l-one and for nt.analytic.dirichlet.proof:
the holomorphic function of nt.analytic.characters (b), and the principal series near one. -/

namespace Arche.Lessons.AnalyticPrimes.Shared
open Complex Filter Set Characters
open scoped Topology LSeries.notation
noncomputable section
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- The open half-plane of positive real part. -/
def H : Set ℂ := {s | 0 < s.re}

lemma openH : IsOpen H := isOpen_lt continuous_const continuous_re

/-- The sum of the ordered series of a nonprincipal character, for positive real part. -/
def value (s : ℂ) : ℂ := s * I χ s

lemma value_sum (h : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun N => partialSums χ N s) atTop (𝓝 (value χ s)) := (nonprincipal χ h hs).1

lemma value_one (h : χ ≠ 1) :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, χ ((n : ZMod q)+1) / ((n : ℂ)+1))
      atTop (𝓝 (value χ 1)) := by
  simpa [partialSums, cpow_neg, div_eq_mul_inv] using value_sum χ h (s := 1) (by simp)

lemma value_differentiableOn (h : χ ≠ 1) : DifferentiableOn ℂ (value χ) H :=
  fun _ hs => (nonprincipal χ h hs).2.differentiableWithinAt

lemma value_eq (h : χ ≠ 1) {s : ℂ} (hs : 1 < s.re) : LSeries ↗χ s = value χ s := by
  have A := (product χ hs).1.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  refine tendsto_nhds_unique (A.congr fun N => ?_) (value_sum χ h (by linarith))
  rw [Function.comp_apply, Finset.sum_range_succ', LSeries.term_zero, add_zero, partialSums]
  apply Finset.sum_congr rfl
  intro n _
  rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n), div_eq_mul_inv, cpow_neg]
  push_cast
  rfl

/-- The principal series with its pole cancelled. -/
def G (q : ℕ) : ℂ → ℂ :=
  Function.update (fun s => (s-1) * (riemannZeta s * factors q s)) 1 (factors q 1)

lemma G_eq {s : ℂ} (hs : 1 < s.re) :
    G q s = (s-1) * LSeries ↗(1 : DirichletCharacter ℂ q) s := by
  have : s ≠ 1 := by rintro rfl; simp at hs
  rw [G, Function.update_of_ne this, (principal q).1 s hs]

lemma G_one : G q 1 ≠ 0 := by
  simpa [G] using (principal q).2.2.2

lemma G_differentiableOn : DifferentiableOn ℂ (G q) H := by
  have P := principal q
  have away (s : ℂ) (hs : 0 < s.re) (h1 : s ≠ 1) : DifferentiableAt ℂ (G q) s := by
    have D : DifferentiableAt ℂ (fun s => (s-1) * (riemannZeta s * factors q s)) s :=
      (differentiableAt_id.sub_const 1).mul ((differentiableAt_riemannZeta h1).mul (smooth q s))
    refine D.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds h1] with z hz
    exact Function.update_of_ne hz _ _
  intro s hs
  by_cases h1 : s = 1
  · subst h1
    refine (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_
      ?_).differentiableAt.differentiableWithinAt
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (openH.mem_nhds hs)] with z hz hz'
      exact away z hz' hz
    · exact continuousAt_update_same.mpr P.2.2.1
  · exact (away s hs h1).differentiableWithinAt

/-- Summation by parts: an antitone weight against bounded partial sums of a character. -/
lemma abel (hχ : χ ≠ 1) (f : ℕ → ℝ) (hf : Antitone f) (pos : ∀ n, 0 ≤ f n) (M n : ℕ) :
    ‖∑ i ∈ Finset.range n, (f i : ℂ) * χ ((M+i : ℕ) + 1 : ZMod q)‖ ≤ 2 * q * f 0 := by
  set g : ℕ → ℂ := fun i => χ ((M+i : ℕ) + 1 : ZMod q)
  have B (k : ℕ) : ‖∑ i ∈ Finset.range k, g i‖ ≤ 2 * q := by
    have : ∑ i ∈ Finset.range k, g i = S χ (M+k) - S χ M := by
      rw [S, S, Finset.sum_range_add, add_sub_cancel_left]
    rw [this, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (bounded χ hχ _) (bounded χ hχ _))
  have E := Finset.sum_range_by_parts f g n
  simp only [real_smul] at E
  rw [E]
  have tel : ∑ i ∈ Finset.range (n-1), (f i - f (i+1)) = f 0 - f (n-1) :=
    Finset.sum_range_sub' f (n-1)
  refine (norm_sub_le _ _).trans ?_
  have b1 : ‖(f (n-1) : ℂ) * ∑ i ∈ Finset.range n, g i‖ ≤ f (n-1) * (2*q) := by
    rw [norm_mul, Complex.norm_of_nonneg (pos _)]
    exact mul_le_mul_of_nonneg_left (B n) (pos _)
  have b2 : ‖∑ i ∈ Finset.range (n-1), ((f (i+1) - f i : ℝ) : ℂ) *
      ∑ j ∈ Finset.range (i+1), g j‖ ≤ ∑ i ∈ Finset.range (n-1), (f i - f (i+1)) * (2*q) := by
    refine norm_sum_le_of_le _ fun i _ => ?_
    have h := sub_nonneg.mpr (hf (Nat.le_succ i))
    rw [norm_mul, ← norm_neg ((_ : ℝ) : ℂ), ← ofReal_neg, neg_sub, Complex.norm_of_nonneg h]
    exact mul_le_mul_of_nonneg_left (B _) h
  rw [← Finset.sum_mul, tel] at b2
  linarith

end
end Arche.Lessons.AnalyticPrimes.Shared
