import Arche.Lessons.Astra.NtDedekindZetaSmallGapsAlgebra1.Bound

/-! Step 6, continued. Project the prime series onto a single class and remove the primes
of composite norm. Density is the right-hand logarithmic limit of nt.dedekind-zeta.density. -/

noncomputable section
namespace Arche.Lessons.Astra.NtDedekindZetaSmallGapsAlgebra1.Density

open Set Metric Filter Topology
open NumberField Module Ideal IsDedekindDomain
open Arche.Lessons.DedekindZeta
open Shared Logarithms Primes Complex
open scoped Classical nonZeroDivisors ComplexConjugate
set_option maxHeartbeats 800000


variable {K : Type*} [Field K] [NumberField K]

def allIn (c : Cl K) : Set (Pr K) := {P | pc P = c}

lemma primeSum_eq (M : Set (Pr K)) (s : ℝ) :
    primeSum M s = ∑' P, M.indicator (fun P => (Euler.N P : ℝ)^(-s)) P :=
  tsum_subtype M fun P => (Euler.N P : ℝ)^(-s)

lemma projection (c : Cl K) {s : ℝ} (hs : 1 < s) :
    (primeSum (allIn c) s : ℂ) =
      (classNumber K : ℂ)⁻¹ * ∑ χ : X K, ev χ c⁻¹ * primeSeries χ s := by
  have H (χ : X K) (_ : χ ∈ Finset.univ) := (sum_z χ hs).mul_left (ev χ c⁻¹)
  simp_rw [primeSeries, ← tsum_mul_left]
  rw [← Summable.tsum_finsetSum H, ← tsum_mul_left, primeSum_eq, Complex.ofReal_tsum]
  apply tsum_congr
  intro P
  simp only [z_real, ← mul_assoc, ← map_mul, ← Finset.sum_mul, sum_chars]
  have hn : (classNumber K : ℂ) ≠ 0 := by exact_mod_cast classNumber_ne_zero K
  by_cases hp : pc P = c
  · rw [indicator_of_mem (show P ∈ allIn c from hp), hp, inv_mul_cancel, ite_eq_left rfl,
      inv_mul_cancel₀ hn, one_mul]
  · have hh : c⁻¹ * pc P ≠ 1 := fun e => hp (inv_mul_eq_one.mp e).symm
    rw [indicator_of_notMem (show P ∉ allIn c from hp), ite_eq_right hh]
    simp

lemma basic {s : ℝ} :
    primeSeries (1 : X K) s = (primeSum (univ : Set (Pr K)) s : ℂ) := by
  rw [primeSeries, primeSum_univ, Complex.ofReal_tsum]
  exact tsum_congr fun P => by rw [z_real, ev_one, one_mul]

def main (χ : X K) (s : ℝ) : ℂ := if χ = 1 then (Real.log (1 / (s-1)) : ℂ) else 0

lemma estimates (h₂ : finrank ℚ K = 2) (hD : discr K < 0) (χ : X K) :
    ∃ B : ℝ, ∀ s ∈ Set.Ioc (1 : ℝ) 2, ‖primeSeries χ s - main χ s‖ ≤ B := by
  by_cases h : χ = 1
  · subst χ
    obtain ⟨C,hC⟩ := all_isLogSum K
    refine ⟨C, fun s hs => ?_⟩
    rw [basic, main, ite_eq_left rfl, ← ofReal_sub, norm_real, Real.norm_eq_abs]
    simpa only [one_mul] using hC s hs.1 hs.2
  · simpa only [main, ite_eq_right h, sub_zero] using Bound.bounded h₂ hD h

theorem all_bound (h₂ : finrank ℚ K = 2) (hD : discr K < 0) (c : Cl K) :
    IsLogSum (allIn c) (1 / (classNumber K : ℝ)) := by
  choose B hB using estimates h₂ hD
  refine ⟨∑ χ, B χ, fun s hs hs' => ?_⟩
  have hu : 1 ≤ (classNumber K : ℝ) := by exact_mod_cast classNumber_pos K
  have hmain : ((1 / (classNumber K : ℝ) * Real.log (1 / (s-1)) : ℝ) : ℂ) =
      (classNumber K : ℂ)⁻¹ * ∑ χ : X K, ev χ c⁻¹ * main χ s := by
    simp [main, mul_ite, one_div]
  rw [← Real.norm_eq_abs, ← norm_real, ofReal_sub, projection c hs, hmain, ← mul_sub,
    ← Finset.sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
  refine (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hu)).trans ?_
  refine norm_sum_le_of_le _ fun χ _ => ?_
  rw [← mul_sub, norm_mul, norm_ev, one_mul]
  exact hB χ s ⟨hs, hs'⟩

lemma discard (c : Cl K) {s : ℝ} (hs : 1 < s) :
    |primeSum (allIn c) s - primeSum (good c) s| ≤ B K := by
  let f (P : Pr K) := (Euler.N P : ℝ)^(-s)
  have summ : Summable f := summable_primes hs
  have t := (summ.indicator (allIn c)).sub (summ.indicator (good c))
  have g : Summable ((primeNorm K)ᶜ.indicator f) := summ.indicator _
  refine le_trans ?_ (sum_not_prime hs.le).2
  rw [primeSum_eq, primeSum_eq, primeSum_eq, ← (summ.indicator (allIn c)).tsum_sub
    (summ.indicator (good c)), ← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm t.norm).trans (t.norm.tsum_le_tsum ?_ g)
  intro P
  have hm : P ∈ primeNorm K ↔ (Euler.N P).Prime := Iff.rfl
  by_cases hp : pc P = c <;> by_cases he : (Euler.N P).Prime <;>
    simp [Set.indicator, good, allIn, hp, hm, he, Real.norm_eq_abs, f, abs_of_nonneg (term_nonneg s P), term_nonneg s P]

theorem log_sum (h₂ : finrank ℚ K = 2) (hD : discr K < 0) (c : Cl K) :
    IsLogSum (good c) (1 / (classNumber K : ℝ)) := by
  obtain ⟨C,hC⟩ := all_bound h₂ hD c
  refine ⟨C + B K, fun s hs hs' => ?_⟩
  have h := hC s hs hs'
  have hg := discard c hs
  rw [abs_le] at h hg ⊢
  constructor <;> linarith

theorem in_class (h₂ : finrank ℚ K = 2) (hD : discr K < 0) (c : Cl K) :
    HasDensity (good c) (1 / (classNumber K : ℝ)) ∧ (good c).Infinite := by
  have h := (log_sum h₂ hD c).hasDensity
  have hp : (0 : ℝ) < classNumber K := by exact_mod_cast classNumber_pos K
  exact ⟨h, fun hf => (one_div_pos.mpr hp).ne' (h.unique (density_finite hf))⟩

end Arche.Lessons.Astra.NtDedekindZetaSmallGapsAlgebra1.Density
