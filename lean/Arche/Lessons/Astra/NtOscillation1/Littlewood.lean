import Arche.Lessons.Astra.NtOscillation1.Boundary
import Arche.Lessons.Astra.NtOscillation1.Link
import Arche.Lessons.Astra.NtOscillation1.PrimeBoundary

namespace Arche.Lessons.Astra.NtOscillation1.Littlewood
open Link Sided Filter Set
open Arche.Lessons.ExplicitFormula.Zeros

lemma err (u : ℝ) : Mellin.err (1/2) u = ratio (1/2) (Real.exp u) := by
  rw [Mellin.err,ratio,Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,
    neg_mul,Real.exp_neg,mul_comm (1/2:ℝ) u]
  exact (div_eq_mul_inv _ _).symm

theorem weighted (B : ℝ) :
    (∃ᶠ x in atTop, B < (Chebyshev.psi x-x)/Real.sqrt x) ∧
    (∃ᶠ x in atTop, (Chebyshev.psi x-x)/Real.sqrt x < B) := by
  simp only [Real.sqrt_eq_rpow,Filter.Frequently,not_lt]
  have rh (K : ℝ) (h : (∀ᶠ x in atTop, ratio (1/2) x ≤ K) ∨
      (∀ᶠ x in atTop, -K ≤ ratio (1/2) x)) : ∀ z ∈ Arche.Lessons.ExplicitFormula.Zeros.strip, z.re = 1/2 := by
    intro z hz
    obtain ⟨h1,h2⟩ := Sided.strip le_rfl (by norm_num) K h hz.2.1 hz.2.2 hz.1
    linarith
  constructor
  · intro h
    have hg := Boundary.certificate B (-1) (.inr rfl) (by
      filter_upwards [Real.tendsto_exp_atTop.eventually h] with u hu
      rw [err, ratio]
      linarith)
    exact impossible (rh B (.inl h)) (K := B) (.inr rfl) hg
  · intro h
    have hg := Boundary.certificate (-B) 1 (.inl rfl) (by
      filter_upwards [Real.tendsto_exp_atTop.eventually h] with u hu
      rw [err, ratio]
      linarith)
    exact impossible (rh (-B) (.inr (by rw [neg_neg]; exact h))) (K := -B) (.inl rfl) hg

open scoped Topology
open Arche.Lessons.Astra.NtExplicit1

/-- Step 5. Either one-sided bound would force both the critical line and
the boundary data contradicted by the finite returning waves. -/
theorem unweighted (B : ℝ) :
    (∃ᶠ x in atTop, B < scaled x) ∧ (∃ᶠ x in atTop, scaled x < B) := by
  refine pi_of_transform ?_ B
  intro K c hc hg
  obtain ⟨rh, data⟩ := PrimeBoundary.boundary K c hc hg
  exact ⟨rh, _, data⟩

/-- The two unbounded quotients, every additive normalisation of li,
and the symmetric principal value at 1. -/
theorem certificate :
    (∀ B : ℝ, (∃ᶠ x in atTop, B < (Chebyshev.psi x-x)/Real.sqrt x) ∧
      (∃ᶠ x in atTop, (Chebyshev.psi x-x)/Real.sqrt x < B)) ∧
    (∀ B : ℝ, (∃ᶠ x in atTop, B < (primes x - li x) * Real.log x / Real.sqrt x) ∧
      (∃ᶠ x in atTop, (primes x - li x) * Real.log x / Real.sqrt x < B)) ∧
    (∀ c : ℝ, (∃ᶠ x in atTop, li x + c < primes x) ∧ (∃ᶠ x in atTop, primes x < li x + c)) ∧
    (∀ x : ℝ, 2 ≤ x → Tendsto (fun ε : ℝ =>
      (∫ t in (0:ℝ)..(1 - ε), 1 / Real.log t) + ∫ t in (1 + ε)..x, 1 / Real.log t)
      (𝓝[>] 0) (𝓝 (li x + Principal.li 2))) ∧
    (∃ᶠ x in atTop, Principal.li x < primes x) ∧ (∃ᶠ x in atTop, primes x < Principal.li x) := by
  refine ⟨weighted, unweighted, shifts unweighted, ?_, ?_⟩
  · intro x hx
    rw [Count.li_eq hx, sub_add_cancel]
    exact Principal.usual (by linarith)
  · obtain ⟨a, b⟩ := shifts unweighted (Principal.li 2)
    constructor
    · refine (a.and_eventually (eventually_ge_atTop (2:ℝ))).mono ?_
      rintro x ⟨he,hx⟩
      rwa [Count.li_eq hx, sub_add_cancel] at he
    · refine (b.and_eventually (eventually_ge_atTop (2:ℝ))).mono ?_
      rintro x ⟨he,hx⟩
      rwa [Count.li_eq hx, sub_add_cancel] at he

end Arche.Lessons.Astra.NtOscillation1.Littlewood
