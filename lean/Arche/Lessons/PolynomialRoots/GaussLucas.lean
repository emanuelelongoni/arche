import Mathlib
open Polynomial
namespace Arche.Lessons.PolynomialRoots.GaussLucas
open scoped ComplexConjugate

/-- ring.roots.gauss-lucas.proof -/
theorem mean {n : ℕ} (hn : 1 ≤ n) (f : ℂ[X]) (deg : f.natDegree = n)
    (a : Fin n → ℂ) (ha : f.roots = Finset.univ.val.map a)
    (z : ℂ) (hz : eval z (derivative f) = 0) :
    ∃ t : Fin n → ℝ, (∀ i, 0 ≤ t i) ∧ ∑ i, t i = 1 ∧
      z = ∑ i, (t i : ℂ) * a i := by
  by_cases root : ∃ i, z = a i
  · obtain ⟨i, hi⟩ := root
    exact ⟨fun j => if i = j then 1 else 0, by intro j; dsimp; split <;> simp,
      by simp, by simp [hi, apply_ite, ite_mul]⟩
  push Not at root
  have fn : f ≠ 0 := by intro h; simp [h] at deg; omega
  have nz : eval z f ≠ 0 := by
    intro h
    have mem := (mem_roots fn).mpr (show IsRoot f z from h)
    rw [ha, Multiset.mem_map] at mem
    obtain ⟨i, _, e⟩ := mem
    exact root i e.symm
  have logDeriv : ∑ i, 1 / (z-a i) = (0 : ℂ) := by
    have e := (IsAlgClosed.splits f).eval_derivative_div_eval_of_ne_zero nz
    rw [hz, zero_div, ha, Multiset.map_map] at e
    exact e.symm
  let s (i : Fin n) : ℝ := (Complex.normSq (z-a i))⁻¹
  have pos (i) : 0 < s i := inv_pos.mpr (Complex.normSq_pos.mpr (sub_ne_zero.mpr (root i)))
  have inv (i) : 1 / (z-a i) = conj (z-a i) * (s i : ℂ) := by
    rw [one_div, Complex.inv_def]
  simp_rw [inv] at logDeriv
  have balance := congrArg (starRingEnd ℂ) logDeriv
  simp only [map_sum, map_mul, starRingEnd_self_apply, Complex.conj_ofReal, map_zero,
    sub_mul, Finset.sum_sub_distrib] at balance
  let S := ∑ i, s i
  have total : 0 < S := Finset.sum_pos (fun i _ => pos i) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have weighted : z * (S : ℂ) = ∑ i, (s i : ℂ) * a i := by
    unfold S
    rw [Complex.ofReal_sum, Finset.mul_sum, sub_eq_zero.mp balance]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  refine ⟨fun i => s i / S, fun i => (div_pos (pos i) total).le, ?_, ?_⟩
  · rw [← Finset.sum_div]
    exact div_self total.ne'
  simp only [Complex.ofReal_div, div_mul_eq_mul_div, ← Finset.sum_div, ← weighted]
  exact (mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr total.ne')).symm

