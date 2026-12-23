import Mathlib
import Arche.Lessons.Equidistribution.Shared
open Filter Topology Polynomial
noncomputable section
namespace Arche.Lessons.Equidistribution.Differences
open Arche.Lessons.FourierSeries.Weyl
open Arche.Lessons.Equidistribution.Shared

/-- The difference `p(n+h)-p(n)`. -/
def diff (p : ℝ[X]) (h : ℝ) : ℝ[X] := p.comp (X + C h) - p

lemma coeffShift (p : ℝ[X]) (h : ℝ) (i : ℕ) : (p.comp (X + C h)).coeff i =
    ∑ e ∈ Finset.range (p.natDegree+1), p.coeff e * (h^(e-i) * (e.choose i : ℝ)) := by
  rw [comp, eval₂_eq_sum_range]
  simp only [finsetSum_coeff, coeff_C_mul, coeff_X_add_C_pow]

/-- Its degree is one less, and its leading coefficient is `k h c_k`. -/
lemma lead {p : ℝ[X]} {m : ℕ} (hp : p.natDegree = m+1) {h : ℝ} (h0 : h ≠ 0) :
    (diff p h).natDegree = m ∧ (diff p h).leadingCoeff = (m+1)*h*p.leadingCoeff := by
  have c : (diff p h).coeff m = (m+1)*h*p.leadingCoeff := by
    rw [diff, coeff_sub, coeffShift, hp, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_eq_zero, leadingCoeff, hp]
    · simp
      ring
    · intro e he
      rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp he)]
      simp
  have pn : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (by rintro rfl; simp at hp)
  have d : (diff p h).natDegree = m := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · apply natDegree_le_iff_coeff_eq_zero.mpr
      intro i hi
      rw [diff, coeff_sub, coeffShift, hp, Finset.sum_range_succ, Finset.sum_eq_zero]
      · rcases (show i = m+1 ∨ m+1 < i by omega) with rfl | hi'
        · simp
        · rw [Nat.choose_eq_zero_of_lt hi', coeff_eq_zero_of_natDegree_lt (n := i) (by omega)]
          simp
      · intro e he
        rw [Nat.choose_eq_zero_of_lt (by have := Finset.mem_range.mp he; omega)]
        simp
    · rw [c]
      have : (m:ℝ)+1 ≠ 0 := by positivity
      exact mul_ne_zero (mul_ne_zero this h0) pn
  exact ⟨d, by rw [leadingCoeff, d, c]⟩

/-- nt.equidistribution.polynomials.proof-by-differences, step 1. Induction on the degree;
the difference theorem of van der Corput lowers it by one. -/
theorem irrationalLead (m : ℕ) : ∀ p : ℝ[X], p.natDegree = m+1 → Irrational p.leadingCoeff →
    A (values p) := by
  induction m with
  | zero =>
    intro p hp hl
    have t := addConst (p.coeff 0) (rotation hl)
    convert t using 2 with k
    rw [values, eval_eq_sum_range, hp, leadingCoeff, hp]
    simp [Finset.sum_range_succ]
    ring
  | succ m ih =>
    intro p hp hl
    apply Arche.Lessons.FourierSeries.Differences.vanDerCorput.2.1
    intro h hh
    have h0 : (h:ℝ) ≠ 0 := by exact_mod_cast hh.ne'
    obtain ⟨d,l⟩ := lead hp h0
    have t := ih (diff p h) d (by
      rw [l]
      have := hl.natCast_mul (show (m+1+1)*h ≠ 0 by positivity)
      push_cast at this ⊢
      exact this)
    convert t using 2 with k
    simp only [values, diff, eval_sub, eval_comp, eval_add, eval_X, eval_C]
    push_cast
    ring_nf

/-- nt.equidistribution.polynomials.proof-by-differences. A real polynomial with an irrational
coefficient of positive index has values `p(1), p(2), …` equidistributed modulo one. -/
theorem polynomials (p : ℝ[X]) (hp : ∃ j, 0 < j ∧ Irrational (p.coeff j)) : A (values p) :=
  general (fun g hg hl => irrationalLead (g.natDegree-1) g (by omega) hl) p hp

end Arche.Lessons.Equidistribution.Differences
