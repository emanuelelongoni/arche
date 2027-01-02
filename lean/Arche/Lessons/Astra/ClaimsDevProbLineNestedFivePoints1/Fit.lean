import Mathlib

open Polynomial
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevProbLineNestedFivePoints1.Fit

def place (i : Fin 5) : ℝ := (i.val : ℝ) - 2
def height : Fin 5 → ℝ := ![1,3,2,5,4]

def error (p : ℝ[X]) : ℝ := ∑ i, (height i - p.eval (place i)) ^ 2

def Best (d : ℕ) (p : ℝ[X]) (r : ℝ) : Prop :=
  p.natDegree ≤ d ∧ error p = r ∧
  ∀ q : ℝ[X], q.natDegree ≤ d → r ≤ error q ∧ (error q = r ↔ q = p)

/-- The residual is orthogonal to the columns 1, x, ..., x^d, hence to
the difference of the fitted values and those of any competitor. -/
private lemma normal {d : ℕ} (hd : d ≤ 4) {p : ℝ[X]} {r : ℝ} (hp : p.natDegree ≤ d)
    (hr : error p = r)
    (mom : ∀ j ∈ Finset.range (d+1), ∑ i, (height i - p.eval (place i)) * place i ^ j = 0) :
    Best d p r := by
  refine ⟨hp,hr,fun q hq => ?_⟩
  have bound : (p-q).natDegree < d+1 :=
    Nat.lt_succ_of_le ((natDegree_sub_le p q).trans (max_le hp hq))
  have ortho : ∑ i, (height i - p.eval (place i)) * (p-q).eval (place i) = 0 := by
    simp_rw [eval_eq_sum_range' bound, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j hj
    simp_rw [mul_left_comm (height _ - _) ((p-q).coeff j), ← Finset.mul_sum, mom j hj, mul_zero]
  let Δ (i : Fin 5) := p.eval (place i) - q.eval (place i)
  have pyth : error q = r + ∑ i, Δ i ^ 2 := by
    rw [← hr, ← add_zero (error p), ← mul_zero (2 : ℝ), ← ortho, Finset.mul_sum,
      error, error, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [eval_sub]
    unfold Δ
    ring
  refine ⟨pyth.ge.trans' (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)),
    ⟨fun eq => ?_, fun e => e.symm ▸ hr⟩⟩
  have zero : ∑ i, Δ i ^ 2 = 0 := by linarith
  have inj : Function.Injective place := by
    intro i j h
    apply Fin.ext
    unfold place at h
    exact_mod_cast sub_left_inj.mp h
  apply eq_of_natDegree_lt_card_of_eval_eq q p inj
  · intro i
    have z := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp zero i
      (Finset.mem_univ _)
    exact (sub_eq_zero.mp (sq_eq_zero_iff.mp z)).symm
  · rw [Fintype.card_fin]; omega

def line : ℝ[X] := C 3 + C (4/5) * X
def quadratic : ℝ[X] := C (23/7) + C (4/5) * X - C (1/7) * X^2
def cubic : ℝ[X] := C (23/7) + C (13/12) * X - C (1/7) * X^2 - C (1/12) * X^3
def quartic : ℝ[X] := C 2 + C (13/12) * X + C (21/8) * X^2 - C (1/12) * X^3 - C (5/8) * X^4

theorem certificate :
    Best 0 (C 3) 10 ∧ Best 1 line (18/5) ∧ Best 2 quadratic (116/35) ∧
    Best 3 cubic (45/14) ∧ Best 4 quartic 0 ∧
    (∀ x, line.eval x = 3 + 4*x/5) ∧ line.eval 3 = 27/5 ∧
    quartic.natDegree = 4 ∧ quartic.eval 3 = -24 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  case refine_6 => intro x; simp [line]; ring
  case refine_7 => norm_num [line]
  case refine_8 => unfold quartic; compute_degree!
  case refine_9 => norm_num [quartic]
  all_goals
    apply normal (by decide)
    · try simp only [line, quadratic, cubic, quartic]
      compute_degree!
    · norm_num [error, Fin.sum_univ_succ, height, place, line, quadratic, cubic, quartic]
    · intro j hj
      rw [Finset.mem_range] at hj
      interval_cases j <;> norm_num [Fin.sum_univ_succ, height, place, line, quadratic, cubic, quartic]

end Arche.Lessons.Astra.ClaimsDevProbLineNestedFivePoints1.Fit
