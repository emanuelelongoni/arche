import Arche.Lessons.Next.CxPlane.RootsOfUnity
import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevAnaComplexCauchyFormulaFourPoints3.Remainder

open Arche.Lessons.Next.CxPlane.RootsOfUnity
open Polynomial Finset
open scoped ComplexConjugate

theorem certificate (n k : ℕ) (hn : 1 ≤ n) (z : ℂ) :
    (1 / (n : ℂ)) * ∑ w ∈ Ω n, w^k * ∑ j ∈ range n, (z * conj w)^j = z^(k % n) := by
  have deg : (X ^ (k % n) : ℂ[X]).degree < n := by
    rw [degree_X_pow]
    exact_mod_cast Nat.mod_lt k hn
  have f := formula hn deg z
  simp only [eval_pow, eval_X] at f
  refine Eq.trans ?_ f.symm
  congr 1
  refine sum_congr rfl fun w hw => ?_
  have e : w^k = w^(k % n) := by
    calc
      w^k = w^(k % n + n*(k/n)) := by rw [Nat.mod_add_div]
      _ = w^(k % n) := by rw [pow_add,pow_mul,(mem_Ω hn w).mp hw,one_pow,mul_one]
  rw [e]

end Arche.Lessons.Astra.ClaimsDevAnaComplexCauchyFormulaFourPoints3.Remainder
