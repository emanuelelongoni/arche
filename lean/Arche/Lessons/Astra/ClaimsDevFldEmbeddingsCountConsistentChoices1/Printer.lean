import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevFldEmbeddingsCountConsistentChoices1.Printer

/-- A true flag records a change of sign. -/
def printRoot (flag : Bool) (x : ℝ) : ℝ := if flag then -x else x

theorem certificate (a b c : Bool) :
    let x := printRoot a √2
    let y := printRoot b √3
    let z := printRoot c √6
    let changes := a.toNat + b.toNat + c.toNat
    (x*y = z ↔ Even changes) ∧ (x*z = 2*y ↔ Even changes) ∧
    (y*z = 3*x ↔ Even changes) := by
  have h : √2 * √3 = √6 := by rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have h' : √2 * √6 = 2 * √3 := by
    rw [← h, ← mul_assoc, Real.mul_self_sqrt (by norm_num)]
  have h'' : √3 * √6 = 3 * √2 := by
    rw [← h, mul_comm (√2), ← mul_assoc, Real.mul_self_sqrt (by norm_num)]
  have p : 0 < √2 := by positivity
  have q : 0 < √3 := by positivity
  have r : 0 < √6 := by positivity
  cases a <;> cases b <;> cases c <;>
    norm_num [printRoot, h, h', h'', Nat.even_iff] <;> exact ⟨by linarith, by linarith, by linarith⟩

end Arche.Lessons.Astra.ClaimsDevFldEmbeddingsCountConsistentChoices1.Printer
