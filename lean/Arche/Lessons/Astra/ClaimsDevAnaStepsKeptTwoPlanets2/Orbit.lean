import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevAnaStepsKeptTwoPlanets2.Orbit

def step {V : Type*} [AddCommGroup V] (x : V × V) : V × V :=
  let p := x.2 - x.1
  (x.1 + p, p)

def energy (x : ℝ × ℝ) := x.1^2 + x.2^2 - x.1*x.2

theorem go_round :
    let x : ℝ × ℝ := (2,1)
    step x = (1,-1) ∧ step^[2] x = (-1,-2) ∧ step^[3] x = (-2,-1) ∧
    step^[3] x = -x ∧ step^[6] x = x ∧ ∀ n : ℕ, energy (step^[n] x) = 3 := by
  intro x
  have h (y : ℝ × ℝ) : energy (step y) = energy y := by
    simp only [step, energy]
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [x, step, Prod.ext_iff]
  · norm_num [x, Function.iterate_succ_apply', step, Prod.ext_iff]
  · norm_num [x, Function.iterate_succ_apply', step, Prod.ext_iff]
  · norm_num [x, Function.iterate_succ_apply', step, Prod.ext_iff]
  · norm_num [x, Function.iterate_succ_apply', step, Prod.ext_iff]
  · intro n
    induction n with
    | zero => norm_num [energy,x]
    | succ n ih => rw [Function.iterate_succ_apply', h, ih]

def twiceArea (q r : ℝ × ℝ) := |q.1*r.2 - q.2*r.1|

theorem sweep :
    let x : (ℝ × ℝ) × (ℝ × ℝ) := ((2,0),(0,3))
    let y := step x
    let z := step y
    y = ((0,3),(-2,3)) ∧ z = ((-2,3),(-2,0)) ∧
    twiceArea x.1 y.1 = 6 ∧ twiceArea y.1 z.1 = 6 := by
  norm_num [step, twiceArea, Prod.ext_iff]

end Arche.Lessons.Astra.ClaimsDevAnaStepsKeptTwoPlanets2.Orbit
