import Arche.Lessons.Astra.AnaStepsComputation3.Explosion
import Arche.Lessons.Astra.AnaStepsComputation3.Taylor

namespace Arche.Lessons.Astra.AnaStepsComputation3.Witness
open Explosion Taylor Filter
open scoped Topology

def a : ℕ → ℝ := fun i => if i = 0 then -5 else if i = 1 then 4 else 1
def b : ℕ → ℝ := fun i => if i = 0 then 2 else 4

open Finset in
theorem coefficients :
    (∑ j ∈ range 3, a j) = 0 ∧
    (∑ j ∈ range 3, (j:ℝ)*a j) = ∑ j ∈ range 2, b j ∧
    (∀ x y z u v h : ℝ, z = update h x y u v ↔
      a 0*x+a 1*y+a 2*z = h*(b 0*u+b 1*v)) ∧
    ∀ w : ℂ, (∑ j ∈ range 3, (a j:ℂ)*w^j) = w^2 + 4*w - 5 := by
  refine ⟨by norm_num [sum_range_succ,a],by norm_num [sum_range_succ,a,b],?_,?_⟩
  · intro x y z u v h
    norm_num [a,b,update]
    constructor <;> intro H <;> linarith
  · intro w
    norm_num [sum_range_succ,a]
    ring

/-- At f = 0 the very same update has an unstable difference mode. -/
theorem witness :
    (type_of% coefficients) ∧ (type_of% (@Taylor.both)) ∧ (type_of% (@Explosion.certificate)) ∧
    (∀ h : ℝ, ∀ k : ℕ,
      z h (k+2) = update h (z h k) (z h (k+1)) 0 0 ∧
      z h (k+2) - z h (k+1) = -5*(z h (k+1) - z h k)) ∧
    ¬ Tendsto (fun n : ℕ => z (1/n) n) atTop (𝓝 0) := by
  refine ⟨coefficients,@Taylor.both,@Explosion.certificate,?_,?_⟩
  · intro h k
    rw [(rule h).2.2 k]
    constructor
    · simp [update]
    · ring
  · intro h
    have grow : Tendsto (fun n : ℕ => |z (1/n) n|) atTop atTop :=
      Explosion.certificate.2.2.2.2.2.2.2.2.1
    have small : ∀ᶠ n : ℕ in atTop, |z (1/n) n| < 1 :=
      h.abs.eventually (gt_mem_nhds (by norm_num : |(0:ℝ)| < 1))
    obtain ⟨n,lo,hi⟩ := (small.and (grow.eventually (eventually_gt_atTop 1))).exists
    exact (lt_asymm lo hi)

end Arche.Lessons.Astra.AnaStepsComputation3.Witness
