import Mathlib

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsSameEverywhere1.Coins

noncomputable section

/-- For either initial size use a row of three independent fair bits.
With only two players left we ignore the third bit. -/
def next (n : ℕ) (x y z : Bool) : ℕ :=
  let ones := x.toNat + y.toNat + (if n = 3 then z.toNat else 0)
  if n ≤ 1 then 1 else if ones = 0 then n else ones

/-- Count the length-t records still undecided after t rounds, by
partitioning the records according to the first row. -/
def count : ℕ → ℕ → ℕ
  | 0,n => if 1 < n then 1 else 0
  | t+1,n => ∑ x : Bool, ∑ y : Bool, ∑ z : Bool, count t (next n x y z)

/-- The tail probability P(wait > t), out of the 8^t equiprobable records. -/
def tail (n t : ℕ) : ℝ := count t n / (8:ℝ)^t

theorem formulas (t : ℕ) :
    count t 1 = 0 ∧ tail 2 t = (1/2:ℝ)^t ∧
    tail 3 t = (3/2:ℝ)*(1/2:ℝ)^t - (1/2:ℝ)*(1/4:ℝ)^t := by
  induction t with
  | zero => norm_num [tail,count]
  | succ t ih =>
    obtain ⟨one,two,three⟩ := ih
    have r2 : count (t+1) 2 = 4*count t 2 := by
      norm_num [count,Fintype.sum_bool,next,one]
      omega
    have r3 : count (t+1) 3 = 2*count t 3 + 3*count t 2 := by
      norm_num [count,Fintype.sum_bool,next,one]
      omega
    refine ⟨by norm_num [count, Fintype.sum_bool, next, one],?_,?_⟩
    · rw [show tail 2 (t+1) = tail 2 t / 2 by
        unfold tail
        rw [r2,pow_succ]
        push_cast
        ring, two, pow_succ]
      ring
    · rw [show tail 3 (t+1) = tail 3 t / 4 + 3 * tail 2 t / 8 by
        unfold tail
        rw [r3,pow_succ]
        push_cast
        ring, three, two, pow_succ, pow_succ]
      ring

/-- Tail-sum formula for the expected number of rounds, including the
decisive round. HasSum also proves convergence in both cases. -/
theorem certificate : HasSum (tail 2) 2 ∧ HasSum (tail 3) (7/3) := by
  have two : HasSum (fun t : ℕ => (1/2:ℝ)^t) 2 := by
    convert hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) using 1
    norm_num
  have four : HasSum (fun t : ℕ => (1/4:ℝ)^t) (4/3) := by
    convert hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num) using 1
    norm_num
  rw [funext fun t => (formulas t).2.1, funext fun t => (formulas t).2.2]
  refine ⟨two,?_⟩
  convert (two.mul_left (3/2)).sub (four.mul_left (1/2)) using 1
  norm_num

end
end Arche.Lessons.Astra.ClaimsSameEverywhere1.Coins

