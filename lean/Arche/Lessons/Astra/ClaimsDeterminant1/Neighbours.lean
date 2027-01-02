import Mathlib
namespace Arche.Lessons.Astra.ClaimsDeterminant1.Neighbours

theorem step {R : Type*} [CommRing R] (a b : R) (x : ℕ → R)
    (h : ∀ k, x (k+2) = a*x (k+1) + b*x k) (k : ℕ) :
    x (k+1)*x (k+3) - x (k+2)^2 = -b*(x k*x (k+2) - x (k+1)^2) := by
  rw [h (k+1),h k]
  ring

theorem certificate {R : Type*} [CommRing R] (a b : R) (x : ℕ → R)
    (h : ∀ k, x (k+2) = a*x (k+1) + b*x k) (k : ℕ) :
    x (k+1)*x (k+3) - x (k+2)^2 = -b*(x k*x (k+2) - x (k+1)^2) ∧
    (Nat.fib (k+1) : ℤ)*Nat.fib (k+3) - (Nat.fib (k+2) : ℤ)^2 = (-1 : ℤ)^k := by
  refine ⟨step a b x h k,?_⟩
  induction k with
  | zero => decide
  | succ k ih =>
    have e := step (1:ℤ) 1 (fun i => (Nat.fib i : ℤ))
      (fun i => by simp [Nat.fib_add_two,add_comm]) (k+1)
    rw [e,ih,pow_succ']

end Arche.Lessons.Astra.ClaimsDeterminant1.Neighbours
