import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaGridReachNewsTooLate1.Negative

noncomputable section

def step (r h : ℝ) (v : ℝ → ℝ) (x : ℝ) := (1+r)*v x - r*v (x+h)

/-- Both quadratic perturbations are convex. No continuity of the second derivative
is required for this criterion. -/
private lemma convex {M : ℝ} {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hd : Differentiable ℝ (deriv f)) (bound : ∀ x, |deriv (deriv f) x| ≤ M)
    (s : ℝ) (hs : s = 1 ∨ s = -1) :
    ConvexOn ℝ Set.univ (fun x => M/2*x^2 + s*f x) := by
  have eq : deriv (fun x => M/2*x^2 + s*f x) = fun x => M*x + s*deriv f x := by
    funext x
    rw [deriv_fun_add (by fun_prop) (by fun_prop), deriv_const_mul _ (by fun_prop),
      deriv_const_mul _ (hf x), deriv_pow_field]
    ring
  apply convexOn_univ_of_deriv2_nonneg (by fun_prop)
  · rw [eq]
    fun_prop
  · intro x
    rw [Function.iterate_succ_apply', Function.iterate_one, eq,
      deriv_fun_add (by fun_prop) (by fun_prop), deriv_const_mul _ (by fun_prop),
      deriv_const_mul _ (hd x)]
    have h := abs_le.mp (bound x)
    rcases hs with rfl|rfl <;> simp only [deriv_id''] <;> linarith

private lemma chord {M : ℝ} {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hd : Differentiable ℝ (deriv f)) (bound : ∀ x, |deriv (deriv f) x| ≤ M)
    {r : ℝ} (lo : -1 ≤ r) (hi : r ≤ 0) (h x : ℝ) :
    |step r h f x - f (x-r*h)| ≤ M/2*|r| *(1-|r|)*h^2 := by
  have side (s : ℝ) (hs : s = 1 ∨ s = -1) :=
    (convex hf hd bound s hs).2 (Set.mem_univ x) (Set.mem_univ (x+h))
      (show 0 ≤ 1+r by linarith) (show 0 ≤ -r by linarith) (by ring)
  have plus := side 1 (Or.inl rfl)
  have minus := side (-1) (Or.inr rfl)
  simp only [smul_eq_mul, show (1+r)*x + -r*(x+h) = x-r*h by ring] at plus minus
  rw [step, abs_of_nonpos hi, abs_le]
  constructor
  · linear_combination plus
  · linear_combination minus

/-- m3. Nonnegative weights of total one, followed by the error estimate for
every real mesh spacing, step count and evaluation point. -/
theorem certificate (r h : ℝ) (lo : -1 ≤ r) (hi : r ≤ 0) :
    (0 ≤ 1+r ∧ 0 ≤ -r ∧ (1+r) + (-r) = 1 ∧
      ∀ v x, step r h v x = (1+r)*v x + (-r)*v (x+h)) ∧
    ∀ (f : ℝ → ℝ) (M : ℝ), Differentiable ℝ f → Differentiable ℝ (deriv f) →
      (∀ x, |deriv (deriv f) x| ≤ M) → ∀ (n : ℕ) (x : ℝ),
      |(step r h)^[n] f x - f (x - n*r*h)| ≤ n*(M/2)*|r| *(1-|r|)*h^2 := by
  refine ⟨⟨by linarith, by linarith, by ring, fun v x => by unfold step; ring⟩, ?_⟩
  intro f M hf hd bound n
  let e := M/2*|r| *(1-|r|)*h^2
  induction n with
  | zero => intro x; simp
  | succ n ih =>
    intro x
    let g := (step r h)^[n] f
    let y := x - n*r*h
    have left := mul_le_mul_of_nonneg_left (ih x) (show 0 ≤ 1+r by linarith)
    have right := mul_le_mul_of_nonneg_left (ih (x+h)) (show 0 ≤ -r by linarith)
    have move : |step r h g x - step r h f y| ≤ n*e := by
      rw [show step r h g x - step r h f y =
        (1+r)*(g x-f y) + (-r)*(g (x+h) - f (y+h)) by unfold step; ring]
      apply (abs_add_le _ _).trans
      rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ 1+r by linarith),
        abs_of_nonneg (show 0 ≤ -r by linarith), show y+h = x+h - n*r*h by unfold y; ring]
      unfold g y e
      linear_combination left + right
    rw [Function.iterate_succ_apply', Nat.cast_succ,
      show x - ((n:ℝ)+1)*r*h = y-r*h by unfold y; ring]
    exact (abs_sub_le (step r h g x) (step r h f y) _).trans
      ((add_le_add move (chord hf hd bound lo hi h y)).trans (by unfold e; exact le_of_eq (by ring)))

end
end Arche.Lessons.Astra.ClaimsDevAnaGridReachNewsTooLate1.Negative
