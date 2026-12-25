import Mathlib
import Arche.Lessons.First.W8Whole.OneDenominator

set_option autoImplicit false

namespace Arche.Developments.WhichNumbersAreWhole.Claim1

/-!
Certificate for the claim `m1` of `dev.nt.whole.powers.which-numbers-are-whole`, stated in the
opening.

`√` is the real square root and `Nat.fib` are the Fibonacci numbers `0, 1, 1, 2, 3, 5, 8, …`.
-/

open Arche.Lessons.First.W8Whole

/-- `φ = (1 + √5)/2`. -/
noncomputable def phi : ℝ := (1 + √5) / 2

/-- `β = (1 + √3)/2`. -/
noncomputable def beta : ℝ := (1 + √3) / 2

theorem phi_sq : phi ^ 2 = phi + 1 := by
  have h : √(5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [phi]; linear_combination h / 4

theorem beta_sq : beta ^ 2 = beta + 1 / 2 := by
  have h : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [beta]; linear_combination h / 4

theorem beta_irrational : Irrational beta := by
  rintro ⟨r, hr⟩
  have h3 : Irrational √(3 : ℝ) := by exact_mod_cast Nat.prime_three.irrational_sqrt
  exact h3 ⟨2 * r - 1, by push_cast; rw [hr, beta]; ring⟩

/-- The real number `β` is the number of the atom's example. -/
theorem beta_cast : (beta : ℂ) = OneDenominator.beta := by
  simp [beta, OneDenominator.beta, OneDenominator.root]

theorem phi_fib (k : ℕ) : phi ^ (k + 1) = Nat.fib (k + 1) * phi + Nat.fib k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, Nat.fib_add_two]
    push_cast
    linear_combination (Nat.fib (k + 1) : ℝ) * phi_sq

theorem beta_coordinates (k : ℕ) : ∃! p : ℚ × ℚ, beta ^ k = p.1 + p.2 * beta := by
  have ex : ∃ p : ℚ × ℚ, beta ^ k = p.1 + p.2 * beta := by
    induction k with
    | zero => exact ⟨(1, 0), by simp⟩
    | succ k ih =>
      obtain ⟨p, hp⟩ := ih
      refine ⟨(p.2 / 2, p.1 + p.2), ?_⟩
      rw [pow_succ, hp]
      push_cast
      linear_combination (p.2 : ℝ) * beta_sq
  obtain ⟨p, hp⟩ := ex
  refine ⟨p, hp, fun q (hq : beta ^ k = q.1 + q.2 * beta) => ?_⟩
  have h : ((q.2 : ℝ) - p.2) * beta = p.1 - q.1 := by linear_combination hp - hq
  have h2 : q.2 = p.2 := by
    by_contra hne
    have hne' : (q.2 : ℝ) - p.2 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hne)
    refine beta_irrational ⟨(p.1 - q.1) / (q.2 - p.2), ?_⟩
    push_cast
    rw [div_eq_iff hne', ← h, mul_comm]
  rw [h2, sub_self, zero_mul] at h
  exact Prod.ext (by exact_mod_cast (by linarith : (q.1 : ℝ) = p.1)) h2

/-- The claim `m1`. -/
theorem certificate :
    -- the Fibonacci numbers begin with 0 and 1, and each further one is the sum of the last two
    (Nat.fib 0 = 0 ∧ Nat.fib 1 = 1 ∧ ∀ n, Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1)) ∧
    -- they are the coefficients of the powers of φ
    (∀ k : ℕ, 1 ≤ k → phi ^ k = Nat.fib k * phi + Nat.fib (k - 1)) ∧
    -- the powers of φ that are listed
    (phi ^ 2 = phi + 1 ∧ phi ^ 3 = 2 * phi + 1 ∧ phi ^ 4 = 3 * phi + 2 ∧ phi ^ 5 = 5 * phi + 3 ∧
      phi ^ 6 = 8 * phi + 5) ∧
    -- the powers of β that are listed
    (beta ^ 2 = beta + 1 / 2 ∧ beta ^ 3 = 3 / 2 * beta + 1 / 2 ∧ beta ^ 4 = 2 * beta + 3 / 4 ∧
      beta ^ 5 = 11 / 4 * beta + 1 ∧ beta ^ 6 = 15 / 4 * beta + 11 / 8) ∧
    -- each power of β is x + yβ with exactly one pair of rational numbers
    (∀ k : ℕ, ∃! p : ℚ × ℚ, beta ^ k = p.1 + p.2 * beta) ∧
    -- and no integer N ≥ 1 makes all Nx, Ny integers
    (∀ x y : ℕ → ℚ, (∀ k, beta ^ k = x k + y k * beta) →
      ¬ ∃ N : ℤ, 1 ≤ N ∧ ∀ k, (∃ a : ℤ, N * x k = a) ∧ ∃ b : ℤ, N * y k = b) := by
  have p3 : phi ^ 3 = 2 * phi + 1 := by linear_combination (phi + 1) * phi_sq
  have p4 : phi ^ 4 = 3 * phi + 2 := by linear_combination phi * p3 + 2 * phi_sq
  have p5 : phi ^ 5 = 5 * phi + 3 := by linear_combination phi * p4 + 3 * phi_sq
  have p6 : phi ^ 6 = 8 * phi + 5 := by linear_combination phi * p5 + 5 * phi_sq
  have b3 : beta ^ 3 = 3 / 2 * beta + 1 / 2 := by linear_combination (beta + 1) * beta_sq
  have b4 : beta ^ 4 = 2 * beta + 3 / 4 := by linear_combination beta * b3 + 3 / 2 * beta_sq
  have b5 : beta ^ 5 = 11 / 4 * beta + 1 := by linear_combination beta * b4 + 2 * beta_sq
  have b6 : beta ^ 6 = 15 / 4 * beta + 11 / 8 := by linear_combination beta * b5 + 11 / 4 * beta_sq
  refine ⟨⟨rfl, rfl, fun _ => Nat.fib_add_two⟩, fun k hk => ?_, ⟨phi_sq, p3, p4, p5, p6⟩,
    ⟨beta_sq, b3, b4, b5, b6⟩, beta_coordinates, ?_⟩
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
    exact phi_fib j
  · rintro x y h ⟨N, hN, hz⟩
    refine OneDenominator.no_denominator (fun k => ![x k, y k]) (fun k => ?_) ⟨N, hN, fun k j => ?_⟩
    · have := congrArg Complex.ofReal (h k)
      push_cast at this
      rw [beta_cast] at this
      simpa [Fin.sum_univ_two] using this
    · obtain ⟨⟨a, ha⟩, b, hb⟩ := hz k
      fin_cases j
      · exact ⟨a, by simpa using ha.symm⟩
      · exact ⟨b, by simpa using hb.symm⟩

end Arche.Developments.WhichNumbersAreWhole.Claim1
