import Arche.Lessons.Thue.Reduction
import Arche.Lessons.Thue.ThueTheorem

/-!
# Thue's equation

The form is given by its coefficients, as in `Reduction.lean`, and it is irreducible as a polynomial
in two variables over `ℚ`.
-/

namespace Arche.Lessons.Thue.ThueEquation

open Reduction

variable {n : ℕ} {c : ℕ → ℤ}

/-- `F(t, 1)` has no rational zero. -/
lemma no_rational_zero (hn : 3 ≤ n) (hF : Irreducible (form n c)) (r : ℚ) :
    Polynomial.eval r (atOne n c) ≠ 0 := by
  obtain ⟨hc, h⟩ := (irreducible_form_iff (by omega)).mp hF
  intro hr
  have h1 := Polynomial.degree_eq_one_of_irreducible_of_root h hr
  have h2 : (atOne n c).natDegree = 1 := Polynomial.natDegree_eq_of_degree_eq_some h1
  rw [natDegree_atOne hc] at h2
  omega

/-- Step 1: for `m = 0` the only solution is `(0, 0)`. -/
theorem value_zero (hn : 3 ≤ n) (hF : Irreducible (form n c)) {x y : ℤ}
    (h : formValue n c x y = 0) : x = 0 ∧ y = 0 := by
  have hc := leading_ne_zero (by omega) hF
  by_cases hy : y = 0
  · subst hy
    refine ⟨?_, rfl⟩
    have h1 : formValue n c x 0 = c n * x ^ n := by
      rw [formValue, Finset.sum_eq_single n]
      · simp
      · intro i hi hin
        have : n - i ≠ 0 := by have := Finset.mem_range.mp hi; omega
        simp [this]
      · simp
    rw [h1] at h
    exact pow_eq_zero_iff (by omega) |>.mp ((mul_eq_zero.mp h).resolve_left hc)
  · exfalso
    have h1 := formValue_eq (n := n) (c := c) x y hy
    have hy' : (y : ℂ) ≠ 0 := by exact_mod_cast hy
    rw [h, Int.cast_zero, zero_eq_mul, or_iff_right (pow_ne_zero n hy')] at h1
    have h2 := Polynomial.aeval_algebraMap_apply ℂ ((x : ℚ) / y) (atOne n c)
    rw [map_div₀, map_intCast, map_intCast, h1, Polynomial.coe_aeval_eq_eval] at h2
    exact no_rational_zero hn hF _ ((map_eq_zero _).mp h2.symm)

/-- A real zero of `F(t, 1)` is an algebraic number of degree `n`. -/
lemma degree_zero (hn : 3 ≤ n) (hF : Irreducible (form n c)) {θ : ℝ}
    (hθ : Polynomial.aeval θ (atOne n c) = 0) :
    IsAlgebraic ℚ θ ∧ (minpoly ℚ θ).natDegree = n := by
  obtain ⟨hc, h⟩ := (irreducible_form_iff (by omega)).mp hF
  refine ⟨⟨_, h.ne_zero, hθ⟩, ?_⟩
  rw [← minpoly.eq_of_irreducible h hθ, Polynomial.natDegree_mul_C
    (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr h.ne_zero)), natDegree_atOne hc]

/-- Thue's inequality for a real zero, with integers as denominators. -/
lemma approximation (hn : 3 ≤ n) (hF : Irreducible (form n c)) {θ : ℝ}
    (hθ : Polynomial.aeval θ (atOne n c) = 0) {κ : ℝ} (hκ : (n : ℝ) / 2 + 1 < κ) :
    ∃ C > 0, ∀ p q : ℤ, 1 ≤ q → C / (q : ℝ) ^ κ ≤ |θ - p / q| := by
  obtain ⟨halg, hdeg⟩ := degree_zero hn hF hθ
  obtain ⟨C, hC, h⟩ := ThueTheorem.lower_bound halg (by omega) (κ := κ) (by rwa [hdeg])
  refine ⟨C, hC, fun p q hq => ?_⟩
  lift q to ℕ using by omega
  exact_mod_cast h p q (by exact_mod_cast hq)

/-- Step 2: other values, by the reduction of nt.diophantine.thue. -/
theorem other_values (hn : 3 ≤ n) (hF : Irreducible (form n c)) {m : ℤ} (hm : m ≠ 0) :
    {s : ℤ × ℤ | formValue n c s.1 s.2 = m}.Finite := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  exact reduction hn hF hm fun θ hθ =>
    ⟨((n : ℝ) / 2 + 1 + n) / 2, by linarith, approximation hn hF hθ (by linarith)⟩

/-- nt.thue.thue-equation.proof. A form of degree `n ≥ 3` with integer coefficients that is
irreducible over `ℚ` takes each value only finitely often at integers, and the value zero only at
`(0, 0)`. -/
theorem thue_equation (hn : 3 ≤ n) (hF : Irreducible (form n c)) (m : ℤ) :
    {s : ℤ × ℤ | formValue n c s.1 s.2 = m}.Finite ∧
      (m = 0 → {s : ℤ × ℤ | formValue n c s.1 s.2 = m} = {(0, 0)}) := by
  have h0 : {s : ℤ × ℤ | formValue n c s.1 s.2 = 0} = {(0, 0)} := by
    ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
    refine ⟨value_zero hn hF, ?_⟩
    rintro ⟨rfl, rfl⟩
    refine Finset.sum_eq_zero fun i _ => ?_
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp [show n ≠ 0 by omega]
    · simp [hi.ne']
  by_cases hm : m = 0
  · subst hm
    exact ⟨h0 ▸ Set.finite_singleton _, fun _ => h0⟩
  · exact ⟨other_values hn hF hm, fun h => absurd h hm⟩

/-- A degree of at least three is necessary: `x² - 2y² = 1` has infinitely many solutions. -/
theorem degree_two : {s : ℤ × ℤ | s.1 ^ 2 - 2 * s.2 ^ 2 = 1}.Infinite := by
  let f : ℕ → ℤ × ℤ := fun k => (fun s : ℤ × ℤ => (3 * s.1 + 4 * s.2, 2 * s.1 + 3 * s.2))^[k] (1, 0)
  have hsucc (k : ℕ) : f (k + 1) = (3 * (f k).1 + 4 * (f k).2, 2 * (f k).1 + 3 * (f k).2) :=
    Function.iterate_succ_apply' _ _ _
  have hf (k : ℕ) : (f k).1 ^ 2 - 2 * (f k).2 ^ 2 = 1 ∧ 0 < (f k).1 ∧ 0 ≤ (f k).2 := by
    induction k with
    | zero => simp [f]
    | succ k ih =>
      rw [hsucc]
      refine ⟨by linarith [ih.1], ?_, ?_⟩ <;> dsimp only <;> omega
  have hmono : StrictMono fun k => (f k).1 := strictMono_nat_of_lt_succ fun k => by
    rw [hsucc]; have := hf k; dsimp only; omega
  exact Set.infinite_of_injective_forall_mem (f := f)
    (fun a b h => hmono.injective (congrArg Prod.fst h)) fun k => (hf k).1

/-- Irreducibility is necessary: `x³ - xy² = 0` has all solutions with `x = y`. -/
theorem reducible : {s : ℤ × ℤ | s.1 ^ 3 - s.1 * s.2 ^ 2 = 0}.Infinite :=
  Set.infinite_of_injective_forall_mem (f := fun k : ℤ => (k, k))
    (fun _ _ h => congrArg Prod.fst h) fun k => by simp; ring

end Arche.Lessons.Thue.ThueEquation
