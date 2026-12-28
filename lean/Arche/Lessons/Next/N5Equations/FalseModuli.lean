import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic
import Arche.Lessons.SumsOfSquares.FourthPowers
import Arche.Lessons.Ramsey.Schur

/-! Does some modulus always notice that an equation has no solution? (`nt.equations.false-moduli`) -/

namespace Arche.Lessons.Next.N5Equations.FalseModuli
open MvPolynomial

/-- The equation `P = Q` has the solution `v` in integers different from `0`. -/
def Solves {k : ℕ} (P Q : MvPolynomial (Fin k) ℤ) (v : Fin k → ℤ) : Prop :=
  (∀ i, v i ≠ 0) ∧ eval v P = eval v Q

/-- The integers `v`, all different from `0` and with greatest common divisor `1`, satisfy the
equation `P = Q` modulo `m`. -/
def SolvesMod {k : ℕ} (P Q : MvPolynomial (Fin k) ℤ) (m : ℕ) (v : Fin k → ℤ) : Prop :=
  (∀ i, v i ≠ 0) ∧ Finset.univ.gcd v = 1 ∧ eval v P ≡ eval v Q [ZMOD m]

/-- The claim: an equation without solutions in integers different from `0` has, for
some `m ≥ 1`, no solution modulo `m` in integers different from `0` whose greatest common divisor
is `1`. -/
def Claim : Prop :=
  ∀ (k : ℕ) (P Q : MvPolynomial (Fin k) ℤ), (¬ ∃ v, Solves P Q v) →
    ∃ m : ℕ, 1 ≤ m ∧ ¬ ∃ v, SolvesMod P Q m v

/-- `x⁴ + y⁴`. -/
noncomputable def L : MvPolynomial (Fin 3) ℤ := X 0 ^ 4 + X 1 ^ 4

/-- `z²`. -/
noncomputable def R : MvPolynomial (Fin 3) ℤ := X 2 ^ 2

/-- The example: `x⁴ + y⁴ = z²` has no solution in positive integers. -/
lemma no_positive {x y z : ℤ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : x ^ 4 + y ^ 4 ≠ z ^ 2 := by
  intro h
  lift x to ℕ using hx.le
  lift y to ℕ using hy.le
  lift z to ℕ using hz.le
  exact (SumsOfSquares.FourthPowers.fourthPowers (x := x) (y := y) (z := z)
    (by exact_mod_cast hx) (by exact_mod_cast hy) (by exact_mod_cast hz)).1 (by exact_mod_cast h)

/-- The exponents are even, so it has no solution in integers different from `0`. -/
lemma no_solution : ¬ ∃ v, Solves L R v := by
  rintro ⟨v, ne, h⟩
  simp only [L, R, map_add, map_pow, eval_X] at h
  refine no_positive (abs_pos.mpr (ne 0)) (abs_pos.mpr (ne 1)) (abs_pos.mpr (ne 2)) ?_
  rwa [Even.pow_abs (by decide), Even.pow_abs (by decide), Even.pow_abs (by decide)]

/-- The check: `(1, m, 1)` has greatest common divisor `1` and satisfies it modulo `m`. -/
lemma solution_mod {m : ℕ} (hm : 1 ≤ m) : SolvesMod L R m ![1, m, 1] := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · simp
    · simp; omega
    · simp
  · have d : Finset.univ.gcd (![1, (m : ℤ), 1] : Fin 3 → ℤ) ∣ 1 :=
      Finset.gcd_dvd (f := (![1, (m : ℤ), 1] : Fin 3 → ℤ)) (Finset.mem_univ 0)
    rw [← Finset.normalize_gcd]
    exact normalize_eq_one.mpr (isUnit_of_dvd_one d)
  · simp only [L, R, map_add, map_pow, eval_X]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact (Int.modEq_iff_dvd.mpr ⟨-(m : ℤ) ^ 3, by ring⟩)

/-- Modulo `5` one of `x` and `y` is divisible by `5`: fourth powers are `0` or `1` there, and `2`
is no square. -/
lemma modulo_five {x y z : ℤ} (h : x ^ 4 + y ^ 4 ≡ z ^ 2 [ZMOD 5]) : 5 ∣ x ∨ 5 ∣ y := by
  have fourth : ∀ a : ZMod 5, a ≠ 0 → a ^ 4 = 1 := by decide
  have two : ∀ c : ZMod 5, c ^ 2 ≠ 1 + 1 := by decide
  have e : (x : ZMod 5) ^ 4 + (y : ZMod 5) ^ 4 = (z : ZMod 5) ^ 2 := by
    exact_mod_cast (ZMod.intCast_eq_intCast_iff _ _ 5).mpr h
  by_contra! n
  have hx : (x : ZMod 5) ≠ 0 := fun t => n.1 ((ZMod.intCast_zmod_eq_zero_iff_dvd x 5).mp t)
  have hy : (y : ZMod 5) ≠ 0 := fun t => n.2 ((ZMod.intCast_zmod_eq_zero_iff_dvd y 5).mp t)
  rw [fourth _ hx, fourth _ hy] at e
  exact two _ e.symm

/-- `nt.equations.false-moduli.witness`. The claim is false; what is true: without solutions
modulo some `m` there are none in integers (for integers different from `0`, and for all integers;
no condition on the greatest common divisor here), modulo `5` one of `x` and `y` is divisible by `5`,
and Fermat's equations have solutions modulo
every large prime with no number divisible by it. -/
theorem falseModuli :
    ¬ Claim ∧
    ((¬ ∃ v, Solves L R v) ∧ ∀ m : ℕ, 1 ≤ m → SolvesMod L R m ![1, m, 1]) ∧
    (∀ (k : ℕ) (P Q : MvPolynomial (Fin k) ℤ) (m : ℕ),
      (¬ ∃ v : Fin k → ℤ, (∀ i, v i ≠ 0) ∧ eval v P ≡ eval v Q [ZMOD m]) →
        ¬ ∃ v, Solves P Q v) ∧
    (∀ (k : ℕ) (P Q : MvPolynomial (Fin k) ℤ) (m : ℕ),
      (¬ ∃ v : Fin k → ℤ, eval v P ≡ eval v Q [ZMOD m]) →
        ¬ ∃ v : Fin k → ℤ, eval v P = eval v Q) ∧
    (∀ x y z : ℤ, x ^ 4 + y ^ 4 ≡ z ^ 2 [ZMOD 5] → 5 ∣ x ∨ 5 ∣ y) ∧
    (∀ n : ℕ, 1 ≤ n → ∃ N : ℕ, ∀ p : ℕ, p.Prime → N < p → ∃ x y z : ℤ,
      ¬ (p : ℤ) ∣ x ∧ ¬ (p : ℤ) ∣ y ∧ ¬ (p : ℤ) ∣ z ∧ x ^ n + y ^ n ≡ z ^ n [ZMOD p]) := by
  refine ⟨fun claim => ?_, ⟨no_solution, fun m hm => solution_mod hm⟩, ?_, ?_,
    fun _ _ _ h => modulo_five h, fun n hn => Ramsey.Schur.fermat hn⟩
  · obtain ⟨m, hm, h⟩ := claim 3 L R no_solution
    exact h ⟨_, solution_mod hm⟩
  · rintro k P Q m h ⟨v, ne, e⟩
    exact h ⟨v, ne, by rw [e]⟩
  · rintro k P Q m h ⟨v, e⟩
    exact h ⟨v, by rw [e]⟩

end Arche.Lessons.Next.N5Equations.FalseModuli
