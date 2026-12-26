import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic
import Arche.Lessons.SumsOfSquares.FourthPowers
import Arche.Lessons.Ramsey.Schur

/-! Does some modulus always notice that an equation has no solution? (`nt.equations.false-moduli`) -/

namespace Arche.Lessons.Next.N5Equations.FalseModuli
open MvPolynomial

/-- The equation `P = Q` has the solution `v` in positive integers. -/
def Solves {k : ℕ} (P Q : MvPolynomial (Fin k) ℤ) (v : Fin k → ℤ) : Prop :=
  (∀ i, 0 < v i) ∧ eval v P = eval v Q

/-- The positive integers `v` satisfy the equation `P = Q` modulo `m`. -/
def SolvesMod {k : ℕ} (P Q : MvPolynomial (Fin k) ℤ) (m : ℕ) (v : Fin k → ℤ) : Prop :=
  (∀ i, 0 < v i) ∧ eval v P ≡ eval v Q [ZMOD m]

/-- The claim: an equation without solutions has none modulo some `m ≥ 1`. -/
def Claim : Prop :=
  ∀ (k : ℕ) (P Q : MvPolynomial (Fin k) ℤ), (¬ ∃ v, Solves P Q v) →
    ∃ m : ℕ, 1 ≤ m ∧ ¬ ∃ v, SolvesMod P Q m v

/-- `x⁴ + y⁴`. -/
noncomputable def L : MvPolynomial (Fin 3) ℤ := X 0 ^ 4 + X 1 ^ 4

/-- `z²`. -/
noncomputable def R : MvPolynomial (Fin 3) ℤ := X 2 ^ 2

/-- The example: `x⁴ + y⁴ = z²` has no solution in positive integers. -/
lemma no_solution : ¬ ∃ v, Solves L R v := by
  rintro ⟨v, pos, h⟩
  simp only [L, R, map_add, map_pow, eval_X] at h
  have p (i) := pos i
  obtain ⟨x, hx⟩ := Int.eq_ofNat_of_zero_le (p 0).le
  obtain ⟨y, hy⟩ := Int.eq_ofNat_of_zero_le (p 1).le
  obtain ⟨z, hz⟩ := Int.eq_ofNat_of_zero_le (p 2).le
  have p0 := p 0; have p1 := p 1; have p2 := p 2
  rw [hx] at h p0; rw [hy] at h p1; rw [hz] at h p2
  exact (SumsOfSquares.FourthPowers.fourthPowers (x := x) (y := y) (z := z)
    (by exact_mod_cast p0) (by exact_mod_cast p1) (by exact_mod_cast p2)).1 (by exact_mod_cast h)

/-- The check: `(1, m, 1)` satisfies it modulo `m`. -/
lemma solution_mod {m : ℕ} (hm : 1 ≤ m) : SolvesMod L R m ![1, m, 1] := by
  constructor
  · intro i
    fin_cases i
    · simp
    · simp; omega
    · simp
  · simp only [L, R, map_add, map_pow, eval_X]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact (Int.modEq_iff_dvd.mpr ⟨-(m : ℤ) ^ 3, by ring⟩)

/-- `nt.equations.false-moduli.witness`. The claim is false; what is true is the converse, and that
Fermat's equations have solutions modulo every large prime with no number divisible by it. -/
theorem falseModuli :
    ¬ Claim ∧
    ((¬ ∃ v, Solves L R v) ∧ ∀ m : ℕ, 1 ≤ m → SolvesMod L R m ![1, m, 1]) ∧
    (∀ (k : ℕ) (P Q : MvPolynomial (Fin k) ℤ) (m : ℕ),
      (¬ ∃ v : Fin k → ℤ, eval v P ≡ eval v Q [ZMOD m]) →
        ¬ ∃ v : Fin k → ℤ, eval v P = eval v Q) ∧
    (∀ n : ℕ, 1 ≤ n → ∃ N : ℕ, ∀ p : ℕ, p.Prime → N < p → ∃ x y z : ℤ,
      ¬ (p : ℤ) ∣ x ∧ ¬ (p : ℤ) ∣ y ∧ ¬ (p : ℤ) ∣ z ∧ x ^ n + y ^ n ≡ z ^ n [ZMOD p]) := by
  refine ⟨fun claim => ?_, ⟨no_solution, fun m hm => solution_mod hm⟩, ?_,
    fun n hn => Ramsey.Schur.fermat hn⟩
  · obtain ⟨m, hm, h⟩ := claim 3 L R no_solution
    exact h ⟨_, solution_mod hm⟩
  · rintro k P Q m h ⟨v, e⟩
    exact h ⟨v, by rw [e]⟩

end Arche.Lessons.Next.N5Equations.FalseModuli
