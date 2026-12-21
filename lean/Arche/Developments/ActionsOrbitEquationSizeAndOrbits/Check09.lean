import Mathlib.GroupTheory.Index
import Mathlib.Data.Nat.Factorization.Basic

namespace Arche.Developments.ActionsOrbitEquationSizeAndOrbits.Check09
open MulAction
open scoped Classical

variable (G X : Type*) [Group G] [MulAction G X] [Fintype X]

theorem sumOrbits :
    Nat.card X = ∑ w : orbitRel.Quotient G X, Nat.card (orbit G w.out) :=
  (Nat.card_congr (selfEquivSigmaOrbits G X)).trans Nat.card_sigma

theorem escape (d : ℕ) (h : ¬ d ∣ Nat.card X) :
    ∃ x : X, ¬ d ∣ Nat.card (orbit G x) := by
  by_contra! hall
  apply h
  rw [sumOrbits G X]
  exact Finset.dvd_sum fun w _ => hall w.out

variable [Fintype G]

omit [Fintype X] in
theorem transfer {p n m k : ℕ} (hp : p.Prime) (hg : Nat.card G = p^n * m)
    (hm : ¬ p ∣ m) (x : X) (hx : ¬ p^(k+1) ∣ Nat.card (orbit G x)) :
    p^(n-k) ∣ Nat.card (stabilizer G x) := by
  have prod : Nat.card (orbit G x) * Nat.card (stabilizer G x) = Nat.card G := by
    have count := (stabilizer G x).index_mul_card
    rw [index_stabilizer, Set.ncard_def] at count
    exact count
  have nz := mul_ne_zero_iff.mp (show Nat.card (orbit G x) * Nat.card (stabilizer G x) ≠ 0 by rw [prod]; exact Nat.card_pos.ne')
  have mn : m ≠ 0 := fun h => hm (h.symm ▸ dvd_zero p)
  have add := congrArg (fun a : ℕ => a.factorization p) (prod.trans hg)
  rw [Nat.factorization_mul nz.1 nz.2, Nat.factorization_mul (pow_ne_zero n hp.ne_zero) mn,
    Finsupp.add_apply, Finsupp.add_apply, Nat.factorization_pow_self hp,
    Nat.factorization_eq_zero_of_not_dvd hm] at add
  rw [hp.pow_dvd_iff_le_factorization nz.1] at hx
  rw [hp.pow_dvd_iff_le_factorization nz.2]
  omega

theorem certificate (hg : Nat.card G = 72) (hx : Nat.card X = 10) :
    (3^2 ∣ 72 ∧ ¬ 3^3 ∣ 72 ∧ 3^2 = 9 ∧ 3^2 ≠ 3 ∧ 3^2 ≠ 8 ∧ 3^2 ≠ 72) ∧
    (2^3 ∣ 72 ∧ ¬ 2^4 ∣ 72 ∧ 2 ∣ 10 ∧ ¬ 4 ∣ 10 ∧
      (1 : ℕ) ≠ 0 ∧ (1 : ℕ) ≠ 2 ∧ (1 : ℕ) ≠ 3 ∧
      2^(3-1) = 4 ∧ 2^(3-1) ≠ 2 ∧ 2^(3-1) ≠ 8) ∧
    (∃ x : X, ¬ 3 ∣ Nat.card (orbit G x)) ∧
    (∀ x : X, ¬ 3 ∣ Nat.card (orbit G x) → 9 ∣ Nat.card (stabilizer G x)) ∧
    (∃ x : X, ¬ 4 ∣ Nat.card (orbit G x)) ∧
    (∀ x : X, ¬ 4 ∣ Nat.card (orbit G x) → 4 ∣ Nat.card (stabilizer G x)) :=
  ⟨by decide, by decide, escape G X 3 (by rw [hx]; decide),
    transfer G X (p := 3) (n := 2) (m := 8) (k := 0) (by decide) hg (by decide),
    escape G X 4 (by rw [hx]; decide),
    transfer G X (p := 2) (n := 3) (m := 9) (k := 1) (by decide) hg (by decide)⟩

#print axioms certificate
end Arche.Developments.ActionsOrbitEquationSizeAndOrbits.Check09
