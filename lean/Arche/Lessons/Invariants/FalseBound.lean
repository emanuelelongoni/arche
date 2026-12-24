import Mathlib
namespace Arche.Lessons.Invariants.FalseBound
noncomputable section
open MvPolynomial
abbrev I := Fin 3 × Bool
def flip (i : I) : I := (i.1, !i.2)
lemma inj : Function.Injective flip := Function.LeftInverse.injective
  (g := flip) (by intro i; simp [flip])

variable {K : Type*} [Field K] [CharP K 2]
local notation "R" => MvPolynomial I K
def D (i : Fin 3) (p : R) := pderiv (i,true) p + pderiv (i,false) p
def L (p : R) := pderiv (0,true) p
def fixed (p : R) := rename flip p = p

omit [CharP K 2] in
lemma stable (i : Fin 3) {p : R} (h : fixed p) : fixed (D i p) := by
  unfold fixed D
  rw [map_add, ← pderiv_rename inj, ← pderiv_rename inj, show rename flip p = p from h]
  exact add_comm _ _

lemma cancel (i : Fin 3) {p : R} (h : fixed p) : constantCoeff (D i p) = 0 := by
  have e := congrArg constantCoeff (pderiv_rename inj (i,true) p)
  rw [show rename flip p = p from h, constantCoeff_rename] at e
  change constantCoeff (pderiv (i,false) p) = _ at e
  rw [D, map_add, e, ← two_mul, show (2 : K) = 0 by simpa using CharP.cast_eq_zero K 2, zero_mul]

omit [CharP K 2] in
lemma rule (i : Fin 3) (p q : R) : D i (p*q) = D i p*q + p*D i q := by
  simp only [D, pderiv_mul]
  ring

omit [CharP K 2] in
lemma plus (i : Fin 3) (p q : R) : D i (p+q) = D i p + D i q := by
  simp only [D, map_add]
  ring

-- One representative of each complementary pair has first bit true.
def test (p : R) := constantCoeff (L (D 1 (D 2 p)))

lemma product {p q : R} (hp : fixed p) (hq : fixed q)
    (ep : test p = 0) (eq : test q = 0) : test (p*q) = 0 := by
  unfold test L at *
  simp only [rule, plus, map_add, pderiv_mul, map_mul, cancel _ hp, cancel _ hq,
    cancel _ (stable 2 hp), cancel _ (stable 2 hq), ep, eq, zero_mul, mul_zero, add_zero]

omit [CharP K 2] in
lemma small {p : R} (h : p.totalDegree ≤ 2) : test p = 0 := by
  unfold test D L
  simp only [map_add, constantCoeff_eq, coeff_pderiv]
  have z (b c : Bool) : p.coeff (0 + Finsupp.single (0,true) 1 +
      Finsupp.single (1,b) 1 + Finsupp.single (2,c) 1) = 0 := by
    apply coeff_eq_zero_of_totalDegree_lt
    apply lt_of_le_of_lt h
    rw [← Finsupp.degree_apply]
    simp
  simp only [z, zero_mul, add_zero]

def cubic (K : Type*) [Field K] : MvPolynomial I K :=
  X (0,true)*X (1,true)*X (2,true) + X (0,false)*X (1,false)*X (2,false)

/-- ring.invariants.false-bound.witness. The involution swaps each pair.
The sum of the four orbit coefficients obstructs generation in degrees ≤ 2. -/
theorem witness (K : Type*) [Field K] [CharP K 2] :
    fixed (cubic K) ∧ cubic K ∉ Algebra.adjoin K
      {p : MvPolynomial I K | fixed p ∧ p.totalDegree ≤ 2} := by
  constructor
  · simp [fixed, cubic, flip, add_comm]
  intro hm
  have closed : fixed (cubic K) ∧ test (cubic K) = 0 := by
    generalize cubic K = x at *
    induction hm using Algebra.adjoin_induction with
    | mem p h => exact ⟨h.1, small h.2⟩
    | algebraMap r => simp [fixed, test, D, L, algebraMap_eq]
    | add p q _ _ hp hq =>
      exact ⟨by rw [fixed, map_add, hp.1, hq.1],
        by have a := hp.2; have b := hq.2; unfold test L at *; simp only [plus, map_add, a, b, add_zero]⟩
    | mul p q _ _ hp hq =>
      exact ⟨by rw [fixed, map_mul, hp.1, hq.1], product hp.1 hq.1 hp.2 hq.2⟩
  have bad := closed.2
  norm_num [test, D, L, cubic, pderiv_mul, pderiv_X, Pi.single_apply] at bad
end
end Arche.Lessons.Invariants.FalseBound
