import Arche.Lessons.RealClosed.Transfer
import Mathlib.Algebra.MvPolynomial.Eval

/-! # Points with coordinates in a larger real closed field

The use of part (a) of logic.real.transfer for a system of polynomial inequalities with coefficients in
the smaller field. -/

open FirstOrder FirstOrder.Language
namespace Arche.Lessons.RealClosed.Points
open Formulas Conditions Transfer

universe u
variable {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {S : Type*} [Field S] [LinearOrder S] [IsStrictOrderedRing S] [Algebra R S] {n : ℕ}

variable (S) in
omit [LinearOrder R] [IsStrictOrderedRing R] [LinearOrder S] [IsStrictOrderedRing S] in
/-- A polynomial over `R` is a polynomial over `ℤ` with constants from `R`. -/
lemma exists_poly (g : MvPolynomial (Fin n) R) : ∃ p : Poly (R ⊕ Fin n),
    (∀ x : Fin n → R, p.eval (Sum.elim (fun a => a) x) = MvPolynomial.eval x g) ∧
      ∀ x : Fin n → S, p.eval (Sum.elim (algebraMap R S) x) = MvPolynomial.aeval x g := by
  induction g using MvPolynomial.induction_on with
  | C a => exact ⟨.var (.inl a), by simp, by simp⟩
  | add g h hg hh =>
    obtain ⟨p, h1, h2⟩ := hg
    obtain ⟨q, h3, h4⟩ := hh
    exact ⟨p + q, by simp [h1, h3], by simp [h2, h4]⟩
  | mul_X g i hg =>
    obtain ⟨p, h1, h2⟩ := hg
    exact ⟨p * .var (.inr i), by simp [h1], by simp [h2]⟩

variable (S) in
omit [IsStrictOrderedRing R] [IsStrictOrderedRing S] in
/-- The system `gᵢ ≥ 0`, `hⱼ > 0` as a condition with constants from `R`. -/
lemma exists_condition (gs hs : List (MvPolynomial (Fin n) R)) : ∃ c : Comb (R ⊕ Fin n),
    (∀ x : Fin n → R, c.Holds (Sum.elim (fun a => a) x) ↔
      (∀ g ∈ gs, 0 ≤ MvPolynomial.eval x g) ∧ ∀ h ∈ hs, 0 < MvPolynomial.eval x h) ∧
    ∀ x : Fin n → S, c.Holds (Sum.elim (algebraMap R S) x) ↔
      (∀ g ∈ gs, 0 ≤ MvPolynomial.aeval x g) ∧ ∀ h ∈ hs, 0 < MvPolynomial.aeval x h := by
  induction gs with
  | nil =>
    induction hs with
    | nil => exact ⟨.tt, by simp [Comb.Holds], by simp [Comb.Holds]⟩
    | cons h hs ih =>
      obtain ⟨c, h1, h2⟩ := ih
      obtain ⟨p, h3, h4⟩ := exists_poly S h
      exact ⟨.and (.pos p) c, by simp_all [Comb.Holds], by simp_all [Comb.Holds]⟩
  | cons g gs ih =>
    obtain ⟨c, h1, h2⟩ := ih
    obtain ⟨p, h3, h4⟩ := exists_poly S g
    refine ⟨.and (.or (.zero p) (.pos p)) c, fun x => ?_, fun x => ?_⟩
    · rw [Comb.Holds, Comb.Holds, Comb.Holds, Comb.Holds, h1, h3, List.forall_mem_cons, and_assoc,
        le_iff_eq_or_lt, eq_comm]
    · rw [Comb.Holds, Comb.Holds, Comb.Holds, Comb.Holds, h2, h4, List.forall_mem_cons, and_assoc,
        le_iff_eq_or_lt, eq_comm]

/-- Let `R ⊆ S` be real closed. If a system of inequalities `gᵢ ≥ 0`, `hⱼ > 0` with coefficients in `R`
has a solution in `S^n`, it has one in `R^n`: the sentence `∃ x₁ ⋯ ∃ x_n` with constants from `R` is
true in `S`, so it is true in `R`. -/
theorem exists_point [IsRealClosed R] [IsRealClosed S] (gs hs : List (MvPolynomial (Fin n) R))
    (x : Fin n → S) (h1 : ∀ g ∈ gs, 0 ≤ MvPolynomial.aeval x g)
    (h2 : ∀ h ∈ hs, 0 < MvPolynomial.aeval x h) :
    ∃ x : Fin n → R, (∀ g ∈ gs, 0 ≤ MvPolynomial.eval x g) ∧ ∀ h ∈ hs, 0 < MvPolynomial.eval x h := by
  obtain ⟨c, hR, hS⟩ := exists_condition S gs hs
  let φ : L.Formula R := c.toFormula.iExs (Fin n)
  have h := realize_comp (algebraMap R S) φ fun a => a
  simp only [φ, Formula.realize_iExs, Comb.realize_toFormula] at h
  obtain ⟨y, hy⟩ := h.2 ⟨x, (hS x).2 ⟨h1, h2⟩⟩
  exact ⟨y, (hR y).1 hy⟩

/-- A sum of squares of polynomials has no negative values. -/
lemma eval_nonneg {t : MvPolynomial (Fin n) R} (ht : IsSumSq t) (x : Fin n → R) :
    0 ≤ MvPolynomial.eval x t := by
  induction ht with
  | zero => simp
  | sq_add a _ ih => rw [map_add, map_mul]; exact add_nonneg (mul_self_nonneg _) ih

end Arche.Lessons.RealClosed.Points
