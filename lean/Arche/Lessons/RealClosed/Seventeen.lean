import Arche.Lessons.RealClosed.Points
import Arche.Lessons.RealClosed.ClosureExists
import Mathlib.Algebra.MvPolynomial.Funext

/-! # Hilbert's seventeenth problem (logic.real.seventeen.proof) -/

open Polynomial
namespace Arche.Lessons.RealClosed.Seventeen
open Shared ClosureExists Points

universe u
variable {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R] {n : ℕ}

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- A sum of squares of fractions has a common denominator. -/
lemma exists_denominator {x : FractionRing (MvPolynomial (Fin n) R)} (hx : IsSumSq x) :
    ∃ b t : MvPolynomial (Fin n) R, b ≠ 0 ∧ IsSumSq t ∧
      algebraMap _ (FractionRing (MvPolynomial (Fin n) R)) b ^ 2 * x = algebraMap _ _ t := by
  induction hx with
  | zero => exact ⟨1, 0, one_ne_zero, .zero, by simp⟩
  | sq_add a _ ih =>
    obtain ⟨b, t, hb, ht, h⟩ := ih
    obtain ⟨c, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin n) R) a
    have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd
    have hd' : algebraMap _ (FractionRing (MvPolynomial (Fin n) R)) d ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hd0
    refine ⟨b * d, (b * c) * (b * c) + d * d * t, mul_ne_zero hb hd0,
      .sq_add _ (.mul (.mul_self d) ht), ?_⟩
    rw [map_add, map_mul _ (d * d) t, ← h]
    simp only [map_mul]
    field_simp

/-- In `R(X₁, …, X_n)` the element `-1` is no sum of squares: at a point where the denominator is not
`0` the values would give a contradiction in `R`. -/
lemma not_isSumSq_neg_one : ¬ IsSumSq (-1 : FractionRing (MvPolynomial (Fin n) R)) := by
  intro h
  obtain ⟨b, t, hb, ht, h⟩ := exists_denominator h
  have h' : - b ^ 2 = t := IsFractionRing.injective _ (FractionRing (MvPolynomial (Fin n) R)) (by
    rw [← h]; simp)
  obtain ⟨x, hx⟩ : ∃ x, MvPolynomial.eval x b ≠ 0 := by
    by_contra! h0
    exact hb (MvPolynomial.funext fun x => by rw [h0, map_zero])
  have h1 : 0 ≤ MvPolynomial.eval x t := eval_nonneg ht x
  rw [← h', map_neg, map_pow] at h1
  have : 0 < MvPolynomial.eval x b ^ 2 := by positivity
  linarith

/-- logic.real.seventeen.proof. Let `R` be real closed and let `f ∈ R[X₁, …, X_n]` satisfy `f(x) ≥ 0`
for all `x ∈ R^n`. Then `f` is a sum of squares in the field `R(X₁, …, X_n)`. -/
theorem seventeen (R : Type u) [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    (n : ℕ) (f : MvPolynomial (Fin n) R) (hf : ∀ x : Fin n → R, 0 ≤ MvPolynomial.eval x f) :
    IsSumSq (algebraMap _ (FractionRing (MvPolynomial (Fin n) R)) f) := by
  by_contra hs
  -- Step 1: an order of `K` with `f < 0`.
  obtain ⟨o, ho, -, hneg⟩ :=
    Orders.exists_order_neg (Orders.isCone_sumSq (not_isSumSq_neg_one (R := R) (n := n))) hs
  -- Step 2: the variables are a point in a real closure `S` of `K`.
  obtain ⟨S, _, _, _, _, hS⟩ := exists_realClosure (FractionRing (MvPolynomial (Fin n) R))
  have := hS.closed
  have hm : StrictMono (algebraMap (FractionRing (MvPolynomial (Fin n) R)) S) :=
    strictMono_of_le_iff_le fun x y => (hS.le_iff x y).symm
  let j : MvPolynomial (Fin n) R →+* S := (algebraMap (FractionRing (MvPolynomial (Fin n) R)) S).comp
    (algebraMap (MvPolynomial (Fin n) R) _)
  let _ : Algebra R S := (j.comp MvPolynomial.C).toAlgebra
  have hj : ∀ g, MvPolynomial.aeval (fun i => j (.X i)) g = j g := by
    intro g
    induction g using MvPolynomial.induction_on with
    | C a => simp [RingHom.algebraMap_toAlgebra]
    | add p q hp hq => rw [map_add, map_add, hp, hq]
    | mul_X p i hp => rw [map_mul, map_mul, hp, MvPolynomial.aeval_X]
  obtain ⟨x, -, hx⟩ := exists_point (S := S) [] [-f] (fun i => j (.X i)) (by simp) (by
    simp only [List.mem_singleton, forall_eq, hj, map_neg, neg_pos]
    exact (hm hneg).trans_eq (map_zero _))
  have := hx (-f) (by simp)
  rw [map_neg, neg_pos] at this
  exact (hf x).not_gt this

end Arche.Lessons.RealClosed.Seventeen
