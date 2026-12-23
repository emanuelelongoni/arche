import Mathlib
import Arche.Lessons.Modular.PowerSums

namespace Arche.Lessons.Modular.ReducedPolynomials
open Finset MvPolynomial PowerSums
open scoped Classical
variable {F : Type*} [Field F] [Fintype F] {n : ℕ}

lemma shorten (K : Type*) [Field K] [Fintype K] (k : ℕ) :
    ∃ r ≤ k, r < Fintype.card K ∧ ∀ x : K, x^r = x^k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases h : k < Fintype.card K
    · exact ⟨k, le_rfl, h, fun _ => rfl⟩
    have := positiveExponent K
    obtain ⟨r, hr, hq, he⟩ := ih (k - (Fintype.card K - 1)) (by omega)
    refine ⟨r, by omega, hq, fun x => ?_⟩
    rw [he, show k - (Fintype.card K - 1) = k - Fintype.card K + 1 by omega,
      pow_succ]
    conv => lhs; rhs; rw [← FiniteField.pow_card x]
    rw [← pow_add, Nat.sub_add_cancel (by omega)]

lemma reducePoly (P : MvPolynomial (Fin n) F) :
    ∃ R : MvPolynomial (Fin n) F, (∀ i, R.degreeOf i < Fintype.card F) ∧
      R.totalDegree ≤ P.totalDegree ∧ ∀ x, eval x R = eval x P := by
  choose r hr hq he using shorten F
  let d (m : Fin n →₀ ℕ) := m.mapRange r (Nat.eq_zero_of_le_zero (hr 0))
  let term (m : Fin n →₀ ℕ) := monomial (d m) (P.coeff m)
  refine ⟨∑ m ∈ P.support, term m, ?_, ?_, ?_⟩
  · intro i
    apply lt_of_le_of_lt (degreeOf_sum_le _ _ _)
    apply lt_of_le_of_lt _ (Nat.sub_lt Fintype.card_pos (by decide : 0 < 1))
    apply Finset.sup_le
    intro m hm
    unfold term
    rw [degreeOf_monomial_eq _ _ (mem_support_iff.mp hm)]
    exact Nat.le_sub_one_of_lt (hq _)
  · apply totalDegree_finsetSum_le
    intro m hm
    apply (totalDegree_monomial_le _ _).trans
    apply le_trans _ (le_totalDegree hm)
    rw [Finsupp.sum_fintype _ _ (by simp), Finsupp.sum_fintype _ _ (by simp)]
    exact sum_le_sum fun i _ => hr _
  · intro x
    conv => rhs; rw [P.as_sum]
    rw [map_sum, map_sum]
    apply sum_congr rfl
    intro m _
    unfold term
    rw [eval_monomial, eval_monomial, Finsupp.prod_fintype _ _ (by simp),
      Finsupp.prod_fintype _ _ (by simp)]
    exact congrArg (_ * ·) (prod_congr rfl fun i _ => he _ _)

lemma uniqueness (P : MvPolynomial (Fin n) F)
    (hr : ∀ i, P.degreeOf i < Fintype.card F) (hz : ∀ x, eval x P = 0) : P = 0 := by
  induction n with
  | zero =>
    rw [P.eq_C_of_isEmpty]
    have h := hz 0
    rw [P.eq_C_of_isEmpty, eval_C] at h
    rw [h, map_zero]
  | succ n ih =>
    let Q := finSuccEquiv F n P
    have special (y : Fin n → F) : Q.map (eval y) = 0 := by
      apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ Function.injective_id
      · intro t
        change Polynomial.eval (t : F) _ = 0
        have h := eval_polynomial_eval_finSuccEquiv (x := y) P (C t)
        rw [← Polynomial.eval_map_apply, eval_C, hz] at h
        exact h
      · apply lt_of_le_of_lt Polynomial.natDegree_map_le
        rw [natDegree_finSuccEquiv]
        exact hr 0
    apply (finSuccEquiv F n).injective
    rw [map_zero]
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro k
    rw [Polynomial.coeff_zero]
    apply ih
    · exact fun i => (degreeOf_coeff_finSuccEquiv P i k).trans_lt (hr _)
    · intro y
      simpa only [Polynomial.coeff_map, Polynomial.coeff_zero] using
        congrArg (fun p : Polynomial F => p.coeff k) (special y)

lemma deltaDegree (s : Finset (Fin n)) :
    (∏ i ∈ s, (1 - (X i : MvPolynomial (Fin n) F) ^ (Fintype.card F - 1))).totalDegree =
      s.card * (Fintype.card F - 1) := by
  let g (i : Fin n) := 1 - (X i : MvPolynomial (Fin n) F) ^ (Fintype.card F - 1)
  have hn (t : Finset (Fin n)) : ∏ i ∈ t, g i ≠ 0 := by
    intro h
    have he := congrArg (eval (0 : Fin n → F)) h
    simp [g, zero_pow (positiveExponent F).ne'] at he
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hd : (g i).totalDegree = Fintype.card F - 1 := by
      unfold g
      rw [sub_eq_add_neg, totalDegree_add_eq_right_of_totalDegree_lt (by
        rw [totalDegree_one, totalDegree_neg, totalDegree_X_pow]; exact positiveExponent F),
        totalDegree_neg, totalDegree_X_pow]
    rw [prod_insert hi, totalDegree_mul_of_isDomain (show g i ≠ 0 by simpa using hn {i})
      (hn s), ih, card_insert_of_notMem hi, Nat.succ_mul, add_comm]
    rw [show (1 - (X i : MvPolynomial (Fin n) F) ^ (Fintype.card F - 1)).totalDegree = _ from hd]

/-- nt.modular.chevalley-warning.proof-reduced-polynomials -/
theorem reducedChevalley {ι : Type*} [Fintype ι] (f : ι → MvPolynomial (Fin n) F)
    (h : ∑ i, (f i).totalDegree < n) (hz : ∀ i, eval 0 (f i) = 0) :
    ∃ x : Fin n → F, x ≠ 0 ∧ ∀ i, eval x (f i) = 0 := by
  by_contra hn
  let D := detector (fun i : Fin n => (X i : MvPolynomial (Fin n) F))
  have same (x : Fin n → F) : eval x (detector f) = eval x D := by
    unfold D
    rw [detect, detect]
    have iff : (∀ i, eval x (f i) = 0) ↔ ∀ i, eval x (X i) = 0 := by
      simp only [eval_X]
      change _ ↔ ∀ i, x i = (0 : Fin n → F) i
      constructor
      · exact fun hx => fun i => congrFun (show x = 0 from
          Classical.byContradiction fun ne => hn ⟨x, ne, hx⟩) i
      · intro hx; rw [show x = 0 from funext hx]; exact hz
    split <;> split <;> first | rfl | tauto
  obtain ⟨R, hr, hd, he⟩ := reducePoly (detector f)
  have redD (i : Fin n) : D.degreeOf i < Fintype.card F := by
    apply lt_of_le_of_lt (degreeOf_prod_le _ _ _)
    apply lt_of_le_of_lt _ (Nat.sub_lt Fintype.card_pos (by decide : 0 < 1))
    apply le_trans _ (sum_ite_eq' univ i (fun _ => Fintype.card F - 1) |>.trans
      (ite_eq_left (mem_univ i))).le
    apply sum_le_sum
    intro j _
    apply (degreeOf_sub_le _ _ _).trans
    by_cases hij : i = j
    · subst j; simp
    · simp [degreeOf_X_pow_of_ne _ hij]
  have eq : R = D := sub_eq_zero.mp (uniqueness (R - D)
    (fun i => (degreeOf_sub_le _ _ _).trans_lt (max_lt (hr i) (redD i)))
    (fun x => by rw [map_sub, he, same, sub_self]))
  have lt := hd.trans_lt (bound f (by simpa using h))
  rw [eq] at lt
  exact lt.ne (deltaDegree univ |>.trans (by rw [card_univ]))

end Arche.Lessons.Modular.ReducedPolynomials
