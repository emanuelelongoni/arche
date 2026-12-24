import Mathlib
open Finset
namespace Arche.Lessons.Incidence.Nikodym
open MvPolynomial
open scoped Classical
variable {F : Type*} [Field F] {n : ℕ}

abbrev Ind (n d : ℕ) := ↥((univ : Finset (Option (Fin n))).finsuppAntidiag d)
noncomputable def expn {d : ℕ} (a : Ind n d) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => a.val (some i))

lemma weight {d : ℕ} (a : Ind n d) :
    a.val none + (expn a).sum (fun _ e => e) = d := by
  rw [Finsupp.sum_fintype _ _ (by simp)]
  simpa [Fintype.sum_option, expn] using (mem_finsuppAntidiag.mp a.property).1

lemma distinct {d : ℕ} : Function.Injective (expn (n := n) (d := d)) := by
  intro a b h
  have ha := weight a
  rw [h] at ha
  apply Subtype.ext
  ext i
  cases i with
  | none => exact Nat.add_right_cancel (ha.trans (weight b).symm)
  | some i => exact DFunLike.congr_fun h i

lemma interpolate (E : Finset (Fin n → F)) (d : ℕ) (h : E.card < (n+d).choose n) :
    ∃ f : MvPolynomial (Fin n) F, f ≠ 0 ∧ f.totalDegree ≤ d ∧ ∀ x ∈ E, eval x f = 0 := by
  let v : Ind n d → E → F := fun a x => eval x.val (monomial (expn a) (1:F))
  have dep : ¬ LinearIndependent F v := by
    intro hi
    have hh := hi.fintype_card_le_finrank
    rw [Module.finrank_pi, Fintype.card_coe, Fintype.card_coe,
      card_finsuppAntidiag_nat_eq_choose, card_univ, Fintype.card_option, Fintype.card_fin,
      show n + 1 + d - 1 = n+d by omega, ← Nat.choose_symm_add] at hh
    omega
  rw [Fintype.linearIndependent_iff] at dep
  push Not at dep
  obtain ⟨c,hc,a,ha⟩ := dep
  refine ⟨∑ i, monomial (expn i) (c i), ?_, ?_, ?_⟩
  · intro he
    have he' := congrArg (fun p : MvPolynomial (Fin n) F => p.coeff (expn a)) he
    simp [coeff_monomial, distinct.eq_iff, ha] at he'
  · apply totalDegree_finsetSum_le
    intro i _
    exact (totalDegree_monomial_le _ _).trans ((Nat.le_add_left _ _).trans_eq (weight i))
  · intro x hx
    have e := congrFun hc ⟨x,hx⟩
    simpa [v, sum_apply, eval_monomial] using e

noncomputable def restrictLine (x v : Fin n → F) :=
  eval₂Hom Polynomial.C (fun i => Polynomial.C (x i) + Polynomial.C (v i) * Polynomial.X)

lemma lineEval (x v : Fin n → F) (t : F) (f : MvPolynomial (Fin n) F) :
    Polynomial.eval t (restrictLine x v f) = eval (fun i => x i + v i * t) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [restrictLine]
  | add p q hp hq => simp [hp,hq]
  | mul_X p i hp => simp [hp, show restrictLine x v (X i) =
      Polynomial.C (x i) + Polynomial.C (v i) * Polynomial.X by simp [restrictLine]]

lemma lineDegree (x v : Fin n → F) (f : MvPolynomial (Fin n) F) :
    (restrictLine x v f).natDegree ≤ f.totalDegree := by
  conv_lhs => rw [f.as_sum, map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i hi
  rw [restrictLine, eval₂Hom_monomial]
  apply le_trans Polynomial.natDegree_mul_le
  rw [Polynomial.natDegree_C, zero_add]
  apply le_trans (Polynomial.natDegree_prod_le _ _)
  apply le_trans _ (le_totalDegree hi)
  apply sum_le_sum
  intro j _
  rw [Polynomial.natDegree_pow]
  have h : (Polynomial.C (x j) + Polynomial.C (v j) * Polynomial.X).natDegree ≤ 1 := by
    exact Polynomial.natDegree_add_le_of_degree_le (by simp) (Polynomial.natDegree_mul_le.trans (by simp))
  simpa using Nat.mul_le_mul_left (i j) h

/-- comb.incidence.nikodym.proof. Restrict a low-degree interpolant to punctured lines. -/
theorem nikodym [Fintype F] (_hn : 1 ≤ n) (E : Finset (Fin n → F))
    (lines : ∀ x : Fin n → F, ∃ v : Fin n → F, v ≠ 0 ∧
      ∀ t : F, t ≠ 0 → (fun i => x i + v i * t) ∈ E) :
    (Fintype.card F + n - 2).choose n ≤ E.card := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  by_contra! h
  rw [show Fintype.card F + n - 2 = n + (Fintype.card F - 2) by omega] at h
  obtain ⟨f,hf,hd,hE⟩ := interpolate E _ h
  have hall (x : Fin n → F) : eval x f = 0 := by
    obtain ⟨v,_,hv⟩ := lines x
    have zero : restrictLine x v f = 0 := by
      apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
        (f := fun t : Fˣ => t.val) Units.val_injective
      · intro t
        rw [lineEval]
        exact hE _ (hv _ t.ne_zero)
      · rw [Fintype.card_units]
        have := lineDegree x v f
        omega
    simpa [zero] using (lineEval x v 0 f).symm
  have hz := schwartz_zippel_totalDegree hf univ
  simp [hall] at hz
  have pos : (0 : ℚ≥0) < Fintype.card F := by positivity
  rw [le_div_iff₀ pos, one_mul] at hz
  have : Fintype.card F ≤ f.totalDegree := by exact_mod_cast hz
  omega
end Arche.Lessons.Incidence.Nikodym
