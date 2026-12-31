import Mathlib

noncomputable section
namespace Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids2.Independence
open MvPolynomial
abbrev Form := MvPolynomial (Fin 2) ℂ

lemma factor (P : Form) :
    X 1 ∣ P - aeval ![X 0, (0 : Form)] P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q h k => rw [map_add,add_sub_add_comm]; exact dvd_add h k
  | mul_X P i h =>
    fin_cases i
    · simp only [map_mul,aeval_X,Fin.zero_eta,Matrix.cons_val_zero,← sub_mul]
      exact dvd_mul_of_dvd_left h _
    · simp

lemma subst (P B C : Form) (v : Fin 2 → ℂ) :
    eval v (aeval ![B,C] P) = eval ![eval v B,eval v C] P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q h k => simp only [map_add,h,k]
  | mul_X P i h => fin_cases i <;> simp [h]

/-- Separate homogeneous degrees by scaling along a zero of C where B
is nonzero. The part free of C vanishes, so we can cancel C and repeat. -/
lemma independent {B C : Form} {b c : ℕ} (hb : B.IsHomogeneous b)
    (hc : C.IsHomogeneous c) (pos : 0 < b) (nz : C ≠ 0)
    (sep : ∃ v : Fin 2 → ℂ, eval v B ≠ 0 ∧ eval v C = 0) :
    Function.Injective (aeval ![B,C] : Form →ₐ[ℂ] Form) := by
  obtain ⟨v,hv,zv⟩ := sep
  have h (P : Form) (e : aeval ![B,C] P = 0) : P = 0 := by
    induction P using WellFounded.induction (measure (fun p : Form => p.totalDegree)).wf with
    | h P ih =>
      have free : aeval ![X 0,(0 : Form)] P = 0 := by
        apply MvPolynomial.funext
        intro x
        obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (x 0 / eval v B) pos
        have step := congrArg (eval (t • v)) e
        rw [subst,hb.eval_smul,hc.eval_smul,zv,ht,div_mul_cancel₀ _ hv,mul_zero,map_zero] at step
        rw [subst,eval_X,map_zero]
        exact step
      have d := factor P
      rw [free,sub_zero] at d
      obtain ⟨Q,rfl⟩ := d
      by_cases q : Q = 0
      · rw [q,mul_zero]
      rw [map_mul,aeval_X,show ![B,C] (1:Fin 2) = C from rfl] at e
      have lt : Q.totalDegree < (X 1 * Q).totalDegree := by
        rw [totalDegree_mul_of_isDomain (X_ne_zero _) q,totalDegree_X]
        omega
      exact (q (ih Q lt ((mul_eq_zero.mp e).resolve_left nz))).elim
  intro P Q e
  exact sub_eq_zero.mp (h (P-Q) (by rw [map_sub,e,sub_self]))

end Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids2.Independence
