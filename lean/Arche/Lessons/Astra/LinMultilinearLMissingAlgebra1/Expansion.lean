import Arche.Lessons.Symmetric.MurnaghanNakayama
import Arche.Lessons.Astra.LinMultilinearLMissingAlgebra1.Alternant
import Arche.Lessons.Astra.LinMultilinearLMissingAlgebra1.Sorting
import Arche.Lessons.Astra.LinMultilinearLMissingAlgebra1.Degree
import Mathlib
namespace Arche.Lessons.Astra.LinMultilinearLMissingAlgebra1.Expansion
open Arche.Lessons.Symmetric.MurnaghanNakayama Arche.Lessons.Symmetric.RimHooks
open Arche.Lessons.Symmetric.Submodule Arche.Lessons.Symmetric.Shared
open Arche.Lessons.Symmetric.Cauchy Arche.Lessons.Symmetric.Frobenius
open Arche.Lessons.Symmetric.CycleSums
open Arche.Lessons.TableauxAndPaths.Tableaux (Shape)
open Arche.Lessons.TableauxAndPaths.SchurDefinition
open Finset Equiv MvPolynomial
open scoped Classical
noncomputable section

variable (K : Type) [Field K] [CharZero K] {n m : ℕ}

abbrev Good (n m : ℕ) := {a : Shape n // a.val.rowLens.length ≤ m}
abbrev Idx (n m : ℕ) := Good n m × Perm (Fin m)

def index (z : Idx n m) : Fin m → ℕ := level m z.1.val.val.rowLen ∘ z.2
def expn (z : Idx n m) := Finsupp.equivFunOnFinite.symm (index z)

lemma small (a : Good n m) : ∀ i, m ≤ i → a.val.val.rowLen i = 0 := by
  intro i h
  by_contra! hne
  have hi := YoungDiagram.mem_iff_lt_colLen.mp
    (YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hne))
  exact (not_lt.mpr (a.property.trans h)) (by rwa [YoungDiagram.length_rowLens])

lemma term (p : G n) (z : Idx n m) :
    monomial (expn z) (bracket K m p (index z)) =
    C ((srep K z.1.val).character p) *
    (((Perm.sign z.2 : ℤ) : MvPolynomial (Fin m) K) *
    ∏ i, X i ^ level m z.1.val.val.rowLen (z.2 i)) := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), index, bracket_perm,
    ← char_bracket _ _ (small z.1), mul_comm (((Perm.sign z.2 : ℤ) : K)), map_mul,
    map_intCast, mul_assoc]
  rfl

lemma expand (p : G n) (m : ℕ) :
    body K m p = ∑ z : Idx n m, monomial (expn z) (bracket K m p (index z)) := by
  ext e
  rw [coeff_sum]
  have exactCoef (z : Idx n m) (h : e = expn z) :
      bracket K m p (index z) = (body K m p).coeff e := by rw [h]; rfl
  simp_rw [coeff_monomial]
  by_cases h : (body K m p).coeff e = 0
  · rw [h]
    symm
    apply sum_eq_zero
    intro z _
    split
    · next hz => exact (exactCoef z hz).trans h
    · rfl
  have nz : bracket K m p e ≠ 0 := by
    unfold bracket
    rwa [show Finsupp.equivFunOnFinite.symm (⇑e) = e from Finsupp.ext fun _ => rfl]
  have inj : Function.Injective e := by
    intro i j he
    exact by_contra fun ne => nz (bracket_zero K p e ne he)
  obtain ⟨z,hz,hu⟩ := Sorting.sorted e inj (Degree.degree K p e nz)
  have he : e = expn z := Finsupp.ext (congrFun hz)
  rw [sum_eq_single_of_mem z (mem_univ _) _, ite_eq_left he, exactCoef z he]
  intro y _ hy
  exact ite_eq_right (fun eq => hy (hu y (congrArg DFunLike.coe eq)))

lemma polys (hm : 1 ≤ m) (p : G n) :
    sums K m p = ∑ a : Shape n, schur K a.val m * C ((srep K a).character p) := by
  have nz : diff (fun i : Fin m => (X i : MvPolynomial (Fin m) K)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ => prod_ne_zero_iff.mpr fun j hj =>
      sub_ne_zero.mpr (X_injective.ne (mem_Ioi.mp hj).ne)
  apply mul_left_cancel₀ nz
  rw [← body, expand, Fintype.sum_prod_type,
    ← Fintype.sum_subtype_add_sum_subtype (fun a : Shape n => a.val.rowLens.length ≤ m)]
  have zero : ∑ a : {a : Shape n // ¬ a.val.rowLens.length ≤ m},
      schur K a.val.val m * C ((srep K a.val).character p) = 0 := by
    apply sum_eq_zero
    intro a _
    have : IsEmpty (Tableau a.val.val m) :=
      not_nonempty_iff.mp (fun h => a.property ((Sorting.one a.val).mp h))
    simp [schur]
  rw [zero,add_zero,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  simp_rw [term]
  rw [← mul_assoc, diff, ← Alternant.certificate K m hm _ a.property, ← Matrix.det_transpose,
    Matrix.det_apply',sum_mul]
  refine sum_congr rfl fun w _ => ?_
  rw [mul_comm]
  rfl

theorem evaluated (hm : 1 ≤ m) (x : Fin m → K) (p : G n) :
    prodCycles p (fun r => ∑ i, x i ^ r) =
      ∑ a : Shape n, eval x (schur K a.val m) * (srep K a).character p := by
  have eq := congrArg (eval x) (polys K hm p)
  simpa only [sums, prod_hom, map_sum, map_pow, eval_X, map_mul, eval_C] using eq

theorem compare (u v : Shape n → K)
    (h : ∀ p : G n, ∑ a, u a * (srep K a).character p = ∑ a, v a * (srep K a).character p) :
    u = v := by
  funext a
  let c : Shape n → K := fun b => if b = a then 1 else 0
  have eq := pr_sum K u c
  simp_rw [h] at eq
  rw [pr_sum] at eq
  simpa [c,eq_comm] using eq.symm

end
end Arche.Lessons.Astra.LinMultilinearLMissingAlgebra1.Expansion
