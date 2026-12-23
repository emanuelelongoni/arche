import Mathlib

namespace Arche.Lessons.CountingAlgebra.FewZeros
open Fin Finset Fintype MvPolynomial
variable {F : Type*} [Field F] [DecidableEq F]

local notation "G(" n "," S ")" => piFinset (fun _ : Fin n => S)

private lemma count (S : Finset F) {n : ℕ} (p : MvPolynomial (Fin n) F) (hp : p ≠ 0) :
    #{x ∈ G(n,S) | eval x p = 0} * #S ≤ p.totalDegree * #S ^ n := by
  induction n with
  | zero =>
    rw [p.eq_C_of_isEmpty] at *
    simp [C_ne_zero.mp hp]
  | succ n ih =>
    let P := finSuccEquiv F n p
    let k := P.natDegree
    let g := P.leadingCoeff
    have hg : g ≠ 0 := by simp [g, P, hp]
    have deg : g.totalDegree + k ≤ p.totalDegree :=
      totalDegree_coeff_finSuccEquiv_add_le p k hg
    have bad := ih g hg
    have fibre (x : Fin n → F) :
        #{u ∈ S | eval (Fin.cons u x) p = 0} ≤
          (if eval x g = 0 then #S else 0) + k := by
      split
      · exact (card_filter_le ..).trans (Nat.le_add_right ..)
      next hn =>
        let Q := P.map (eval x)
        have hQ : Q ≠ 0 := by
          intro h
          apply hn
          change eval x (P.coeff k) = 0
          rw [← Polynomial.coeff_map, show P.map (eval x) = 0 from h, Polynomial.coeff_zero]
        calc
          _ ≤ #Q.roots.toFinset := by
            gcongr
            simp +contextual [subset_iff, eval_eq_eval_mv_eval', Q, hQ, P]
          _ ≤ Q.natDegree := Q.roots.toFinset_card_le.trans Q.card_roots'
          _ ≤ 0 + k := by rw [zero_add]; exact Polynomial.natDegree_map_le
    have combined : #{x ∈ G(n+1,S) | eval x p = 0} ≤
        #{x ∈ G(n,S) | eval x g = 0} * #S + #S ^ n * k := by
      let T : Fin (n+1) → Finset F := fun _ => S
      calc
        _ = #((G(n,S)).biUnion fun x => image (fun u => (u,x))
            {u ∈ S | eval (Fin.cons u x) p = 0}) := by
          have h := filter_piFinset_eq_map_consEquiv T (fun _ => True)
          simp only [filter_true] at h
          change #({x ∈ piFinset T | eval x p = 0}) = _
          rw [h, filter_map, card_map, product_eq_biUnion_right, filter_biUnion]
          simp [filter_image]
          rfl
        _ ≤ _ := card_biUnion_le
        _ ≤ ∑ x ∈ G(n,S), ((if eval x g = 0 then #S else 0) + k) :=
          sum_le_sum fun x _ => card_image_le.trans (fibre x)
        _ = _ := by rw [sum_add_distrib, ← sum_filter]; simp
    apply (Nat.mul_le_mul_right #S combined).trans
    apply le_trans _ (Nat.mul_le_mul_right _ deg)
    rw [pow_succ]
    nlinarith [Nat.mul_le_mul_right #S bad]

/-- comb.algebraic.few-zeros.proof. Count bad fibres and roots on the remaining fibres. -/
theorem few {n : ℕ} (hn : 1 ≤ n) (S : Finset F) (hs : S.Nonempty)
    (p : MvPolynomial (Fin n) F) (hp : p ≠ 0) :
    #{x ∈ G(n,S) | eval x p = 0} ≤ p.totalDegree * #S ^ (n-1) := by
  apply Nat.le_of_mul_le_mul_right _ (card_pos.mpr hs)
  rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hn]
  exact count S p hp

end Arche.Lessons.CountingAlgebra.FewZeros
