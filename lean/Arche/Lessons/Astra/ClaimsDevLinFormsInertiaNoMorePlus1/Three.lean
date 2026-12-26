import Mathlib
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevLinFormsInertiaNoMorePlus1.Three

open Matrix
open scoped RealInnerProductSpace
abbrev E := EuclideanSpace ℝ (Fin 3)

theorem certificate (c : ℝ) :
    (∃ v : Fin 3 → E, LinearIndependent ℝ v ∧ (∀ i, ‖v i‖ = 1) ∧
      ∀ i j, i ≠ j → ⟪v i, v j⟫ = c) ↔ -1/2 < c ∧ c < 1 := by
  let G : Matrix (Fin 3) (Fin 3) ℝ := !![1,c,c;c,1,c;c,c,1]
  have entry (i j : Fin 3) : G i j = if i = j then 1 else c := by
    fin_cases i <;> fin_cases j <;> simp [G]
  constructor
  · rintro ⟨v, hv, hu, hp⟩
    have he : gram ℝ v = G := by
      ext i j
      rw [gram_apply, entry]
      split
      · subst j; simp [real_inner_self_eq_norm_sq, hu]
      · exact hp _ _ (by assumption)
    have h : G.PosDef := he ▸ posDef_gram_of_linearIndependent hv
    have a := h.dotProduct_mulVec_pos (x := ![1,1,1]) (by intro z; simpa using congrFun z 0)
    have b := h.dotProduct_mulVec_pos (x := ![1,-1,0]) (by intro z; simpa using congrFun z 0)
    norm_num [G, dotProduct, mulVec, Fin.sum_univ_succ] at a b
    constructor <;> linarith
  · rintro ⟨hl,hr⟩
    let u := Real.sqrt (1-c)
    let w := Real.sqrt (1+2*c)
    let a := (w+2*u)/3
    let b := (w-u)/3
    have hu : u^2 = 1-c := Real.sq_sqrt (by linarith)
    have hw : w^2 = 1+2*c := Real.sq_sqrt (by linarith)
    have ha : a^2+2*b^2 = 1 := by unfold a b; nlinarith
    have hb : 2*a*b+b^2 = c := by unfold a b; nlinarith
    let v : Fin 3 → E := fun i => WithLp.toLp 2 (fun j => if i = j then a else b)
    have he : gram ℝ v = G := by
      ext i j
      rw [gram_apply, EuclideanSpace.inner_eq_star_dotProduct]
      fin_cases i <;> fin_cases j <;>
        simp [G,v,dotProduct,Fin.sum_univ_succ] <;> nlinarith
    refine ⟨v, linearIndependent_of_det_gram_ne_zero ?_, ?_, ?_⟩
    · rw [he]
      have d : G.det = (1-c)^2*(1+2*c) := by
        simp [G,det_fin_three]; ring
      rw [d]
      exact ne_of_gt (mul_pos (pow_pos (by linarith) _) (by linarith))
    · intro i
      have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M i i) he
      simp [gram_apply, entry, real_inner_self_eq_norm_sq] at h
      nlinarith [norm_nonneg (v i)]
    · intro i j hij
      rw [← gram_apply ℝ v, he, entry, if_neg hij]

end Arche.Lessons.Astra.ClaimsDevLinFormsInertiaNoMorePlus1.Three
