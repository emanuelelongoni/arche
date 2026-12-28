import Mathlib
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevChemShapesTwoFormsGreenAndViolet1.Forms
open scoped RealInnerProductSpace
abbrev Space := EuclideanSpace ℝ (Fin 3)

-- A common distance would make the four vectors based at the
-- first point independent, by testing a relation against each.
private lemma five (p : Fin 5 → Space) (inj : Function.Injective p)
    (d : ℝ) (h : ∀ i j, i ≠ j → dist (p i) (p j) = d) : False := by
  have hd : 0 < d := (h 1 0 (by decide)) ▸ dist_pos.mpr (inj.ne (show (1 : Fin 5) ≠ 0 by decide))
  let w := fun i : Fin 4 => p i.succ - p 0
  have nw (i : Fin 4) : ‖w i‖ = d := by
    exact (dist_eq_norm ..).symm.trans (h _ _ (Fin.succ_ne_zero i))
  have gram (i j : Fin 4) : ⟪w i, w j⟫ = d ^ 2 / 2 + if i = j then d ^ 2 / 2 else 0 := by
    by_cases he : i = j
    · subst j
      rw [real_inner_self_eq_norm_sq, nw, ite_eq_left rfl]
      ring
    rw [ite_eq_right he]
    have a : ‖w i - w j‖ = d := by
      simp [w, ← dist_eq_norm, h _ _ (Fin.succ_injective 4 |>.ne he)]
    have b := norm_sub_sq_real (w i) (w j)
    rw [a, nw, nw] at b
    linarith
  have li : LinearIndependent ℝ w := by
    refine Fintype.linearIndependent_iff.mpr ?_
    intro g hg i
    have a (j : Fin 4) : (∑ k, g k) + g j = 0 := by
      have b := congrArg (fun u => ⟪u, w j⟫) hg
      simp [sum_inner, real_inner_smul_left, gram, mul_add, Finset.sum_add_distrib,
        mul_ite, ← Finset.sum_mul] at b
      apply (mul_eq_zero.mp (show ((∑ k, g k) + g j) * (d ^ 2 / 2) = 0 by
        rw [add_mul]; exact b)).resolve_right (by positivity)
    have b := a 0
    have c := a 1
    have e' := a 2
    have f := a 3
    fin_cases i <;> simp [Fin.sum_univ_succ] at b c e' f ⊢ <;> linarith
  have bound := li.fintype_card_le_finrank
  simp [Space] at bound

def same (S : Finset Space) (x y u v : S) :=
  ∃ F : Space → Space, Isometry F ∧ Set.MapsTo F (↑S) (↑S) ∧
    ((F x = u ∧ F y = v) ∨ (F x = v ∧ F y = u))

theorem certificate (S : Finset Space) (size : 5 ≤ S.card) :
    ∃ x y u v : S, x ≠ y ∧ u ≠ v ∧ dist x.val y.val ≠ dist u.val v.val ∧
      ¬ same S x y u v := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := Fin 5) (β := ↥S)
    (by simpa using size)
  let p := fun i => (f i).val
  have inj : Function.Injective p := Subtype.val_injective.comp f.injective
  have diff : ∃ i j, i ≠ j ∧ dist (p i) (p j) ≠ dist (p 0) (p 1) := by
    by_contra! no
    exact five p inj _ no
  obtain ⟨i,j,ne,h⟩ := diff
  refine ⟨f i,f j,f 0,f 1,f.injective.ne ne,f.injective.ne (by decide),h,?_⟩
  rintro ⟨F,hF,_,g⟩
  apply h
  rw [← hF.dist_eq]
  rcases g with ⟨a,b⟩|⟨a,b⟩
  · exact congrArg₂ dist a b
  · exact (congrArg₂ dist a b).trans (dist_comm _ _)
end Arche.Lessons.Astra.ClaimsDevChemShapesTwoFormsGreenAndViolet1.Forms
