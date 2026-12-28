import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevChemShapesOneFormOutOfThePlane1.Distance

open scoped RealInnerProductSpace
noncomputable section

abbrev Space := EuclideanSpace ℝ (Fin 3)
def middle (p : Fin 4 → Space) : Space := (1 / 4 : ℝ) • ∑ i, p i

private theorem tetra {p : Fin 4 → Space} {d : ℝ} (hd : 0 < d)
    (h : ∀ i j, i ≠ j → dist (p i) (p j) = d) :
    (∀ i, dist (middle p) (p i) = Real.sqrt (3 / 8) * d) ∧
    ∀ (x : Space) (r : ℝ), (∀ i, dist x (p i) = r) → x = middle p := by
  let v := fun i => p i - middle p
  have hz : ∑ i, v i = 0 := by
    dsimp [v]
    rw [Finset.sum_sub_distrib, Finset.sum_const]
    simp [middle, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  have eqn (i : Fin 4) : 4 * ‖v i‖ ^ 2 + (∑ j, ‖v j‖ ^ 2) = 3 * d ^ 2 := by
    have a (j : Fin 4) : ‖v i - v j‖ ^ 2 = d ^ 2 - if j = i then d ^ 2 else 0 := by
      by_cases e : j = i
      · simp [e]
      · simp [e, v, ← dist_eq_norm, h i j (Ne.symm e)]
    have b := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => a j)
    simp_rw [norm_sub_sq_real] at b
    simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← inner_sum, hz] at b
    linarith
  have equal (i : Fin 4) : ‖v i‖ ^ 2 = ‖v 0‖ ^ 2 := by linarith [eqn i, eqn 0]
  have e := eqn 0
  simp_rw [equal] at e
  simp at e
  have rad (i : Fin 4) : dist (middle p) (p i) = Real.sqrt (3 / 8) * d := by
    apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
    rw [dist_comm, dist_eq_norm, mul_pow, Real.sq_sqrt (by norm_num)]
    change ‖v i‖ ^ 2 = _
    linarith [equal i]
  refine ⟨rad, ?_⟩
  let w := fun i : Fin 3 => p i.succ - p 0
  have nw (i : Fin 3) : ‖w i‖ = d := by
    exact (dist_eq_norm ..).symm.trans (h _ _ (Fin.succ_ne_zero i))
  have gram (i j : Fin 3) : ⟪w i, w j⟫ = d ^ 2 / 2 + if i = j then d ^ 2 / 2 else 0 := by
    by_cases he : i = j
    · subst j
      rw [real_inner_self_eq_norm_sq, nw, ite_eq_left rfl]
      ring
    rw [ite_eq_right he]
    have a : ‖w i - w j‖ = d := by
      simp [w, ← dist_eq_norm, h _ _ (Fin.succ_injective 3 |>.ne he)]
    have b := norm_sub_sq_real (w i) (w j)
    rw [a, nw, nw] at b
    linarith
  have li : LinearIndependent ℝ w := by
    refine Fintype.linearIndependent_iff.mpr ?_
    intro g hg i
    have a (j : Fin 3) : (∑ k, g k) + g j = 0 := by
      have b := congrArg (fun u => ⟪u, w j⟫) hg
      simp [sum_inner, real_inner_smul_left, gram, mul_add, Finset.sum_add_distrib,
        mul_ite, ← Finset.sum_mul] at b
      apply (mul_eq_zero.mp (show ((∑ k, g k) + g j) * (d ^ 2 / 2) = 0 by
        rw [add_mul]; exact b)).resolve_right (by positivity)
    have b := a 0
    have c := a 1
    have e' := a 2
    fin_cases i <;> simp [Fin.sum_univ_succ] at b c e' ⊢ <;> linarith
  intro x r hx
  have orth (y : Space) (s : ℝ) (hy : ∀ i, dist y (p i) = s) (i : Fin 3) :
      2 * ⟪y, w i⟫ = ‖p i.succ‖ ^ 2 - ‖p 0‖ ^ 2 := by
    have a := congrArg (fun u : ℝ => u ^ 2) ((hy i.succ).trans (hy 0).symm)
    simp only [dist_eq_norm, norm_sub_sq_real] at a
    rw [show w i = p i.succ - p 0 from rfl, inner_sub_right]
    linarith
  have span := li.span_eq_top_of_card_eq_finrank (by simp [Space])
  have mem : x - middle p ∈ Submodule.span ℝ (Set.range w) := by rw [span]; trivial
  have aux (y : Space) (hy : y ∈ Submodule.span ℝ (Set.range w)) : ⟪x - middle p, y⟫ = 0 := by
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i,rfl⟩ := hz
      rw [inner_sub_left]
      linarith [orth x r hx i, orth _ _ rad i]
    | zero => simp
    | add a b _ _ ia ib => simp [inner_add_right, ia, ib]
    | smul a b _ ib => simp [real_inner_smul_right, ib]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (aux _ mem))

theorem certificate :
    (¬ ∃ (p : Fin 5 → Space) (d : ℝ), Function.Injective p ∧
      ∀ i j, i ≠ j → dist (p i) (p j) = d) ∧
    ∀ (p : Fin 4 → Space) (d : ℝ), 0 < d →
      (∀ i j, i ≠ j → dist (p i) (p j) = d) →
      (∀ i, dist (middle p) (p i) = Real.sqrt (3 / 8) * d) ∧
      ∀ (x : Space) (r : ℝ), (∀ i, dist x (p i) = r) → x = middle p := by
  refine ⟨?_, fun _ _ hd h => tetra hd h⟩
  rintro ⟨p,d,inj,h⟩
  have hd : 0 < d := (h 1 0 (by decide)) ▸ dist_pos.mpr (inj.ne (show (1 : Fin 5) ≠ 0 by decide))
  obtain ⟨rad,uni⟩ := tetra (p := fun i => p i.succ) hd
    (fun i j ne => h _ _ ((Fin.succ_injective 4).ne ne))
  have a := uni (p 0) d (fun i => h _ _ (Fin.succ_ne_zero i).symm)
  have b := rad 0
  rw [← a, h _ _ (Fin.succ_ne_zero _).symm] at b
  have c : Real.sqrt (3 / 8) < 1 := by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 / 8 by norm_num)]
  exact (mul_lt_of_lt_one_left hd c).ne b.symm

end
end Arche.Lessons.Astra.ClaimsDevChemShapesOneFormOutOfThePlane1.Distance
