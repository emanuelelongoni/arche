import Arche.Lessons.Rings.Euclid

namespace Arche.Rings.TwoVariableIdeal
open MvPolynomial Arche.Lessons.Rings.Euclid
noncomputable section

abbrev R := MvPolynomial (Fin 2) ℝ
def I : Ideal R := Ideal.span {X 0,X 1}

theorem omitVariable {p : R} {i j : Fin 2} (ne : i ≠ j) (h : p ∣ X j) :
    p.degreeOf i = 0 := by
  obtain ⟨q,hq⟩ := h
  have hn : p*q ≠ 0 := by rw [← hq]; exact X_ne_zero _
  have he := degreeOf_mul_eq (n:=i) (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)
  rw [←hq,degreeOf_X_of_ne ne] at he
  omega

theorem twoVariables : I ≠ ⊤ ∧ (¬∃ p : R, I=Ideal.span {p}) ∧ ¬ IsEuclideanDomain R := by
  have proper : I ≠ ⊤ := by
    have hk : I ≤ RingHom.ker (eval (fun _ : Fin 2 => (0:ℝ))) := by
      rw [I,Ideal.span_le]
      simp [Set.insert_subset_iff,RingHom.mem_ker]
    intro h
    have h1 := RingHom.mem_ker.mp (hk (show (1:R) ∈ I by rw [h]; trivial))
    simp at h1
  have no : ¬∃ p : R, I=Ideal.span {p} := by
    rintro ⟨p,hp⟩
    have hx : p ∣ X 0 := Ideal.mem_span_singleton.mp (hp ▸ (show (X 0:R) ∈ I from
      Ideal.subset_span (by simp)))
    have hy : p ∣ X 1 := Ideal.mem_span_singleton.mp (hp ▸ (show (X 1:R) ∈ I from
      Ideal.subset_span (by simp)))
    have empty : p.vars = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro i
      rw [mem_vars_iff_degreeOf_ne_zero,not_not]
      fin_cases i
      · exact omitVariable (by decide : (0:Fin 2) ≠ 1) hy
      · exact omitVariable (by decide : (1:Fin 2) ≠ 0) hx
    have e := vars_eq_empty_iff_eq_C.mp empty
    have hn : p.coeff 0 ≠ 0 := by
      intro z
      rw [z,map_zero] at e
      exact X_ne_zero _ (zero_dvd_iff.mp (e ▸ hx))
    have hu : IsUnit p := e.symm ▸ (isUnit_iff_ne_zero.mpr hn).map C
    exact proper (hp.trans (Ideal.span_singleton_eq_top.mpr hu))
  refine ⟨proper,no,fun he => ?_⟩
  obtain ⟨p,hp,_⟩ := (generator R).2 he I
  exact no ⟨p,hp⟩
end
end Arche.Rings.TwoVariableIdeal
