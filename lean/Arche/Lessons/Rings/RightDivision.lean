import Mathlib

namespace Arche.RightDivision
open Polynomial
variable {R : Type*} [Ring R]

def Good (f g q r : R[X]) := f = q*g+r ∧ r.degree < g.degree

theorem lower (f g : R[X]) (hf : f ≠ 0) (hg : g.Monic) (le : g.degree ≤ f.degree) :
    (f - (C f.leadingCoeff * X^(f.natDegree-g.natDegree))*g).degree < f.degree := by
  have hn := hg.ne_zero_of_polynomial_ne hf
  have hl := mt leadingCoeff_eq_zero.mp hf
  apply degree_sub_lt_left _ hf
  · rw [leadingCoeff_mul_monic hg, leadingCoeff_mul_X_pow, leadingCoeff_C]
  · rw [hg.degree_mul,degree_C_mul_X_pow _ hl,degree_eq_natDegree hn,degree_eq_natDegree hf,
      ← Nat.cast_add,Nat.sub_add_cancel (natDegree_le_natDegree le)]

theorem divideMonic [Nontrivial R] (f : R[X]) {g : R[X]} (hg : g.Monic) :
    ∃ q r, Good f g q r := by
  by_cases lt : f.degree < g.degree
  · exact ⟨0,f,by simp,lt⟩
  have hf : f ≠ 0 := by
    rintro rfl
    exact lt (by rw [degree_zero]; exact bot_lt_iff_ne_bot.mpr (mt degree_eq_bot.mp hg.ne_zero))
  let t := C f.leadingCoeff * X^(f.natDegree-g.natDegree)
  have decrease : (f-t*g).degree < f.degree := lower f g hf hg (le_of_not_gt lt)
  obtain ⟨q,r,e,hr⟩ := divideMonic (f-t*g) hg
  exact ⟨q+t,r,by rw [add_mul]; exact (sub_eq_iff_eq_add.mp e).trans (by abel),hr⟩
termination_by f.degree

theorem unique {f g q r s t : R[X]} (hg : IsUnit g.leadingCoeff)
    (h : Good f g q r) (k : Good f g s t) : q = s ∧ r = t := by
  have e : (q-s)*g = t-r := by
    rw [sub_mul]
    exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm t]; exact h.1.symm.trans k.1)
  have eq : q = s := by
    by_contra n
    have nz : q-s ≠ 0 := sub_ne_zero.mpr n
    have hn : (q-s).leadingCoeff * g.leadingCoeff ≠ 0 := by
      intro z
      exact nz (leadingCoeff_eq_zero.mp (hg.mul_right_cancel (by rw [z,zero_mul])))
    have low := lt_of_le_of_lt (degree_sub_le t r) (max_lt k.2 h.2)
    rw [← e,degree_mul' hn,degree_eq_natDegree nz] at low
    exact low.not_ge (le_add_of_nonneg_left (Nat.cast_nonneg _))
  exact ⟨eq,add_left_cancel (show q*g+r = q*g+t by rw [← h.1,eq]; exact k.1)⟩

theorem division (f g : R[X]) (hn : g ≠ 0) (hg : IsUnit g.leadingCoeff) :
    ∃ q r, Good f g q r ∧ ∀ s t, Good f g s t → q = s ∧ r = t := by
  have : Nontrivial R := by
    by_contra! h
    exact hn (Subsingleton.elim _ _)
  obtain ⟨u,hu⟩ := hg
  have he : (↑(u⁻¹) : R)*g.leadingCoeff = 1 := by rw [← hu]; simp
  have hm : Monic (C (↑(u⁻¹) : R)*g) := by
    rw [Monic,leadingCoeff_C_mul_of_isUnit (u⁻¹).isUnit,he]
  obtain ⟨q,r,h,hr⟩ := divideMonic f hm
  rw [degree_C_mul_of_isUnit (u⁻¹).isUnit] at hr
  rw [← mul_assoc] at h
  have good : Good f g (q*C (↑(u⁻¹) : R)) r := ⟨h,hr⟩
  exact ⟨_,_,good,fun _ _ => unique ⟨u,hu⟩ good⟩

theorem vanishes (q : R[X]) (a : R) : (q*(X-C a)).eval a = 0 := by
  rw [mul_sub,eval_sub,eval_mul_X,eval_mul_C_of_commute (Commute.refl a),sub_self]

theorem remainder (f : R[X]) (a : R) :
    ∃ q : R[X], f = q*(X-C a) + C (f.eval a) ∧
      ∀ t : R[X], ∀ b : R, f = t*(X-C a)+C b → q = t ∧ b = f.eval a := by
  nontriviality R
  have hm := monic_X_sub_C a
  obtain ⟨q,r,⟨eq,lt⟩,uniq⟩ := division f _ hm.ne_zero (by rw [hm.leadingCoeff]; exact isUnit_one)
  rw [degree_X_sub_C] at lt
  have eqr : r = C (r.coeff 0) := by
    apply degree_le_zero_iff.mp
    by_cases h : r = 0
    · simp [h]
    rw [degree_eq_natDegree h] at lt ⊢
    exact_mod_cast Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (by exact_mod_cast lt)) |>.le
  rw [eqr] at eq
  have ev : f.eval a = r.coeff 0 := by rw [eq,eval_add,vanishes,eval_C,zero_add]
  refine ⟨q,by rw [ev]; exact eq,fun t b e => ?_⟩
  refine ⟨(uniq t (C b) ⟨e,?_⟩).1,by rw [e,eval_add,vanishes,eval_C,zero_add]⟩
  rw [degree_X_sub_C]
  exact lt_of_le_of_lt degree_C_le zero_lt_one

theorem factor (f : R[X]) (a : R) :
    f.eval a = 0 ↔ ∃ q, f = q*(X-C a) := by
  constructor
  · intro h
    obtain ⟨q,e,_⟩ := remainder f a
    exact ⟨q,by simpa only [h,map_zero,add_zero] using e⟩
  · rintro ⟨q,rfl⟩
    exact vanishes q a

theorem divideX (f : R[X]) : ∃ q : R[X], f = q*X + C (f.coeff 0) := by
  obtain ⟨q,e,_⟩ := remainder f 0
  exact ⟨q,by simpa only [coeff_zero_eq_eval_zero,map_zero,sub_zero] using e⟩

theorem linear (f : R[X]) (a : R) :
    (∃ q : R[X], f = q*(X-C a) + C (f.eval a) ∧
      ∀ t : R[X], ∀ b : R, f = t*(X-C a)+C b → q = t ∧ b = f.eval a) ∧
    (f.eval a = 0 ↔ ∃ q, f = q*(X-C a)) ∧
    (∃ q : R[X], f = q*X + C (f.coeff 0)) :=
  ⟨remainder f a,factor f a,divideX f⟩

end Arche.RightDivision
