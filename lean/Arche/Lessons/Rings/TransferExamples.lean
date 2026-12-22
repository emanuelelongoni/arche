import Mathlib
import Arche.Lessons.Rings.GaussTransfer

namespace Arche.TransferExamples
open Polynomial

private theorem two : ¬ IsUnit (C (2 : ℤ)) := by
  rw [isUnit_C, Int.isUnit_iff]
  decide

private theorem proper {R : Type*} [CommRing R] [IsDomain R]
    {p q r : R[X]} (e : p = q * r) (h : ¬ IsUnit q) (k : ¬ IsUnit r) :
    ¬ IsUnit p ∧ ¬ Irreducible p := by
  constructor
  · rw [e]
    exact fun u => h (isUnit_of_mul_isUnit_left u)
  · exact fun i => (i.isUnit_or_isUnit e).elim h k

theorem line :
    (C 2 * X + C 4 : ℤ[X]) = C 2 * (X + C 2) ∧
    ¬ IsUnit (C (2 : ℤ)) ∧ ¬ IsUnit (X + C 2 : ℤ[X]) ∧
    ¬ IsUnit (C 2 * X + C 4 : ℤ[X]) ∧ ¬ Irreducible (C 2 * X + C 4 : ℤ[X]) ∧
    IsUnit (C (2 : ℚ)) ∧ Irreducible (C 2 * X + C 4 : ℚ[X]) := by
  have e : (C 2 * X + C 4 : ℤ[X]) = C 2 * (X + C 2) := by
    rw [mul_add, ← map_mul]
    norm_num
  have h : ¬ IsUnit (X + C 2 : ℤ[X]) :=
    not_isUnit_of_natDegree_pos _ (by rw [natDegree_X_add_C]; decide)
  obtain ⟨u,i⟩ := proper e two h
  refine ⟨e, two, h, u, i, ?_, irreducible_of_degree_eq_one ?_⟩
  · rw [isUnit_C, isUnit_iff_ne_zero]
    norm_num
  · compute_degree!

theorem quadratic :
    (C 4 * X^2 + C 2 : ℤ[X]) = C 2 * (C 2 * X^2 + 1) ∧
    ¬ IsUnit (C (2 : ℤ)) ∧ ¬ IsUnit (C 2 * X^2 + 1 : ℤ[X]) ∧
    ¬ IsUnit (C 4 * X^2 + C 2 : ℤ[X]) ∧ ¬ Irreducible (C 4 * X^2 + C 2 : ℤ[X]) ∧
    IsUnit (C (2 : ℚ)) ∧ (∀ t : ℚ, 0 < 4*t^2+2) ∧
    Irreducible (C 4 * X^2 + C 2 : ℚ[X]) := by
  have e : (C 4 * X^2 + C 2 : ℤ[X]) = C 2 * (C 2 * X^2 + 1) := by
    rw [mul_add, mul_one, ← mul_assoc, ← map_mul]
    norm_num
  have hd : (C 2 * X^2 + 1 : ℤ[X]).natDegree = 2 := by compute_degree!
  have h := not_isUnit_of_natDegree_pos _ (show 0 < (C 2 * X^2 + 1 : ℤ[X]).natDegree by omega)
  obtain ⟨u,i⟩ := proper e two h
  have pos : ∀ t : ℚ, 0 < 4*t^2+2 := by intro t; positivity
  refine ⟨e, two, h, u, i, ?_, pos, ?_⟩
  · rw [isUnit_C, isUnit_iff_ne_zero]
    norm_num
  · have d : (C 4 * X^2 + C 2 : ℚ[X]).natDegree = 2 := by compute_degree!
    have n : (C 4 * X^2 + C 2 : ℚ[X]) ≠ 0 := by intro z; simp [z] at d
    rw [irreducible_iff_roots_eq_zero_of_degree_le_three d.ge (by omega),
        roots_eq_zero_iff_not_isRoot n]
    intro t
    simpa [IsRoot] using (pos t).ne'

theorem printed :
    (C 4 * X^2 + C 2 * X : ℤ[X]) ≠ C 2 * (C 2 * X^2 + 1) ∧
    (C 4 * X^2 + C 2 * X : ℚ[X]) = (C 2 * X) * (C 2 * X + 1) ∧
    ¬ IsUnit (C 2 * X : ℚ[X]) ∧ ¬ IsUnit (C 2 * X + 1 : ℚ[X]) ∧
    ¬ IsUnit (C 4 * X^2 + C 2 * X : ℚ[X]) ∧ ¬ Irreducible (C 4 * X^2 + C 2 * X : ℚ[X]) := by
  have e : (C 4 * X^2 + C 2 * X : ℚ[X]) = (C 2 * X) * (C 2 * X + 1) := by
    rw [mul_add, mul_one, mul_mul_mul_comm, ← map_mul, sq X]
    norm_num
  have d : (C 2 * X : ℚ[X]).natDegree = 1 := by compute_degree!
  have f : (C 2 * X + 1 : ℚ[X]).natDegree = 1 := by compute_degree!
  have h := not_isUnit_of_natDegree_pos (C 2 * X : ℚ[X]) (by omega)
  have k := not_isUnit_of_natDegree_pos (C 2 * X + 1 : ℚ[X]) (by omega)
  refine ⟨?_, e, h, k, proper e h k⟩
  intro eq
  have := congrArg (fun p : ℤ[X] => p.coeff 0) eq
  norm_num [mul_coeff_zero, coeff_add, coeff_X, coeff_C] at this

theorem cubic (data : Arche.GaussTransfer.ContentData ℤ ℚ) :
    ((1 : ℤ)^3 - 3*1 - 1 = -3) ∧ ((-1 : ℤ)^3 - 3*(-1) - 1 = 1) ∧
    (∀ n : ℤ, n^3 - 3*n - 1 ≠ 0) ∧ Irreducible (X^3 - C 3 * X - 1 : ℤ[X]) ∧
    (∀ t : ℚ, t^3 - 3*t - 1 ≠ 0) ∧ Irreducible (X^3 - C 3 * X - 1 : ℚ[X]) := by
  have noZ : ∀ n : ℤ, n^3 - 3*n - 1 ≠ 0 := by
    intro n h
    have e : n * (n^2 - 3) = 1 := by linear_combination h
    rcases Int.isUnit_iff.mp (IsUnit.of_mul_eq_one _ e) with rfl|rfl <;> norm_num at h
  let p : ℤ[X] := X^3 - C 3 * X - 1
  have m : p.Monic := by unfold p; monicity!
  have d : p.natDegree = 3 := by unfold p; compute_degree!
  have pos : 0 < p.natDegree := by omega
  have lineImpossible (g h : ℤ[X]) (e : p = g*h) (dg : g.natDegree = 1) : False := by
    have ac : g.coeff 1 * h.leadingCoeff = 1 := by
      have he := congrArg leadingCoeff e
      rw [m.leadingCoeff,leadingCoeff_mul,show g.leadingCoeff = g.coeff 1 by rw [leadingCoeff,dg]] at he
      exact he.symm
    have be : g.coeff 0 * h.coeff 0 = -1 := by
      rw [← mul_coeff_zero,← e]
      simp [p]
    have bunit : IsUnit (g.coeff 0) := isUnit_of_dvd_one
      ⟨-h.coeff 0,by rw [mul_neg,be,neg_neg]⟩
    let n := -(g.coeff 0) * h.leadingCoeff
    have root : g.eval n = 0 := by
      conv => lhs; arg 2; rw [eq_X_add_C_of_natDegree_le_one dg.le]
      simp only [eval_add,eval_mul,eval_C,eval_X,n]
      linear_combination -(g.coeff 0) * ac
    have hn : n = 1 ∨ n = -1 := by
      exact Int.isUnit_iff.mp (bunit.neg.mul (isUnit_of_dvd_one ⟨_,by rw [mul_comm,ac]⟩))
    have van : p.eval n = 0 := by rw [e,eval_mul,root,zero_mul]
    rcases hn with h1|h1
    · rw [h1] at van; exact noZ 1 (by simpa only [p, eval_sub, eval_pow, eval_X, eval_mul, eval_C, eval_one] using van)
    · rw [h1] at van; exact noZ (-1) (by simpa only [p, eval_sub, eval_pow, eval_X, eval_mul, eval_C, eval_one] using van)
  have irZ : Irreducible p := by
    apply (Arche.GaussTransfer.baseIff pos).mpr
    refine ⟨m.isPrimitive,?_⟩
    rintro ⟨g,h,e,dg,dh⟩
    have nz : g*h ≠ 0 := e ▸ m.ne_zero
    have deg := congrArg natDegree e
    rw [natDegree_mul (left_ne_zero_of_mul nz) (right_ne_zero_of_mul nz)] at deg
    rcases (show g.natDegree = 1 ∨ h.natDegree = 1 by omega) with u|u
    · exact lineImpossible g h e u
    · exact lineImpossible h g (e.trans (mul_comm _ _)) u
  let q : ℚ[X] := X^3 - C 3 * X - 1
  have irQ : Irreducible q := by
    have hi := ((Arche.GaussTransfer.criterion data pos).mp irZ).2
    simpa [p,q,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_mul,map_ofNat] using hi
  refine ⟨by norm_num,by norm_num,noZ,irZ,?_,irQ⟩
  intro t ht
  have e : q = (X-C t)*(X^2+C t*X+C (t^2-3)) := by
    have u : t*(t^2-3) = 1 := by linear_combination ht
    have v := congrArg (C : ℚ →+* ℚ[X]) u
    rw [map_mul,map_one] at v
    unfold q
    rw [map_sub,map_pow] at v ⊢
    linear_combination v
  have dq : q.natDegree = 3 := by unfold q; compute_degree!
  apply (Arche.GaussTransfer.fieldIff (by omega : 0 < q.natDegree)).mp irQ
  exact ⟨_,_,e,by rw [dq,natDegree_X_sub_C]; decide,by rw [dq]; compute_degree!⟩

end Arche.TransferExamples
