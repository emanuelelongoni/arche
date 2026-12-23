import Mathlib
namespace Arche.Lessons.Invariants.Klein
noncomputable section
open Matrix
abbrev S := Matrix.SpecialLinearGroup (Fin 2) ℂ
abbrev A := alternatingGroup (Fin 5)

lemma involution (u : S) (h : u*u = 1) : u = 1 ∨ u = -1 := by
  let m := (u : Matrix (Fin 2) (Fin 2) ℂ)
  have e : m*m = 1 := by
    unfold m
    rw [← Matrix.SpecialLinearGroup.coe_mul,h,Matrix.SpecialLinearGroup.coe_one]
  have d : m 0 0 * m 1 1 - m 0 1 * m 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact u.det_coe
  have a := congrArg (fun M => M 0 0) e
  have b := congrArg (fun M => M 0 1) e
  have c := congrArg (fun M => M 1 0) e
  have f := congrArg (fun M => M 1 1) e
  simp [Matrix.mul_apply,Fin.sum_univ_two] at a b c f
  have hn : m 0 0 + m 1 1 ≠ 0 := by
    intro z
    grind
  have hb : m 0 1 = 0 := (mul_eq_zero.mp
    (show m 0 1 * (m 0 0+m 1 1) = 0 by linear_combination b)).resolve_right hn
  have hc : m 1 0 = 0 := (mul_eq_zero.mp
    (show m 1 0 * (m 0 0+m 1 1) = 0 by linear_combination c)).resolve_right hn
  have eq : m 0 0 = m 1 1 := by grind
  have alt : m 0 0 = 1 ∨ m 0 0 = -1 := by grind
  change (u.val 0 0 = 1 ∨ u.val 0 0 = -1) at alt
  unfold m at hb hc eq
  rcases alt with ht|ht
  · left
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [← eq,ht,hb,hc]
  · right
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [← eq,ht,hb,hc]

/-- ring.invariants.klein.proof, step 1 for any subgroup of SL₂ with
the specified projective quotient. -/
theorem characters (G : Subgroup S) (π : G →* A) (onto : Function.Surjective π)
    (ker : ∀ g : G, π g = 1 ↔ g.val = 1 ∨ g.val = -1)
    (χ : G →* ℂˣ) (g : G) : χ g = 1 := by
  have sur : (commutator G).map π = ⊤ := by
    rw [map_commutator_of_surjective onto,commutator_alternatingGroup_eq_top (by simp)]
  have lift (x : A) : ∃ y ∈ commutator G, π y = x := by
    exact show x ∈ (commutator G).map π by rw [sur]; trivial
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card (G := A) 2
    (by unfold A; rw [card_alternatingGroup,Fintype.card_fin]; decide)
  obtain ⟨y,hy,ey⟩ := lift x
  have square : π (y*y) = 1 := by rw [map_mul,ey,← sq,← hx,pow_orderOf_eq_one]
  have neg : (y*y).val = -1 := by
    rcases (ker _).mp square with one|other
    · have h1 := (ker y).mpr (involution y.val one)
      simp [← ey,h1] at hx
    exact other
  have inc : ∀ z : G, π z = 1 → z ∈ commutator G := by
    intro z hz
    rcases (ker z).mp hz with h|h
    · rw [show z = 1 from Subtype.ext h]; exact Subgroup.one_mem _
    rw [show z = y*y from Subtype.ext (h.trans neg.symm)]
    exact Subgroup.mul_mem _ hy hy
  obtain ⟨z,hz,ez⟩ := lift (π g)
  have h := inc (g*z⁻¹) (by simp [ez])
  apply Group.Abelianization.commutator_le_ker χ
  simpa using Subgroup.mul_mem _ h hz

open MvPolynomial
abbrev R := MvPolynomial (Fin 2) ℂ
local notation "x" => (X 0 : R)
local notation "y" => (X 1 : R)
def f := x*y*(x^10+11*x^5*y^5-y^10)
def H := -(x^20+y^20)+228*(x^15*y^5-x^5*y^15)-494*x^10*y^10
def T := x^30+y^30+522*(x^25*y^5-x^5*y^25)-10005*(x^20*y^10+x^10*y^20)

lemma dc (i : Fin 2) (n : ℕ) [n.AtLeastTwo] :
    pderiv i (OfNat.ofNat n : R) = 0 := by
  rw [← map_ofNat (C : ℂ →+* R) n, pderiv_C]

/-- ring.invariants.klein.proof, the normalized Hessian. -/
theorem hessian :
    pderiv 0 (pderiv 0 f)*pderiv 1 (pderiv 1 f) -
    pderiv 0 (pderiv 1 f)*pderiv 1 (pderiv 0 f) = 121*H := by
  simp [f,H,pderiv_X]
  simp only [dc 0 5, dc 0 10, dc 0 11, dc 1 5, dc 1 10, dc 1 11, map_zero]
  ring

/-- ring.invariants.klein.proof, the normalized Jacobian. -/
theorem jacobian : pderiv 0 f*pderiv 1 H - pderiv 1 f*pderiv 0 H = 20*T := by
  simp [f,H,T,pderiv_X]
  simp only [dc 0 11, dc 0 228, dc 0 494, dc 1 11, dc 1 228, dc 1 494]
  ring

def J (p q : R) := pderiv 0 p * pderiv 1 q - pderiv 1 p * pderiv 0 q
def Hess (p : R) := J (pderiv 0 p) (pderiv 1 p)
def pull (a b c d : ℂ) : R →ₐ[ℂ] R := aeval ![C a*x+C b*y,C c*x+C d*y]

lemma chain (g : R →ₐ[ℂ] R) (i : Fin 2) (p : R) :
    pderiv i (g p) =
      pderiv i (g x)*g (pderiv 0 p) + pderiv i (g y)*g (pderiv 1 p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp [← algebraMap_eq]
  | add p q hp hq => simp only [map_add,hp,hq]; ring
  | mul_X p j hp =>
    rw [map_mul,pderiv_mul,hp,pderiv_mul,pderiv_mul]
    fin_cases j <;> simp [pderiv_X] <;> ring

lemma first (a b c d : ℂ) (p : R) :
    pderiv 0 (pull a b c d p) =
      C a*pull a b c d (pderiv 0 p)+C c*pull a b c d (pderiv 1 p) ∧
    pderiv 1 (pull a b c d p) =
      C b*pull a b c d (pderiv 0 p)+C d*pull a b c d (pderiv 1 p) := by
  rw [chain,chain (pull a b c d) 1 p]
  simp [pull,pderiv_X]

lemma jacobian_pull (a b c d : ℂ) (p q : R) :
    J (pull a b c d p) (pull a b c d q) =
      C (a*d-b*c)*pull a b c d (J p q) := by
  unfold J
  rw [(first _ _ _ _ p).1,(first _ _ _ _ p).2,(first _ _ _ _ q).1,(first _ _ _ _ q).2]
  simp only [map_sub,map_mul]
  ring

lemma hessian_pull (a b c d : ℂ) (p : R) :
    Hess (pull a b c d p) = C (a*d-b*c)^2*pull a b c d (Hess p) := by
  have bil (u v : R) :
      J (C a*u+C c*v) (C b*u+C d*v) = C (a*d-b*c)*J u v := by
    simp [J]
    ring
  unfold Hess
  rw [(first _ _ _ _ p).1,(first _ _ _ _ p).2,bil,jacobian_pull,sq,mul_assoc]

/-- ring.invariants.klein.proof, step 2. A determinant-one substitution
fixing f also fixes both normalized determinants. -/
theorem covariants (a b c d : ℂ) (hd : a*d-b*c = 1) (hf : pull a b c d f = f) :
    pull a b c d H = H ∧ pull a b c d T = T := by
  have eh : Hess f = 121*H := by
    unfold Hess J
    rw [mul_comm (pderiv 1 (pderiv 0 f))]
    exact hessian
  have hj : J f H = 20*T := jacobian
  have h := hessian_pull a b c d f
  rw [hd,hf,eh,map_one,one_pow,one_mul,map_mul,map_ofNat] at h
  have e := mul_left_cancel₀ (by norm_num : (121:R) ≠ 0) h.symm
  have j := jacobian_pull a b c d f H
  rw [hd,hf,e,hj,map_one,one_mul,map_mul,map_ofNat] at j
  exact ⟨e,mul_left_cancel₀ (by norm_num : (20:R) ≠ 0) j.symm⟩

/-- ring.invariants.klein.proof, the exceptional orbits and the residual
degree after removing one edge orbit from degree sixty. -/
theorem counts (a b c d : ℕ) :
    (12*a+20*b+30*c+60*d=20 → a=0 ∧ b=1 ∧ c=0 ∧ d=0) ∧
    (12*a+20*b+30*c+60*d=30 → a=0 ∧ b=0 ∧ c=1 ∧ d=0) ∧
    (12*a+20*b+30*c+60*d=60 → c>0 → a=0 ∧ b=0 ∧ c=2 ∧ d=0) := by
  omega

-- On x = 1 the constant and fifth coefficients give the two comparisons.
def affine : R →ₐ[ℂ] Polynomial ℂ := aeval ![1,Polynomial.X]
lemma low :
    (affine (T^2)).coeff 0 = 1 ∧ (affine (T^2)).coeff 5 = 1044 ∧
    (affine (H^3)).coeff 0 = -1 ∧ (affine (H^3)).coeff 5 = 684 ∧
    (affine (f^5)).coeff 0 = 0 ∧ (affine (f^5)).coeff 5 = 1 := by
  let z := (Polynomial.X : Polynomial ℂ)
  have et : affine (T^2) = 1 + z^5*Polynomial.C 1044 + z^6*
      (((z^24-10005*(z^14+z^4)-522*z^19)*(2+1044*z^5)) +
        z^6*(z^24-10005*(z^14+z^4)-522*z^19)^2 + 522^2*z^4) := by
    rw [map_ofNat Polynomial.C 1044]
    norm_num [affine,T,z]
    ring
  have eh : affine (H^3) = -1 + z^5*Polynomial.C 684 + z^6*
      (3*(1-228*z^5)^2*(-z^14-228*z^9-494*z^4) +
        3*(-1+228*z^5)*z^6*(-z^14-228*z^9-494*z^4)^2 +
        z^12*(-z^14-228*z^9-494*z^4)^3 - 3*228^2*z^4+228^3*z^9) := by
    rw [map_ofNat Polynomial.C 684]
    norm_num [affine,H,z]
    ring
  have ef : affine (f^5) = z^5*(1+11*z^5-z^10)^5 := by
    simp [affine,f,z,mul_pow]
  rw [et,eh,ef]
  norm_num [z,Polynomial.coeff_X_pow_mul',Polynomial.coeff_one]
  rw [Polynomial.coeff_zero_eq_eval_zero]
  simp

/-- ring.invariants.klein.proof, step 3. The two coefficients uniquely
determine the scalars in the relation. -/
theorem compareScalars (a b : ℂ) (h : T^2 = C a*f^5 + C b*H^3) :
    b = -1 ∧ a = 1728 := by
  obtain ⟨t0,t5,h0,h5,f0,f5⟩ := low
  have e := congrArg affine h
  rw [map_add,map_mul,map_mul] at e
  have c (r : ℂ) : affine (C r) = Polynomial.C r := by simp [affine]
  rw [c,c] at e
  rw [e,Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_C_mul,f0,h0] at t0
  rw [e,Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_C_mul,f5,h5] at t5
  grind

/-- ring.invariants.klein.proof, explicit polynomial identity. -/
theorem relation : T^2 + H^3 = 1728*f^5 := by
  unfold T H f
  ring
end
end Arche.Lessons.Invariants.Klein
