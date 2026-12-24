import Mathlib
namespace Arche.Lessons.Invariants.KleinCovariants
noncomputable section
open MvPolynomial

/-! The forms `f`, `H`, `T` of the icosahedron, the two determinants and their behaviour under linear
substitutions. -/

abbrev R := MvPolynomial (Fin 2) ℂ
local notation "x" => (X 0 : R)
local notation "y" => (X 1 : R)

/-- Klein's form of degree `12`, which vanishes at the vertices. -/
def f : R := x * y * (x ^ 10 + 11 * x ^ 5 * y ^ 5 - y ^ 10)
/-- Klein's form of degree `20`. -/
def H : R := -(x ^ 20 + y ^ 20) + 228 * (x ^ 15 * y ^ 5 - x ^ 5 * y ^ 15) - 494 * x ^ 10 * y ^ 10
/-- Klein's form of degree `30`. -/
def T : R := x ^ 30 + y ^ 30 + 522 * (x ^ 25 * y ^ 5 - x ^ 5 * y ^ 25) -
  10005 * (x ^ 20 * y ^ 10 + x ^ 10 * y ^ 20)

lemma dc (i : Fin 2) (n : ℕ) [n.AtLeastTwo] :
    pderiv i (OfNat.ofNat n : R) = 0 := by
  rw [← map_ofNat (C : ℂ →+* R) n, pderiv_C]

/-- The determinant of the second derivatives of `f`. -/
theorem hessian :
    pderiv 0 (pderiv 0 f)*pderiv 1 (pderiv 1 f) -
    pderiv 0 (pderiv 1 f)*pderiv 1 (pderiv 0 f) = 121*H := by
  simp [f,H,pderiv_X]
  simp only [dc 0 5, dc 0 10, dc 0 11, dc 1 5, dc 1 10, dc 1 11, map_zero]
  ring

/-- The determinant of the first derivatives of `f` and `H`. -/
theorem jacobian : pderiv 0 f*pderiv 1 H - pderiv 1 f*pderiv 0 H = 20*T := by
  simp [f,H,T,pderiv_X]
  simp only [dc 0 11, dc 0 228, dc 0 494, dc 1 11, dc 1 228, dc 1 494]
  ring

/-- The Jacobian and the Hessian determinant. -/
def J (p q : R) := pderiv 0 p * pderiv 1 q - pderiv 1 p * pderiv 0 q
def Hess (p : R) := J (pderiv 0 p) (pderiv 1 p)
def pull (a b c d : ℂ) : R →ₐ[ℂ] R := aeval ![C a*x+C b*y,C c*x+C d*y]

/-- The chain rule. -/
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

/-- A substitution with the determinant `1` that fixes `f` also fixes the two determinants. -/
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

/-- The polynomial in `y` for `x = 1`; its coefficients of `1` and `y ^ 5` are those of `x ^ 60` and
`x ^ 55 y ^ 5`. -/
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

/-- The two coefficients determine the scalars in the relation. -/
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

/-- `H` is the Hessian determinant of `f`, divided by `121`. -/
theorem H_eq : H = C (1 / 121) * Matrix.det !![pderiv 0 (pderiv 0 f), pderiv 1 (pderiv 0 f);
    pderiv 0 (pderiv 1 f), pderiv 1 (pderiv 1 f)] := by
  rw [Matrix.det_fin_two_of]
  have h := hessian
  have e : (C (1 / 121) : R) * 121 = 1 := by
    rw [← map_ofNat C 121, ← C_mul]; norm_num
  linear_combination -(C (1 / 121) : R) * h - H * e

/-- `T` is the Jacobian determinant of `f` and `H`, divided by `20`. -/
theorem T_eq : T = C (1 / 20) * Matrix.det !![pderiv 0 f, pderiv 1 f; pderiv 0 H, pderiv 1 H] := by
  rw [Matrix.det_fin_two_of]
  have h := jacobian
  have e : (C (1 / 20) : R) * 20 = 1 := by
    rw [← map_ofNat C 20, ← C_mul]; norm_num
  linear_combination -(C (1 / 20) : R) * h - T * e

lemma mono (c : ℂ) (a b d : ℕ) (h : a + b = d) : (C c * (x ^ a * y ^ b)).IsHomogeneous d :=
  h ▸ (((isHomogeneous_X_pow _ _).mul (isHomogeneous_X_pow _ _)).C_mul c)

lemma f_homogeneous : f.IsHomogeneous 12 := by
  have h0 := mono (1) 11 1 12 rfl
  have h1 := mono (11) 6 6 12 rfl
  have h2 := mono (-1) 1 11 12 rfl
  have : f = C (1) * (x ^ 11 * y ^ 1) + C (11) * (x ^ 6 * y ^ 6) + C (-1) * (x ^ 1 * y ^ 11) := by
    simp only [f, map_neg, C_1, map_ofNat C 11]; ring
  rw [this]
  exact ((h0).add h1).add h2

lemma H_homogeneous : H.IsHomogeneous 20 := by
  have h0 := mono (-1) 20 0 20 rfl
  have h1 := mono (-1) 0 20 20 rfl
  have h2 := mono (228) 15 5 20 rfl
  have h3 := mono (-228) 5 15 20 rfl
  have h4 := mono (-494) 10 10 20 rfl
  have : H = C (-1) * (x ^ 20 * y ^ 0) + C (-1) * (x ^ 0 * y ^ 20) + C (228) * (x ^ 15 * y ^ 5) + C (-228) * (x ^ 5 * y ^ 15) + C (-494) * (x ^ 10 * y ^ 10) := by
    simp only [H, map_neg, C_1, map_ofNat C 228, map_ofNat C 494]; ring
  rw [this]
  exact ((((h0).add h1).add h2).add h3).add h4

lemma T_homogeneous : T.IsHomogeneous 30 := by
  have h0 := mono (1) 30 0 30 rfl
  have h1 := mono (1) 0 30 30 rfl
  have h2 := mono (522) 25 5 30 rfl
  have h3 := mono (-522) 5 25 30 rfl
  have h4 := mono (-10005) 20 10 30 rfl
  have h5 := mono (-10005) 10 20 30 rfl
  have : T = C (1) * (x ^ 30 * y ^ 0) + C (1) * (x ^ 0 * y ^ 30) + C (522) * (x ^ 25 * y ^ 5) + C (-522) * (x ^ 5 * y ^ 25) + C (-10005) * (x ^ 20 * y ^ 10) + C (-10005) * (x ^ 10 * y ^ 20) := by
    simp only [T, map_neg, C_1, map_ofNat C 522, map_ofNat C 10005]; ring
  rw [this]
  exact (((((h0).add h1).add h2).add h3).add h4).add h5

lemma eval_f (v : Fin 2 → ℂ) :
    eval v f = v 0 * v 1 * (v 0 ^ 10 + 11 * v 0 ^ 5 * v 1 ^ 5 - v 1 ^ 10) := by simp [f]

lemma f_inf : eval ![1, 0] f = 0 := by simp [f]
lemma H_inf : eval ![1, 0] H = -1 := by simp [H]
lemma T_inf : eval ![1, 0] T = 1 := by simp [T]
lemma f_one : eval ![1, 1] f = 11 := by simp [f]

end
end Arche.Lessons.Invariants.KleinCovariants
