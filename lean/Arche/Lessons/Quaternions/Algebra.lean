import Mathlib

open Quaternion Real
namespace Arche.Lessons.Quaternions.Algebra
noncomputable section

def I : ℍ := ⟨0,1,0,0⟩
def J : ℍ := ⟨0,0,1,0⟩
def K : ℍ := ⟨0,0,0,1⟩


open Matrix
def mat (q : ℍ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![⟨q.re,q.imI⟩, ⟨q.imJ,q.imK⟩; ⟨-q.imJ,q.imK⟩, ⟨q.re,-q.imI⟩]

lemma faithful : Function.Injective mat := by
  intro p q e
  have a : (⟨p.re,p.imI⟩ : ℂ) = ⟨q.re,q.imI⟩ := congrFun (congrFun e 0) 0
  have b : (⟨p.imJ,p.imK⟩ : ℂ) = ⟨q.imJ,q.imK⟩ := congrFun (congrFun e 0) 1
  exact Quaternion.ext p q (congrArg Complex.re a) (congrArg Complex.im a)
    (congrArg Complex.re b) (congrArg Complex.im b)

lemma closed (p q : ℍ) : mat (p*q) = mat p * mat q := by
  ext i j; fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;> simp [mat,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

lemma assoc (p q r : ℍ) : (p*q)*r = p*(q*r) := by
  apply faithful
  simp only [closed,Matrix.mul_assoc]

lemma table :
    I*I = -1 ∧ J*J = -1 ∧ K*K = -1 ∧ I*J = K ∧ J*I = -K ∧
    J*K = I ∧ K*J = -I ∧ K*I = J ∧ I*K = -J := by
  repeat' apply And.intro
  all_goals ext <;> norm_num [I,J,K]

-- The two complex entries are free, giving four independent real parameters.
lemma coordinates (a b c d : ℝ) :
    a • (1:ℍ) + b • I + c • J + d • K = (⟨a,b,c,d⟩ : ℍ) := by
  ext <;> simp [I,J,K]

lemma representation (p q : ℍ) (a : ℝ) :
    mat (a • p + q) = a • mat p + mat q ∧ mat 1 = 1 := by
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [mat] <;> ring
  · ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [mat]

lemma basisCases (P : ℍ → Prop)
    (add : ∀ x y, P x → P y → P (x+y)) (scale : ∀ (a : ℝ) x, P x → P (a • x))
    (h : ∀ x, x = 1 ∨ x = I ∨ x = J ∨ x = K → P x) (q : ℍ) : P q := by
  have e := add _ _ (add _ _ (add _ _ (scale q.re _ (h 1 (by simp)))
    (scale q.imI _ (h I (by simp)))) (scale q.imJ _ (h J (by simp))))
    (scale q.imK _ (h K (by simp)))
  rw [coordinates] at e
  exact e

lemma reverse (p q : ℍ) : star (p*q) = star q * star p := by
  refine basisCases (fun x => star (x*q) = star q * star x) ?_ ?_ ?_ p
  · intro x y hx hy; rw [add_mul,star_add,hx,hy,star_add,mul_add]
  · intro a x hx; rw [smul_mul_assoc,Quaternion.star_smul,hx,Quaternion.star_smul,
      mul_smul_comm]
  intro x hx
  refine basisCases (fun y => star (x*y) = star y * star x) ?_ ?_ ?_ q
  · intro y z hy hz; rw [mul_add,star_add,hy,hz,star_add,add_mul]
  · intro a y hy; rw [mul_smul_comm,Quaternion.star_smul,hy,Quaternion.star_smul,
      smul_mul_assoc]
  intro y hy
  rcases hx with rfl|rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl|rfl <;>
    ext <;> norm_num only [I,J,K,re_star,imI_star,imJ_star,imK_star,re_mul,
      imI_mul,imJ_mul,imK_mul,re_one,imI_one,imJ_one,imK_one]

lemma cancelMixed (q : ℍ) :
    q * star q = (‖q‖^2 : ℝ) ∧ star q * q = (‖q‖^2 : ℝ) := by
  rw [sq,← normSq_eq_norm_mul_self,normSq_def']
  constructor <;> ext <;> simp [-Quaternion.coe_pow] <;> ring

lemma productLength (p q : ℍ) : ‖p*q‖ = ‖p‖ * ‖q‖ := by
  have h : ((‖p*q‖^2 : ℝ) : ℍ) = ((‖q‖^2 * ‖p‖^2 : ℝ) : ℍ) := by
    rw [← (cancelMixed _).1,reverse,← assoc,assoc p q,(cancelMixed q).1,
      mul_coe_eq_smul,smul_mul_assoc,(cancelMixed p).1,Quaternion.smul_coe]
  have e := congrArg (fun x : ℍ => x.re) h
  change ‖p*q‖^2 = ‖q‖^2 * ‖p‖^2 at e
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [e,mul_pow,mul_comm]

lemma inverseFormula (q : ℍ) (h : q ≠ 0) : q⁻¹ = (‖q‖^2)⁻¹ • star q := by
  apply mul_left_cancel₀ h
  rw [mul_inv_cancel₀ h,mul_smul_comm,(cancelMixed q).1,Quaternion.smul_coe,
    inv_mul_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr h))]
  simp

def dot (u v : ℍ) := u.imI*v.imI + u.imJ*v.imJ + u.imK*v.imK
def cross (u v : ℍ) : ℍ := ⟨0,u.imJ*v.imK-u.imK*v.imJ,
  u.imK*v.imI-u.imI*v.imK,u.imI*v.imJ-u.imJ*v.imI⟩

lemma pureProduct (u v : ℍ) (a : u.re = 0) (b : v.re = 0) :
    u*v = -(dot u v) • (1:ℍ) + cross u v := by
  ext <;> simp [a,b,dot,cross] <;> ring

lemma square (q : ℍ) : q ^ 2 = -1 ↔ q.re = 0 ∧ ‖q‖ = 1 := by
  constructor
  · intro h
    have e := congrArg norm h
    rw [show ‖q^2‖ = ‖q‖^2 by rw [sq,productLength,sq], norm_neg, norm_one] at e
    have u : ‖q‖ = 1 := by nlinarith [norm_nonneg q]
    have a : q * star q = 1 := by
      rw [(cancelMixed q).1,u]; simp
    have b : q * (-q) = 1 := by rw [mul_neg, ← sq, h, neg_neg]
    exact ⟨star_eq_neg.mp (mul_left_cancel₀ (norm_ne_zero_iff.mp (by rw [u]; norm_num))
      (a.trans b.symm)), u⟩
  · rintro ⟨h,u⟩
    have a := (cancelMixed q).1
    rw [star_eq_neg.mpr h, mul_neg, u] at a
    simp at a
    rw [sq]; exact neg_eq_iff_eq_neg.mp a

/-- geo.quaternions.algebra.proof. Real coordinates, bilinearity and the unit. -/
theorem structureLaws (p q r : ℍ) (a : ℝ) :
    (∃! x : ℝ × ℝ × ℝ × ℝ,
      x.1 • (1:ℍ) + x.2.1 • I + x.2.2.1 • J + x.2.2.2 • K = p) ∧
    (a • p + q)*r = a • (p*r) + q*r ∧
    p*(a • q + r) = a • (p*q) + p*r ∧ 1*p = p ∧ p*1 = p := by
  refine ⟨⟨(p.re,p.imI,p.imJ,p.imK),by exact coordinates _ _ _ _,?_⟩,by simp [add_mul],
    by simp [mul_add],one_mul _,mul_one _⟩
  rintro ⟨w,x,y,z⟩ h
  rw [coordinates] at h
  subst p
  rfl

/-- geo.quaternions.algebra.proof. Matrix realization and parts (a)–(c). -/
theorem algebra (p q r : ℍ) :
    mat (p*q) = mat p * mat q ∧ (p*q)*r = p*(q*r) ∧
    star (p*q) = star q * star p ∧
    (q * star q = (‖q‖^2 : ℝ) ∧ star q * q = (‖q‖^2 : ℝ)) ∧
    ‖p*q‖ = ‖p‖ * ‖q‖ ∧ (q ≠ 0 → q⁻¹ = (‖q‖^2)⁻¹ • star q) ∧
    (p.re = 0 → q.re = 0 → p*q = -(dot p q) • (1:ℍ) + cross p q) ∧
    (q^2 = -1 ↔ q.re = 0 ∧ ‖q‖ = 1) :=
  ⟨closed p q,assoc p q r,reverse p q,cancelMixed q,productLength p q,
    inverseFormula q,pureProduct p q,square q⟩

end
end Arche.Lessons.Quaternions.Algebra