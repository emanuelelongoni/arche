import Mathlib
namespace Arche.Lessons.EllipticCurves.Singular
open Polynomial
variable {K : Type*} [Field K]

/-- nt.elliptic.singular.proof (a), the affine parametrisation in both directions. -/
theorem cusp {x y t : K} :
    (y^2=x^3 ∧ (x,y) ≠ (0,0) ∧ t=x/y) ↔
    (t ≠ 0 ∧ x=1/t^2 ∧ y=1/t^3) := by
  constructor
  · rintro ⟨e,n,rfl⟩
    have nx : x ≠ 0 := by
      intro h
      rw [h,zero_pow (by decide : 3 ≠ 0)] at e
      exact n (Prod.ext h (by simpa using e))
    have ny : y ≠ 0 := by
      intro h
      rw [h,zero_pow (by decide : 2 ≠ 0)] at e
      exact nx (by simpa using e.symm)
    refine ⟨div_ne_zero nx ny,?_,?_⟩
    · field_simp
      linear_combination -e
    · field_simp
      linear_combination -e
  · rintro ⟨n,rfl,rfl⟩
    refine ⟨by field_simp,fun h => (div_ne_zero one_ne_zero (pow_ne_zero 2 n))
      (congrArg Prod.fst h),by field_simp⟩

/-- nt.elliptic.singular.proof (a), coefficient comparison with multiplicities. -/
theorem cuspLine (r t u : K) :
    (∃ a b : K, X^3-C a*X-C b = (X-C r)*(X-C t)*(X-C u)) ↔ r+t+u=0 := by
  constructor
  · rintro ⟨a,b,e⟩
    have h := congrArg (fun p : K[X] => p.coeff 2) e
    simp [sub_mul,mul_sub,coeff_X_pow,coeff_mul_X,coeff_C_mul,
      coeff_mul_C,coeff_C,← pow_two] at h
    linear_combination h
  · intro h
    refine ⟨-(r*t+r*u+t*u),r*t*u,?_⟩
    have e := congrArg (C : K →+* K[X]) h
    simp only [map_add,map_mul,map_neg,map_zero] at e ⊢
    linear_combination X^2*e

variable {s : K} (two : (2:K) ≠ 0) (ns : s ≠ 0)
include two ns in
/-- nt.elliptic.singular.proof (b), forward and inverse parameters. -/
theorem node {x y u : K} :
    (y^2=x^2*(x+s^2) ∧ (x,y) ≠ (0,0) ∧ u=(y-s*x)/(y+s*x)) ↔
    (u ≠ 0 ∧ u ≠ 1 ∧ x=4*s^2*u/(1-u)^2 ∧ y=4*s^3*u*(1+u)/(1-u)^3) := by
  have four : (4:K) ≠ 0 := by rw [show (4:K)=2^2 by ring]; exact pow_ne_zero _ two
  constructor
  · rintro ⟨e,n,hu⟩
    have nx : x ≠ 0 := by
      intro h
      simp [h] at e
      exact n (Prod.ext h e)
    have prod : (y-s*x)*(y+s*x)=x^3 := by linear_combination e
    have nz : (y-s*x)*(y+s*x) ≠ 0 := prod.symm ▸ pow_ne_zero 3 nx
    obtain ⟨nm,np⟩ := mul_ne_zero_iff.mp nz
    have he := (eq_div_iff np).mp hu
    have nu : 1-u ≠ 0 := by
      intro z
      apply mul_ne_zero (mul_ne_zero two ns) nx
      linear_combination he + (y+s*x)*z
    have slopeEq : y/x=s*(1+u)/(1-u) := by
      field_simp
      linear_combination -he
    have xeq : x=(y/x)^2-s^2 := by
      field_simp
      linear_combination -e
    rw [slopeEq] at xeq
    have xx : x=4*s^2*u/(1-u)^2 := by
      rw [xeq]
      field_simp
      ring
    refine ⟨hu.symm ▸ div_ne_zero nm np, (sub_ne_zero.mp nu).symm,xx,?_⟩
    rw [(div_eq_iff nx).mp slopeEq,xx]
    field_simp
  · rintro ⟨n,o,rfl,rfl⟩
    have d := sub_ne_zero.mpr o.symm
    have nx := div_ne_zero (mul_ne_zero (mul_ne_zero four (pow_ne_zero 2 ns)) n)
      (pow_ne_zero 2 d)
    refine ⟨?_,fun h => nx (congrArg Prod.fst h),?_⟩
    · field_simp
      ring
    · have hp : 4*s^3*u*(1+u)/(1-u)^3+s*(4*s^2*u/(1-u)^2) =
          2*4*s^3*u/(1-u)^3 := by field_simp; ring
      rw [hp]
      field_simp
      ring

include two ns in
/-- nt.elliptic.singular.proof (b), the split line cubic including the line at infinity. -/
theorem nodeLine (r t u : K) :
    (∃ a b : K, (1-X)^3-C (4*s^2*a)*X*(1-X)-C (4*s^3*b)*X*(1+X) =
      -(X-C r)*(X-C t)*(X-C u)) ↔ r*t*u=1 := by
  constructor
  · rintro ⟨a,b,e⟩
    have h := congrArg (eval (0:K)) e
    simpa [eq_comm] using h
  · intro h
    let A := r*t+r*u+t*u-3
    let B := r+t+u-3
    have eight : (8:K) ≠ 0 := by rw [show (8:K)=2^3 by ring]; exact pow_ne_zero _ two
    refine ⟨(A+B)/(8*s^2),(A-B)/(8*s^3),?_⟩
    have h1 : 4*s^2*((A+B)/(8*s^2))=(A+B)/2 := by field_simp; ring
    have h2 : 4*s^3*((A-B)/(8*s^3))=(A-B)/2 := by field_simp; ring
    rw [h1,h2]
    have m : (2:K[X]) ≠ 0 := by simpa only [map_ofNat] using (C_ne_zero.mpr two)
    apply mul_left_cancel₀ m
    have e := congrArg (C : K →+* K[X]) h
    simp only [map_mul,map_one] at e
    have hh (v : K) : 2*C (v/2) = C v := by
      rw [← map_ofNat C 2, ← map_mul,mul_div_cancel₀ _ two]
    have i := hh (A+B)
    have j := hh (A-B)
    unfold A B at i j ⊢
    simp only [map_add,map_sub,map_mul,map_ofNat] at i j
    linear_combination -2*e - X*(1-X)*i - X*(1+X)*j

/-- nt.elliptic.singular.proof (c), invariance of both inverse coordinates. -/
theorem descent {u : K} (hu : u ≠ 0) (ho : u ≠ 1) (v : K) :
    4*(-v)^2*u⁻¹/(1-u⁻¹)^2 = 4*v^2*u/(1-u)^2 ∧
    4*(-v)^3*u⁻¹*(1+u⁻¹)/(1-u⁻¹)^3 = 4*v^3*u*(1+u)/(1-u)^3 := by
  have d := sub_ne_zero.mpr ho.symm
  rw [show 1-u⁻¹ = -(1-u)/u by field_simp; ring]
  constructor <;> field_simp
  ring

include two ns in
/-- nt.elliptic.singular.proof (c), over the fixed field of conjugation. -/
theorem normOne (σ : K ≃+* K) (hs : σ s = -s) {u : K} (ho : u ≠ 1) :
    u*σ u=1 ↔ ∃ x y : K, σ x=x ∧ σ y=y ∧ y^2=x^2*(x+s^2) ∧
      (x,y) ≠ (0,0) ∧ u=(y-s*x)/(y+s*x) := by
  constructor
  · intro hn
    have hu : u ≠ 0 := left_ne_zero_of_mul_eq_one hn
    have hc : σ u = u⁻¹ := by
      apply mul_left_cancel₀ hu
      rw [hn,mul_inv_cancel₀ hu]
    obtain ⟨hx,hy⟩ := descent hu ho s
    refine ⟨4*s^2*u/(1-u)^2,4*s^3*u*(1+u)/(1-u)^3,?_,?_,
      (node two ns).mpr ⟨hu,ho,rfl,rfl⟩⟩
    · simp only [map_div₀,map_pow,map_one,map_mul,map_sub,map_ofNat,hc,hs]
      exact hx
    · simp only [map_div₀,map_pow,map_one,map_mul,map_add,map_sub,map_ofNat,hc,hs]
      exact hy
  · rintro ⟨x,y,hx,hy,e,n,h⟩
    have hu := ((node two ns).mp ⟨e,n,h⟩).1
    rw [h] at hu ⊢
    have hm : y-s*x ≠ 0 := fun eq => hu (by rw [eq,zero_div])
    have hp : y+s*x ≠ 0 := fun eq => hu (by rw [eq,div_zero])
    rw [map_div₀,map_sub,map_add,map_mul,hx,hy,hs,neg_mul,sub_neg_eq_add,← sub_eq_add_neg]
    field_simp

end Arche.Lessons.EllipticCurves.Singular
