import Mathlib
namespace Arche.Lessons.EllipticCurves.SingularLines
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

/-- Three points lie on `y = lx+m`, counted with multiplicity as in `nt.elliptic.curve`:
`f(X)-(lX+m)² = (X-x₁)(X-x₂)(X-x₃)` for `f = X²(X+c)`. -/
def OnLine (c x₁ y₁ x₂ y₂ x₃ y₃ : K) : Prop :=
  ∃ l m : K, y₁ = l*x₁+m ∧ y₂ = l*x₂+m ∧ y₃ = l*x₃+m ∧
    X^2*(X+C c)-(C l*X+C m)^2 = (X-C x₁)*(X-C x₂)*(X-C x₃)

/-- The polynomial identity, coefficient by coefficient. -/
lemma coefficients {c x₁ x₂ x₃ l m : K} :
    X^2*(X+C c)-(C l*X+C m)^2 = (X-C x₁)*(X-C x₂)*(X-C x₃) ↔
    x₁+x₂+x₃ = l^2-c ∧ x₁*x₂+x₁*x₃+x₂*x₃ = -2*l*m ∧ x₁*x₂*x₃ = m^2 := by
  have L : X^2*(X+C c)-(C l*X+C m)^2 = Cubic.toPoly ⟨1, c-l^2, -2*l*m, -m^2⟩ := by
    simp only [Cubic.toPoly, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one]; ring
  have R : (X-C x₁)*(X-C x₂)*(X-C x₃) =
      Cubic.toPoly ⟨1, -(x₁+x₂+x₃), x₁*x₂+x₁*x₃+x₂*x₃, -(x₁*x₂*x₃)⟩ := by
    simp only [Cubic.toPoly, map_add, map_mul, map_neg, map_one]; ring
  rw [L, R, Cubic.toPoly_injective, Cubic.mk.injEq]
  constructor
  · rintro ⟨-, h1, h2, h3⟩
    exact ⟨by linear_combination h1, h2.symm, by linear_combination h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨rfl, by linear_combination h1, h2.symm, by linear_combination h3⟩

/-- The slope is that of the chord, or that of the tangent at a point with `y ≠ 0`. -/
lemma slope {c x₁ y₁ x₂ y₂ x₃ l m : K} (h : y₁^2 = x₁^2*(x₁+c)) (n : (x₁,y₁) ≠ (0,0))
    (e₁ : y₁ = l*x₁+m) (e₂ : y₂ = l*x₂+m)
    (p : X^2*(X+C c)-(C l*X+C m)^2 = (X-C x₁)*(X-C x₂)*(X-C x₃)) :
    (x₁ ≠ x₂ ∧ l = (y₁-y₂)/(x₁-x₂)) ∨
    (x₁ = x₂ ∧ y₁ = y₂ ∧ y₁ ≠ 0 ∧ 2*y₁*l = 3*x₁^2+2*c*x₁) := by
  by_cases e : x₁ = x₂
  · subst e
    obtain ⟨h1, h2, h3⟩ := coefficients.mp p
    have t : 2*y₁*l = 3*x₁^2+2*c*x₁ := by linear_combination 2*l*e₁+h2-2*x₁*h1
    refine Or.inr ⟨rfl, e₁.trans e₂.symm, fun z => ?_, t⟩
    rw [z] at h t
    have nx : x₁ ≠ 0 := fun w => n (Prod.ext w z)
    have q : x₁+c = 0 := by
      have : x₁^2*(x₁+c) = 0 := by rw [← h]; ring
      exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 nx)
    exact pow_ne_zero 2 nx (by linear_combination -t-2*x₁*q)
  · refine Or.inl ⟨e, ?_⟩
    rw [eq_div_iff (sub_ne_zero.mpr e), e₁, e₂]; ring

/-- Two points determine the third point of their line. -/
lemma third_unique (two : (2:K) ≠ 0) {c x₁ y₁ x₂ y₂ x₃ y₃ x₄ y₄ : K}
    (h : y₁^2 = x₁^2*(x₁+c)) (n : (x₁,y₁) ≠ (0,0))
    (p : OnLine c x₁ y₁ x₂ y₂ x₃ y₃) (q : OnLine c x₁ y₁ x₂ y₂ x₄ y₄) :
    x₃ = x₄ ∧ y₃ = y₄ := by
  obtain ⟨l, m, e₁, e₂, e₃, p⟩ := p
  obtain ⟨l', m', e₁', e₂', e₃', q⟩ := q
  have ll : l = l' := by
    rcases slope h n e₁ e₂ p with ⟨a, b⟩ | ⟨a, -, b, d⟩
    · rcases slope h n e₁' e₂' q with ⟨-, b'⟩ | ⟨a', -⟩
      · rw [b, b']
      · exact (a a').elim
    · rcases slope h n e₁' e₂' q with ⟨a', -⟩ | ⟨-, -, -, d'⟩
      · exact (a' a).elim
      · exact mul_left_cancel₀ (mul_ne_zero two b) (d.trans d'.symm)
  subst ll
  have mm : m = m' := by linear_combination e₁'-e₁
  subst mm
  have xx : x₃ = x₄ := by
    linear_combination (coefficients.mp p).1-(coefficients.mp q).1
  exact ⟨xx, by rw [e₃, e₃', xx]⟩

/-- Part (a): parameters with the sum `0` belong to three points of a line, with multiplicity.
The line `αx+βy = 1` is the one with the cubic `t³-αt-β`. -/
lemma cuspOnLine {r t u : K} (hr : r ≠ 0) (ht : t ≠ 0) (hu : u ≠ 0) (h : r+t+u = 0) :
    OnLine 0 (1/r^2) (1/r^3) (1/t^2) (1/t^3) (1/u^2) (1/u^3) := by
  obtain ⟨α, β, e⟩ := (cuspLine r t u).mpr h
  have root (v : K) (hv : (v-r)*(v-t)*(v-u) = 0) : v^3-α*v-β = 0 := by
    have := congrArg (eval v) e
    simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_C] at this
    rw [this, hv]
  have hβ : β = r*t*u := by
    have := congrArg (eval 0) e
    simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_C] at this
    linear_combination -this
  have nβ : β ≠ 0 := by rw [hβ]; exact mul_ne_zero (mul_ne_zero hr ht) hu
  have hα : α = -(r*t+r*u+t*u) := by
    apply mul_right_cancel₀ hr
    linear_combination -root r (by ring)-hβ+r^2*h
  have on (v : K) (nv : v ≠ 0) (hv : (v-r)*(v-t)*(v-u) = 0) :
      1/v^3 = -α/β*(1/v^2)+1/β := by
    field_simp
    linear_combination -root v hv
  refine ⟨-α/β, 1/β, on r hr (by ring), on t ht (by ring), on u hu (by ring),
    coefficients.mpr ?_⟩
  have eu : u = -r-t := by linear_combination h
  rw [hα, hβ]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> rw [eu] <;> ring

include two ns in
/-- Part (b): parameters with the product `1` belong to three points of a line, with
multiplicity. The line `αx+βy = 1` is the one with the cubic of `nodeLine`. -/
lemma nodeOnLine {r t u : K} (hr : r ≠ 0) (ht : t ≠ 0)
    (or : r ≠ 1) (ot : t ≠ 1) (ou : u ≠ 1) (h : r*t*u = 1) :
    OnLine (s^2) (4*s^2*r/(1-r)^2) (4*s^3*r*(1+r)/(1-r)^3)
      (4*s^2*t/(1-t)^2) (4*s^3*t*(1+t)/(1-t)^3)
      (4*s^2*u/(1-u)^2) (4*s^3*u*(1+u)/(1-u)^3) := by
  have dr := sub_ne_zero.mpr or.symm
  have dt := sub_ne_zero.mpr ot.symm
  have du := sub_ne_zero.mpr ou.symm
  obtain ⟨α, β, e⟩ := (nodeLine two ns r t u).mpr h
  have root (v : K) : (1-v)^3-4*s^2*α*v*(1-v)-4*s^3*β*v*(1+v) = -(v-r)*(v-t)*(v-u) := by
    have := congrArg (eval v) e
    simpa only [eval_sub, eval_add, eval_neg, eval_mul, eval_pow, eval_X, eval_C, eval_one]
      using this
  have hβ : 8*s^3*β = (1-r)*(1-t)*(1-u) := by linear_combination -root 1
  have nβ : β ≠ 0 := by
    intro z
    rw [z, mul_zero] at hβ
    exact mul_ne_zero (mul_ne_zero dr dt) du hβ.symm
  have hα : 8*s^2*α = r+t+u+(r*t+r*u+t*u)-6 := by
    have := root (-1)
    linear_combination this+h
  have on (v : K) (nv : 1-v ≠ 0) (hv : -(v-r)*(v-t)*(v-u) = 0) :
      4*s^3*v*(1+v)/(1-v)^3 = -α/β*(4*s^2*v/(1-v)^2)+1/β := by
    have := root v
    rw [hv] at this
    field_simp
    linear_combination -this
  refine ⟨-α/β, 1/β, on r dr (by ring), on t dt (by ring), on u du (by ring),
    coefficients.mpr ?_⟩
  have eight : (8:K) ≠ 0 := by rw [show (8:K) = 2^3 by ring]; exact pow_ne_zero _ two
  have eα : α = (r+t+u+(r*t+r*u+t*u)-6)/(8*s^2) := by
    rw [eq_div_iff (mul_ne_zero eight (pow_ne_zero 2 ns)), ← hα]; ring
  have eβ : β = (1-r)*(1-t)*(1-u)/(8*s^3) := by
    rw [eq_div_iff (mul_ne_zero eight (pow_ne_zero 3 ns)), ← hβ]; ring
  have eu : u = 1/(r*t) := by field_simp; linear_combination h
  have d : r*t-1 ≠ 0 := by
    intro z; apply du; rw [eu, sub_eq_zero.mp z]; norm_num
  have eu' : 1-u = (r*t-1)/(r*t) := by rw [eu]; field_simp
  rw [eα, eβ, eu', eu]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

end Arche.Lessons.EllipticCurves.SingularLines
