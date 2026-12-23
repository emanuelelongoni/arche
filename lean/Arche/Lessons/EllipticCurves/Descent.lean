import Mathlib
namespace Arche.Lessons.EllipticCurves.Descent
open WeierstrassCurve Affine

/-- nt.elliptic.descent.proof, evaluating a line intersection at a root. -/
theorem lineProduct (e f g l m x y z : ℚ)
    (fac : ∀ t : ℚ, (t-e)*(t-f)*(t-g)-(l*t+m)^2=(t-x)*(t-y)*(t-z)) :
    (x-e)*(y-e)*(z-e)=(l*e+m)^2 := by
  linear_combination fac e

/-- nt.elliptic.descent.proof, the axis case. -/
theorem axis (e f g : ℚ) :
    (e-f)*(e-g)*(f-e)*(g-e)=((e-f)*(e-g))^2 := by ring

lemma signs {x y e f g : ℚ} (p : y^2=(x-e)*(x-f)*(x-g))
    (h : IsSquare (x-e)) (i : IsSquare (x-f)) (j : IsSquare (x-g)) :
    ∃ r s t : ℚ, x-e=r^2 ∧ x-f=s^2 ∧ x-g=t^2 ∧ y= -(r*s*t) := by
  obtain ⟨r,hr⟩ := h
  obtain ⟨s,hs⟩ := i
  obtain ⟨t,ht⟩ := j
  rw [hr,hs,ht] at p
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp
    (show y^2=(r*s*t)^2 by rw [p]; ring) with k|k
  · exact ⟨-r,s,t,by rw [hr]; ring,by rw [hs,sq],by rw [ht,sq],by rw [k]; ring⟩
  · exact ⟨r,s,t,by rw [hr,sq],by rw [hs,sq],by rw [ht,sq],k⟩

def S (r s t : ℚ) := r*s+r*t+s*t
def L (r s t X : ℚ) := -(r+s+t)*X+r*s*t

/-- nt.elliptic.descent.proof, the shifted cubic and its tangent, including the triple root. -/
theorem tangent (r s t X : ℚ) :
    (X+r^2)*(X+s^2)*(X+t^2) =
      X^3+((r+s+t)^2-2*S r s t)*X^2+
      ((S r s t)^2-2*(r+s+t)*(r*s*t))*X+(r*s*t)^2 ∧
    (X+r^2)*(X+s^2)*(X+t^2)-(L r s t X)^2=X*(X-S r s t)^2 := by
  unfold L S
  constructor <;> ring

def E (e f g : ℚ) : Affine ℚ := ⟨0,0,0,e*f+e*g+f*g,-e*f*g⟩

/-- nt.elliptic.descent.proof, constructing an actual half of the affine point. -/
theorem half {x y e f g : ℚ} (sum : e+f+g=0) (ef : e ≠ f) (eg : e ≠ g) (fg : f ≠ g)
    (P : (E e f g).Nonsingular x y)
    (h : IsSquare (x-e)) (i : IsSquare (x-f)) (j : IsSquare (x-g)) :
    ∃ Q : (E e f g).Point, Q+Q=Point.some x y P := by
  have eqn (u v : ℚ) : (E e f g).Equation u v ↔ v^2=(u-e)*(u-f)*(u-g) := by
    simp [equation_iff,E]
    rw [show (u-e)*(u-f)*(u-g) = u^3+(e*f+e*g+f*g)*u+ -(e*f*g) by linear_combination -u^2*sum]
  obtain ⟨r,s,t,hr,hs,ht,hy⟩ := signs ((eqn x y).mp P.1) h i j
  let u := x+S r s t
  let v := L r s t (S r s t)
  have vn : v ≠ 0 := by
    have ne (a b c d : ℚ) (ac : x-a=c^2) (bd : x-b=d^2) (ab : a ≠ b) : c+d ≠ 0 := by
      intro k
      apply ab
      linear_combination bd - ac + (d-c)*k
    rw [show v = -((r+s)*(r+t)*(s+t)) by unfold v L S; ring]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (ne _ _ _ _ hr hs ef)
      (ne _ _ _ _ hr ht eg)) (ne _ _ _ _ hs ht fg))
  have H : (E e f g).Nonsingular u v := by
    rw [nonsingular_iff,eqn]
    constructor
    · have k := (tangent r s t (S r s t)).2
      rw [show u-e=S r s t+r^2 by unfold u; linarith,
          show u-f=S r s t+s^2 by unfold u; linarith,
          show u-g=S r s t+t^2 by unfold u; linarith]
      unfold v
      linear_combination -k
    · right
      simp [E]
      intro k; apply vn; linarith
  have nv : v ≠ (E e f g).negY u v := by
    simp [negY,E]
    intro k
    apply vn
    linarith
  have sl : (E e f g).slope u u v v = -(r+s+t) := by
    have n : v ≠ -v := by intro k; apply vn; linarith
    simp [Affine.slope,E,negY,n,← two_mul]
    field_simp
    have xx : 3*x=r^2+s^2+t^2 := by linear_combination hr+hs+ht+sum
    rw [show e=x-r^2 by linarith,show f=x-s^2 by linarith,show g=x-t^2 by linarith]
    unfold v L u S
    ring_nf
    rw [show x=(r^2+s^2+t^2)/3 by linarith]
    ring
  have X : (E e f g).addX u u (-(r+s+t)) = x := by
    simp [addX,E,u,S]
    linear_combination -(hr+hs+ht+sum)
  have Y : (E e f g).addY u u v (-(r+s+t)) = y := by
    rw [addY,negAddY,X]
    simp [negY,E,v,L,u,hy]
  refine ⟨Point.some u v H,?_⟩
  rw [Point.add_self_of_Y_ne nv]
  simp only [sl,X,Y]

lemma shared {p : ℕ} [Fact p.Prime] {a b c n : ℤ} (hn : n ≠ 0)
    (prod : n^2=a*b*c) (odd : Odd (padicValInt p a)) :
    (p:ℤ) ∣ a ∧ ((p:ℤ) ∣ b ∨ (p:ℤ) ∣ c) := by
  have nz : a*b*c ≠ 0 := prod ▸ pow_ne_zero 2 hn
  obtain ⟨ab,hc⟩ := mul_ne_zero_iff.mp nz
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp ab
  have parity := congrArg (padicValInt p) prod
  rw [sq,padicValInt.mul hn hn,padicValInt.mul ab hc,padicValInt.mul ha hb] at parity
  obtain ⟨k,hk⟩ := odd
  have zero {z : ℤ} (h : ¬(p:ℤ) ∣ z) : padicValInt p z = 0 :=
    padicValInt.eq_zero_iff.mpr (Or.inr (Or.inr h))
  constructor
  · by_contra h
    have := zero h
    omega
  · by_contra! h
    rw [zero h.1,zero h.2] at parity
    omega

/-- nt.elliptic.descent.proof, odd valuations are supported on root differences. -/
theorem support {p : ℕ} [hp : Fact p.Prime] {m d n e f g : ℤ}
    (cop : IsCoprime m d) (hn : n ≠ 0)
    (prod : n^2=(m-e*d^2)*(m-f*d^2)*(m-g*d^2))
    (odd : Odd (padicValInt p (m-e*d^2))) :
    (p:ℤ) ∣ e-f ∨ (p:ℤ) ∣ e-g := by
  obtain ⟨a,bc⟩ := shared hn prod odd
  have prime : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp.out)
  have diff (j : ℤ) (b : (p:ℤ) ∣ m-j*d^2) : (p:ℤ) ∣ e-j := by
    have h : (p:ℤ) ∣ (e-j)*d^2 := by
      convert dvd_sub b a using 1
      ring
    rcases prime.dvd_or_dvd h with r|s
    · exact r
    have pd := prime.dvd_of_dvd_pow s
    have pm : (p:ℤ) ∣ m := by
      simpa using dvd_add a (dvd_mul_of_dvd_right s e)
    exact False.elim (prime.not_isUnit (cop.isUnit_of_dvd' pm pd))
  exact bc.imp (diff f) (diff g)

end Arche.Lessons.EllipticCurves.Descent
