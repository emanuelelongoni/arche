import Arche.Lessons.EllipticCurves.Reduction
namespace Arche.Lessons.EllipticCurves.Descent
open WeierstrassCurve Affine

/-! nt.elliptic.descent: the map `phi`, defined by cases, on the points of
`y^2=(x-e)(x-f)(x-g)` with values in `K^3`, where `K` is the group of rational
units modulo squares. The main theorem is `descent` at the end. -/

/-- Step 1, evaluating a line intersection at a root. -/
theorem lineProduct (e f g l m x y z : ℚ)
    (fac : ∀ t : ℚ, (t-e)*(t-f)*(t-g)-(l*t+m)^2=(t-x)*(t-y)*(t-z)) :
    (x-e)*(y-e)*(z-e)=(l*e+m)^2 := by
  linear_combination fac e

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

/-- Step 2, the shifted cubic and its tangent, including the triple root. -/
theorem tangent (r s t X : ℚ) :
    (X+r^2)*(X+s^2)*(X+t^2) =
      X^3+((r+s+t)^2-2*S r s t)*X^2+
      ((S r s t)^2-2*(r+s+t)*(r*s*t))*X+(r*s*t)^2 ∧
    (X+r^2)*(X+s^2)*(X+t^2)-(L r s t X)^2=X*(X-S r s t)^2 := by
  unfold L S
  constructor <;> ring

/-- The curve `y^2=(x-e)(x-f)(x-g)`, multiplied out for `e+f+g=0`; see `eqn`. -/
def E (e f g : ℚ) : Affine ℚ := ⟨0,0,0,e*f+e*g+f*g,-e*f*g⟩

lemma eqn {e f g u v : ℚ} (sum : e+f+g=0) :
    (E e f g).Equation u v ↔ v^2=(u-e)*(u-f)*(u-g) := by
  simp [equation_iff,E]
  rw [show (u-e)*(u-f)*(u-g) = u^3+(e*f+e*g+f*g)*u+ -(e*f*g) by linear_combination -u^2*sum]

/-- Step 2, constructing an actual half of the affine point. -/
theorem half {x y e f g : ℚ} (sum : e+f+g=0) (ef : e ≠ f) (eg : e ≠ g) (fg : f ≠ g)
    (P : (E e f g).Nonsingular x y)
    (h : IsSquare (x-e)) (i : IsSquare (x-f)) (j : IsSquare (x-g)) :
    ∃ Q : (E e f g).Point, Q+Q=Point.some x y P := by
  have eqn (u v : ℚ) := eqn (u:=u) (v:=v) sum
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

/-- Step 3, odd valuations are supported on root differences. -/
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

/-- The group of the nonzero rational numbers modulo squares. -/
abbrev K := ℚˣ ⧸ (powMonoidHom 2 : ℚˣ →* ℚˣ).range

lemma twice (k : K) : k*k=1 := by
  obtain ⟨u,rfl⟩ := QuotientGroup.mk_surjective k
  rw [← QuotientGroup.mk_mul,QuotientGroup.eq_one_iff]
  exact ⟨u,by simp [sq]⟩

/-- The class of a rational number, with the unused value `1` at zero. -/
def cls (q : ℚ) : K := if h : q=0 then 1 else ((Units.mk0 q h : ℚˣ) : K)

lemma cls_mul {q r : ℚ} (hq : q ≠ 0) (hr : r ≠ 0) : cls (q*r)=cls q*cls r := by
  simp only [cls,hq,hr,mul_ne_zero hq hr,dite_false]
  rw [← QuotientGroup.mk_mul]
  congr 1
  ext; simp

lemma cls_one {q : ℚ} (hq : q ≠ 0) : cls q=1 ↔ IsSquare q := by
  simp only [cls,hq,dite_false]
  rw [QuotientGroup.eq_one_iff]
  constructor
  · rintro ⟨u,hu⟩
    exact ⟨u,by simpa [sq] using (congrArg Units.val hu).symm⟩
  · rintro ⟨r,hr⟩
    have nr : r ≠ 0 := by rintro rfl; exact hq (by simpa using hr)
    exact ⟨Units.mk0 r nr,by ext; simp [sq,hr]⟩

variable {e f g : ℚ}

/-- One component of `phi`: the class of `x-e`, and at `x=e` the class of `(e-f)(e-g)`. -/
def comp (ef : e ≠ f) (eg : e ≠ g) (x : ℚ) : K :=
  if h : x=e then
    ((Units.mk0 ((e-f)*(e-g)) (mul_ne_zero (sub_ne_zero.mpr ef) (sub_ne_zero.mpr eg)) : ℚˣ) : K)
  else ((Units.mk0 (x-e) (sub_ne_zero.mpr h) : ℚˣ) : K)

lemma comp_self (ef : e ≠ f) (eg : e ≠ g) : comp ef eg e=cls ((e-f)*(e-g)) := by
  simp [comp,cls,sub_ne_zero.mpr ef,sub_ne_zero.mpr eg]

lemma comp_ne (ef : e ≠ f) (eg : e ≠ g) {x : ℚ} (h : x ≠ e) : comp ef eg x=cls (x-e) := by
  simp [comp,cls,h,sub_ne_zero.mpr h]

/-- The map of nt.elliptic.descent. -/
def phi (ef : e ≠ f) (eg : e ≠ g) (fg : f ≠ g) : (E e f g).Point → K × K × K
  | .zero => 1
  | .some x _ _ => (comp ef eg x,comp fg ef.symm x,comp eg.symm fg.symm x)

/-- The product of the three components is trivial at a root. -/
lemma triviallyRoot (ef : e ≠ f) (eg : e ≠ g) (fg : f ≠ g) :
    comp ef eg e*comp fg ef.symm e*comp eg.symm fg.symm e=1 := by
  rw [comp_self,comp_ne _ _ ef,comp_ne _ _ eg,
    cls_mul (sub_ne_zero.mpr ef) (sub_ne_zero.mpr eg)]
  rw [mul_assoc]
  exact twice _

/-- The product of the three components is trivial at each affine point. -/
lemma trivially (ef : e ≠ f) (eg : e ≠ g) (fg : f ≠ g) {x y : ℚ}
    (h : y^2=(x-e)*(x-f)*(x-g)) :
    comp ef eg x*comp fg ef.symm x*comp eg.symm fg.symm x=1 := by
  by_cases xe : x=e
  · subst xe; exact triviallyRoot ef eg fg
  by_cases xf : x=f
  · subst xf
    rw [← triviallyRoot fg ef.symm eg.symm]; ac_rfl
  by_cases xg : x=g
  · subst xg
    rw [← triviallyRoot eg.symm fg.symm ef]; ac_rfl
  have ne := sub_ne_zero.mpr xe
  have nf := sub_ne_zero.mpr xf
  have ng := sub_ne_zero.mpr xg
  rw [comp_ne _ _ xe,comp_ne _ _ xf,comp_ne _ _ xg,← cls_mul ne nf,
    ← cls_mul (mul_ne_zero ne nf) ng,cls_one (mul_ne_zero (mul_ne_zero ne nf) ng)]
  exact ⟨y,by rw [← h,sq]⟩

/-- Step 1, no point of the line is `(e,0)`. -/
lemma generic (ef : e ≠ f) (eg : e ≠ g) {l m x y z : ℚ}
    (fac : ∀ t : ℚ, (t-e)*(t-f)*(t-g)-(l*t+m)^2=(t-x)*(t-y)*(t-z))
    (hx : x ≠ e) (hy : y ≠ e) (hz : z ≠ e) :
    comp ef eg x*comp ef eg y*comp ef eg z=1 := by
  have nx := sub_ne_zero.mpr hx
  have ny := sub_ne_zero.mpr hy
  have nz := sub_ne_zero.mpr hz
  rw [comp_ne _ _ hx,comp_ne _ _ hy,comp_ne _ _ hz,← cls_mul nx ny,
    ← cls_mul (mul_ne_zero nx ny) nz,cls_one (mul_ne_zero (mul_ne_zero nx ny) nz)]
  exact ⟨l*e+m,by rw [lineProduct e f g l m x y z fac,sq]⟩

/-- Step 1, the axis `y=0`. -/
lemma axis (ef : e ≠ f) (eg : e ≠ g) :
    comp ef eg e*comp ef eg f*comp ef eg g=1 := by
  have a := sub_ne_zero.mpr ef
  have b := sub_ne_zero.mpr eg
  have c := sub_ne_zero.mpr ef.symm
  have d := sub_ne_zero.mpr eg.symm
  rw [comp_self,comp_ne _ _ ef.symm,comp_ne _ _ eg.symm,← cls_mul (mul_ne_zero a b) c,
    ← cls_mul (mul_ne_zero (mul_ne_zero a b) c) d,
    cls_one (mul_ne_zero (mul_ne_zero (mul_ne_zero a b) c) d)]
  exact ⟨(e-f)*(e-g),by ring⟩

/-- Step 1, two different roots occur on the line, so the line is the axis. -/
lemma twoRoots (ef : e ≠ f) (eg : e ≠ g) (fg : f ≠ g) {l m x y z r s : ℚ}
    (fac : ∀ t : ℚ, (t-e)*(t-f)*(t-g)-(l*t+m)^2=(t-x)*(t-y)*(t-z))
    (rs : r ≠ s) (hr : l*r+m=0) (hs : l*s+m=0) :
    comp ef eg x*comp ef eg y*comp ef eg z=1 := by
  have hl : l=0 := by
    have : l*(r-s)=0 := by linear_combination hr-hs
    exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr rs)
  have hm : m=0 := by simpa [hl] using hr
  subst hl hm
  have hit (t : ℚ) (h : (t-e)*(t-f)*(t-g)=0) : t=x ∨ t=y ∨ t=z := by
    have k := fac t
    rw [h] at k
    simpa [sub_eq_zero,or_assoc] using k.symm
  have he := hit e (by ring)
  have hf := hit f (by ring)
  have hg := hit g (by ring)
  rcases he with a|a|a <;> rcases hf with b|b|b <;> rcases hg with c|c|c <;>
    first
    | exact absurd (a.trans b.symm) ef
    | exact absurd (a.trans c.symm) eg
    | exact absurd (b.trans c.symm) fg
    | (rw [← a,← b,← c]; refine Eq.trans ?_ (axis ef eg); ac_rfl)

/-- Step 1, one component for the three points of a line. The other two components
enter because the product of all three is trivial. -/
theorem lineClaim (ef : e ≠ f) (eg : e ≠ g) (fg : f ≠ g) {l m x y z : ℚ}
    (fac : ∀ t : ℚ, (t-e)*(t-f)*(t-g)-(l*t+m)^2=(t-x)*(t-y)*(t-z)) :
    comp ef eg x*comp ef eg y*comp ef eg z=1 := by
  have on (t : ℚ) (h : t=x ∨ t=y ∨ t=z) : (l*t+m)^2=(t-e)*(t-f)*(t-g) := by
    have k := fac t
    have : (t-x)*(t-y)*(t-z)=0 := by simpa [sub_eq_zero,or_assoc] using h
    linear_combination -k-this
  have zero (t : ℚ) (h : t=x ∨ t=y ∨ t=z) (r : (t-e)*(t-f)*(t-g)=0) : l*t+m=0 :=
    pow_eq_zero_iff two_ne_zero |>.mp ((on t h).trans r)
  by_cases he : e=x ∨ e=y ∨ e=z
  swap
  · push Not at he
    exact generic ef eg fac he.1.symm he.2.1.symm he.2.2.symm
  by_cases hf : f=x ∨ f=y ∨ f=z
  · exact twoRoots ef eg fg fac ef (zero e he (by ring)) (zero f hf (by ring))
  by_cases hg : g=x ∨ g=y ∨ g=z
  · exact twoRoots ef eg fg fac eg (zero e he (by ring)) (zero g hg (by ring))
  push Not at hf hg
  have F := generic fg ef.symm (l:=l) (m:=m) (x:=x) (y:=y) (z:=z)
    (fun t => by rw [← fac]; ring) hf.1.symm hf.2.1.symm hf.2.2.symm
  have G := generic eg.symm fg.symm (l:=l) (m:=m) (x:=x) (y:=y) (z:=z)
    (fun t => by rw [← fac]; ring) hg.1.symm hg.2.1.symm hg.2.2.symm
  have X := trivially ef eg fg (on x (by simp))
  have Y := trivially ef eg fg (on y (by simp))
  have Z := trivially ef eg fg (on z (by simp))
  calc _ = (comp ef eg x*comp ef eg y*comp ef eg z)*
        (comp fg ef.symm x*comp fg ef.symm y*comp fg ef.symm z)*
        (comp eg.symm fg.symm x*comp eg.symm fg.symm y*comp eg.symm fg.symm z) := by
          rw [F,G,mul_one,mul_one]
    _ = (comp ef eg x*comp fg ef.symm x*comp eg.symm fg.symm x)*
        (comp ef eg y*comp fg ef.symm y*comp eg.symm fg.symm y)*
        (comp ef eg z*comp fg ef.symm z*comp eg.symm fg.symm z) := by ac_rfl
    _ = 1 := by rw [X,Y,Z,mul_one,mul_one]

/-- Step 1, the line through two points, or the tangent, and its third point. -/
lemma lineFactor (sum : e+f+g=0) {x y u v : ℚ} (P : (E e f g).Equation x y)
    (Q : (E e f g).Equation u v) (h : ¬(x=u ∧ y=(E e f g).negY u v)) :
    ∃ l m : ℚ, ∀ t : ℚ, (t-e)*(t-f)*(t-g)-(l*t+m)^2=
      (t-x)*(t-u)*(t-(E e f g).addX x u ((E e f g).slope x u y v)) := by
  refine ⟨(E e f g).slope x u y v,y-(E e f g).slope x u y v*x,fun t => ?_⟩
  have k := congrArg (Polynomial.eval t) (addPolynomial_slope P Q h)
  rw [addPolynomial_eq] at k
  generalize (E e f g).slope x u y v=l at k ⊢
  simp [Cubic.toPoly,E,addX] at k ⊢
  linear_combination -k-t^2*sum

/-- Step 1. The map is a homomorphism. -/
theorem additive (sum : e+f+g=0) (ef : e ≠ f) (eg : e ≠ g) (fg : f ≠ g)
    (P Q : (E e f g).Point) :
    phi ef eg fg (P+Q)=phi ef eg fg P*phi ef eg fg Q := by
  have o : phi ef eg fg 0=1 := rfl
  rcases P with _|⟨x,y,hP⟩
  · change phi ef eg fg (0+Q)=phi ef eg fg 0*_
    rw [zero_add,o,one_mul]
  rcases Q with _|⟨u,v,hQ⟩
  · change phi ef eg fg (_+0)=_*phi ef eg fg 0
    rw [add_zero,o,mul_one]
  by_cases h : x=u ∧ y=(E e f g).negY u v
  · rw [Point.add_of_Y_eq h.1 h.2,o]
    obtain ⟨rfl,-⟩ := h
    simp only [phi,Prod.mk_mul_mk,twice]
    rfl
  obtain ⟨l,m,fac⟩ := lineFactor sum hP.1 hQ.1 h
  have flip {a b c : K} (h : a*b*c=1) : c=a*b := by
    rw [← mul_one (a*b),← twice c,← mul_assoc,h,one_mul]
  rw [Point.add_some h]
  simp only [phi,Prod.mk_mul_mk]
  exact Prod.ext (flip (lineClaim ef eg fg fac)) (Prod.ext
    (flip (lineClaim fg ef.symm eg.symm (l:=l) (m:=m) fun t => by rw [← fac]; ring))
    (flip (lineClaim eg.symm fg.symm ef (l:=l) (m:=m) fun t => by rw [← fac]; ring)))

/-- Step 2. The kernel consists of the doubles. -/
theorem kernel (sum : e+f+g=0) (ef : e ≠ f) (eg : e ≠ g) (fg : f ≠ g)
    (P : (E e f g).Point) : phi ef eg fg P=1 ↔ ∃ Q, 2•Q=P := by
  constructor
  · intro h
    rcases P with _|⟨x,y,hP⟩
    · exact ⟨0,by simp; rfl⟩
    simp only [phi,Prod.mk_eq_one] at h
    have square {a b c : ℚ} (ab : a ≠ b) (ac : a ≠ c) (k : comp ab ac x=1) :
        IsSquare (x-a) := by
      by_cases xa : x=a
      · exact ⟨0,by rw [xa]; ring⟩
      · rwa [comp_ne _ _ xa,cls_one (sub_ne_zero.mpr xa)] at k
    obtain ⟨Q,hQ⟩ := half sum ef eg fg hP (square _ _ h.1) (square _ _ h.2.1)
      (square _ _ h.2.2)
    exact ⟨Q,by rw [two_nsmul,hQ]⟩
  · rintro ⟨Q,rfl⟩
    rw [two_nsmul,additive sum]
    exact Prod.ext (twice _) (Prod.ext (twice _) (twice _))

/-- Step 3, part (a) of nt.elliptic.reduction for all primes together. -/
lemma lowest {x y : ℚ} {a b : ℤ} (h : y^2=x^3+a*x+b) :
    ∃ d : ℕ, d ≠ 0 ∧ x.den=d^2 ∧ y.den=d^3 := by
  have val (p : ℕ) [Fact p.Prime] (q : ℚ) :
      (padicValRat p q<0 → (multiplicity p q.den:ℤ)= -padicValRat p q) ∧
      (0 ≤ padicValRat p q → multiplicity p q.den=0) := by
    have d : padicValRat p q=padicValInt p q.num-multiplicity p q.den := rfl
    have z : multiplicity p q.den=0 ∨ padicValInt p q.num=0 := by
      by_contra! k
      have a := dvd_of_one_le_multiplicity (Nat.one_le_iff_ne_zero.mpr k.1)
      have b := dvd_of_one_le_multiplicity (Nat.one_le_iff_ne_zero.mpr k.2)
      exact Nat.not_coprime_of_dvd_of_dvd (Fact.out : p.Prime).one_lt b a q.reduced
    omega
  have key : x.den^3=y.den^2 := by
    refine (Nat.eq_iff_prime_multiplicity_eq _ _ (by simp) (by simp)).mpr fun p hp => ?_
    have := Fact.mk hp
    rw [Nat.multiplicity_pow,Nat.multiplicity_pow]
    by_cases neg : padicValRat p x<0
    · obtain ⟨s,hs,vx,vy,-⟩ := Reduction.denominators h neg
      have := (val p x).1 neg
      have := (val p y).1 (by omega)
      omega
    · have zx := (val p x).2 (by omega)
      rw [zx,(val p y).2 ?_]
      by_contra! ny
      have ny0 : y ≠ 0 := by rintro rfl; simp at ny
      have hx : Reduction.High p 0 x := Or.inr (by omega)
      have := ((hx.mul (hx.mul hx)).add ((Reduction.High.int a).mul hx)).add
        (Reduction.High.int (p:=p) b)
      rw [show x*(x*x)+a*x+b=y^2 by rw [h]; ring] at this
      rcases this with k|k
      · exact ny0 (pow_eq_zero_iff two_ne_zero |>.mp k)
      · rw [padicValRat.pow] at k
        push_cast at k
        omega
  have dv : x.den ∣ y.den := by
    rw [← Nat.pow_dvd_pow_iff two_ne_zero,← key]
    exact pow_dvd_pow _ (by norm_num)
  obtain ⟨d,hd⟩ := dv
  have two : x.den=d^2 := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos x.den_pos 2)
    rw [← mul_pow,← hd,← key]; ring
  refine ⟨d,?_,two,by rw [hd,two]; ring⟩
  rintro rfl
  exact x.den_ne_zero (by simp [two])

/-- The classes given by a sign and a set of primes that divide `D`. -/
def classes (D : ℕ) : Set K :=
  (fun z : ℤ × Finset ℕ => cls ((z.1*∏ p ∈ z.2,(p:ℤ) : ℤ):ℚ)) ''
    (({1,-1} : Set ℤ) ×ˢ (D.primeFactors.powerset : Set (Finset ℕ)))

lemma classes_finite (D : ℕ) : (classes D).Finite :=
  ((Set.toFinite _).prod (Finset.finite_toSet _)).image _

lemma mem_classes {D z : ℤ} (hD : D ≠ 0) (hz : z ≠ 0)
    (h : ∀ p : ℕ, p.Prime → Odd (padicValInt p z) → (p:ℤ) ∣ D) :
    cls z ∈ classes D.natAbs := by
  obtain ⟨b,a,hab,free⟩ := exists_sq_mul_squarefree z.natAbs
  have nab : b^2*a ≠ 0 := hab ▸ Int.natAbs_ne_zero.mpr hz
  have nb : b ≠ 0 := by rintro rfl; simp at nab
  have na : a ≠ 0 := by rintro rfl; simp at nab
  refine ⟨(z.sign,a.primeFactors),⟨?_,?_⟩,?_⟩
  · rcases lt_or_gt_of_ne hz with k|k
    · simp [Int.sign_eq_neg_one_of_neg k]
    · simp [Int.sign_eq_one_of_pos k]
  · simp only [Finset.coe_powerset,Set.mem_preimage,Set.mem_powerset_iff,Finset.coe_subset]
    intro p hp
    have pp := Nat.prime_of_mem_primeFactors hp
    have := Fact.mk pp
    have one : multiplicity p a=1 := by
      rw [← Nat.factorization_def a pp]
      exact le_antisymm (free.natFactorization_le_one p)
        (pp.factorization_pos_of_dvd na (Nat.dvd_of_mem_primeFactors hp))
    refine Nat.mem_primeFactors.mpr ⟨pp,Int.natCast_dvd.mp (h p pp ?_),Int.natAbs_ne_zero.mpr hD⟩
    rw [padicValInt,← hab,Nat.multiplicity_mul (pow_ne_zero 2 nb) na,Nat.multiplicity_pow,one]
    exact ⟨_,rfl⟩
  · have hs : ((z.sign*(a:ℤ) : ℤ):ℚ) ≠ 0 := by
      exact_mod_cast mul_ne_zero (mt Int.sign_eq_zero_iff_zero.mp hz) (Int.natCast_ne_zero.mpr na)
    have bq : (b:ℚ) ≠ 0 := by exact_mod_cast nb
    have e : (z:ℚ)=((b:ℚ)*b)*((z.sign*(a:ℤ) : ℤ):ℚ) := by
      have : z=((b:ℤ)*b)*(z.sign*a) := by
        conv_lhs => rw [← Int.sign_mul_natAbs z,← hab]
        push_cast; ring
      exact_mod_cast this
    have p : ∏ p ∈ a.primeFactors,(p:ℤ)=a := by
      rw [← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree free]
    simp only [p]
    rw [e,cls_mul (mul_ne_zero bq bq) hs,cls_mul bq bq,twice,one_mul]

/-- Step 3, one component at a point with `y ≠ 0`. -/
lemma support_class {i j k : ℤ} (sum : i+j+k=0) (ij : (i:ℚ) ≠ j) (ik : (i:ℚ) ≠ k)
    (jk : (j:ℚ) ≠ k) {x y : ℚ} (h : y^2=(x-i)*(x-j)*(x-k)) (hy : y ≠ 0) :
    comp ij ik x ∈ classes ((i-j)*(i-k)*(j-k)).natAbs := by
  have sq' : (i:ℚ)+j+k=0 := by exact_mod_cast sum
  obtain ⟨d,nd,dx,dy⟩ := lowest (x:=x) (y:=y) (a:=i*j+i*k+j*k) (b:= -(i*j*k)) (by
    push_cast; linear_combination h-x^2*sq')
  have dq : (d:ℚ) ≠ 0 := by exact_mod_cast nd
  have ex : x*(d:ℚ)^2=x.num := by
    have := Rat.mul_den_eq_num x
    rw [dx] at this; exact_mod_cast this
  have ey : y*(d:ℚ)^3=y.num := by
    have := Rat.mul_den_eq_num y
    rw [dy] at this; exact_mod_cast this
  have prod : y.num^2=(x.num-i*(d:ℤ)^2)*(x.num-j*(d:ℤ)^2)*(x.num-k*(d:ℤ)^2) := by
    have : (y.num:ℚ)^2=(x.num-i*(d:ℚ)^2)*(x.num-j*(d:ℚ)^2)*(x.num-k*(d:ℚ)^2) := by
      rw [← ex,← ey]; linear_combination (d:ℚ)^6*h
    exact_mod_cast this
  have cop : IsCoprime x.num (d:ℤ) := by
    have := x.isCoprime_num_den
    rw [dx] at this
    push_cast at this
    exact (IsCoprime.pow_right_iff (by norm_num)).mp this
  have nn : y.num ≠ 0 := Rat.num_ne_zero.mpr hy
  have nz : x.num-i*(d:ℤ)^2 ≠ 0 := by
    intro z; rw [z] at prod; exact nn (by simpa using prod)
  have xi : x ≠ i := by rintro rfl; exact hy (by simpa using h)
  have D : (i-j)*(i-k)*(j-k) ≠ 0 := by
    have a : i ≠ j := by exact_mod_cast ij
    have b : i ≠ k := by exact_mod_cast ik
    have c : j ≠ k := by exact_mod_cast jk
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr a) (sub_ne_zero.mpr b)) (sub_ne_zero.mpr c)
  have same : comp ij ik x=cls ((x.num-i*(d:ℤ)^2 : ℤ):ℚ) := by
    rw [comp_ne _ _ xi,show ((x.num-i*(d:ℤ)^2 : ℤ):ℚ)=(x-i)*(d*d) by
      push_cast; rw [← ex]; ring,cls_mul (sub_ne_zero.mpr xi) (mul_ne_zero dq dq),
      cls_mul dq dq,twice,mul_one]
  rw [same]
  refine mem_classes D nz fun p hp odd => ?_
  have := Fact.mk hp
  rcases support cop nn prod odd with a|a
  · exact (a.mul_right _).mul_right _
  · exact (a.mul_left _).mul_right _

/-- Step 3. The image is finite. -/
theorem image {i j k : ℤ} (sum : i+j+k=0) (ij : (i:ℚ) ≠ j) (ik : (i:ℚ) ≠ k)
    (jk : (j:ℚ) ≠ k) : (Set.range (phi ij ik jk)).Finite := by
  let C := classes ((i-j)*(i-k)*(j-k)).natAbs
  let v (x : ℚ) := (comp ij ik x,comp jk ij.symm x,comp ik.symm jk.symm x)
  have fin : (({1} ∪ v '' {(i:ℚ),(j:ℚ),(k:ℚ)}) ∪ C ×ˢ (C ×ˢ C)).Finite :=
    ((Set.finite_singleton _).union ((Set.toFinite _).image _)).union
      ((classes_finite _).prod ((classes_finite _).prod (classes_finite _)))
  refine fin.subset ?_
  rintro _ ⟨_|⟨x,y,hP⟩,rfl⟩
  · exact Or.inl (Or.inl rfl)
  have h := (eqn (by exact_mod_cast sum)).mp hP.1
  by_cases hy : y=0
  · refine Or.inl (Or.inr ⟨x,?_,rfl⟩)
    rw [hy] at h
    simpa [sub_eq_zero,or_assoc] using h.symm
  · refine Or.inr ⟨support_class sum ij ik jk h hy,?_,?_⟩
    · have := support_class (i:=j) (j:=k) (k:=i) (by omega) jk ij.symm ik.symm
        (h.trans (by ring)) hy
      rwa [show ((j-k)*(j-i)*(k-i)).natAbs=((i-j)*(i-k)*(j-k)).natAbs by
        congr 1; ring] at this
    · have := support_class (i:=k) (j:=i) (k:=j) (by omega) ik.symm jk.symm ij
        (h.trans (by ring)) hy
      rwa [show ((k-i)*(k-j)*(i-j)).natAbs=((i-j)*(i-k)*(j-k)).natAbs by
        congr 1; ring] at this

/-- nt.elliptic.descent.proof. For different integers `i,j,k` with the sum zero, the map
`phi` on the rational points of `y^2=(x-i)(x-j)(x-k)` is a homomorphism, its kernel
is the group of the doubles, its image is finite, and so is the group modulo doubles. -/
theorem descent {i j k : ℤ} (sum : i+j+k=0) (ij : (i:ℚ) ≠ j) (ik : (i:ℚ) ≠ k)
    (jk : (j:ℚ) ≠ k) :
    (∀ x y : ℚ, (E i j k).Equation x y ↔ y^2=(x-i)*(x-j)*(x-k)) ∧
    (∀ P Q, phi ij ik jk (P+Q)=phi ij ik jk P*phi ij ik jk Q) ∧
    (∀ P, phi ij ik jk P=1 ↔ ∃ Q, 2•Q=P) ∧
    (Set.range (phi ij ik jk)).Finite ∧
    Finite ((E i j k).Point ⧸ (nsmulAddMonoidHom 2 : (E i j k).Point →+ _).range) := by
  have s : (i:ℚ)+j+k=0 := by exact_mod_cast sum
  have hom := additive s ij ik jk
  have ker := kernel s ij ik jk
  have fin := image sum ij ik jk
  refine ⟨fun _ _ => eqn s,hom,ker,fin,?_⟩
  have := fin.to_subtype
  refine Finite.of_injective (β := Set.range (phi ij ik jk))
    (Quotient.lift (fun P => ⟨phi ij ik jk P,P,rfl⟩) ?_) ?_
  · intro P Q h
    obtain ⟨R,hR⟩ := QuotientAddGroup.leftRel_apply.mp h
    have hQ : Q=P+2•R := by
      rw [show 2•R= -P+Q from hR]; abel
    apply Subtype.ext
    change phi ij ik jk P=phi ij ik jk Q
    rw [hQ,hom,(ker _).mpr ⟨R,rfl⟩,mul_one]
  · intro a b
    refine Quotient.inductionOn₂ a b fun P Q h => ?_
    have h : phi ij ik jk P=phi ij ik jk Q := congrArg Subtype.val h
    apply QuotientAddGroup.eq.mpr
    have t : phi ij ik jk (P+Q)=1 := by
      rw [hom,h]
      exact Prod.ext (twice _) (Prod.ext (twice _) (twice _))
    obtain ⟨R,hR⟩ := (ker _).mp t
    exact ⟨R-P,by
      change 2•(R-P)= -P+Q
      rw [nsmul_sub,hR,two_nsmul]; abel⟩

end Arche.Lessons.EllipticCurves.Descent
