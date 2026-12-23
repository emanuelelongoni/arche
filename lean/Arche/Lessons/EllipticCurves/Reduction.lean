import Arche.Lessons.EllipticCurves.Line
namespace Arche.Lessons.EllipticCurves.Reduction
open WeierstrassCurve Affine TwoTorsion
variable {p : ℕ} [Fact p.Prime]

lemma dominant {q r : ℚ} (hq : q ≠ 0) (lt : padicValRat p q < padicValRat p r) :
    q+r ≠ 0 ∧ padicValRat p (q+r) = padicValRat p q := by
  have n : q+r ≠ 0 := by
    intro e
    rw [eq_neg_of_add_eq_zero_left e, padicValRat.neg] at lt
    exact lt_irrefl _ lt
  refine ⟨n,?_⟩
  by_cases hr : r=0
  · simp [hr]
  exact padicValRat.add_eq_of_lt n hq hr lt

/-- nt.elliptic.reduction.proof (a), including the valuations in the new chart. -/
theorem denominators {x y : ℚ} {a b : ℤ} (e : y^2=x^3+a*x+b)
    (hx : padicValRat p x < 0) :
    ∃ s : ℤ, 1 ≤ s ∧ padicValRat p x = -2*s ∧ padicValRat p y = -3*s ∧
      padicValRat p (x/y)=s ∧ padicValRat p (1/y)=3*s ∧
      1/y=(x/y)^3+a*(x/y)*(1/y)^2+b*(1/y)^3 := by
  have nx : x ≠ 0 := by rintro rfl; simp at hx
  have low : padicValRat p (x^3) = 3*padicValRat p x := by rw [padicValRat.pow]; norm_num
  have mid : padicValRat p (x^3) < padicValRat p (a*x) := by
    rw [low]
    by_cases ha : (a:ℚ)=0
    · simp [ha]; omega
    rw [padicValRat.mul ha nx, padicValRat.of_int]
    omega
  obtain ⟨nn,he⟩ := dominant (pow_ne_zero 3 nx) mid
  have last : padicValRat p (x^3+a*x) < padicValRat p b := by
    rw [he,low,padicValRat.of_int]
    omega
  obtain ⟨ny,hy⟩ := dominant nn last
  rw [← e] at ny hy
  rw [padicValRat.pow, he, low] at hy
  norm_num at hy
  have yn : y ≠ 0 := fun h => ny (by simp [h])
  refine ⟨padicValRat p x - padicValRat p y, by omega, by omega, by omega,
    padicValRat.div nx yn, ?_, ?_⟩
  · rw [padicValRat.div one_ne_zero yn]
    simp
    omega
  · field_simp
    linear_combination e

/-- nt.elliptic.reduction.proof step 2, the divided difference before cancellation. -/
theorem secant {a b t u w z : ℚ} (h : w=t^3+a*t*w^2+b*w^3)
    (k : z=u^3+a*u*z^2+b*z^3) :
    (w-z)*(1-a*u*(w+z)-b*(w^2+w*z+z^2))=(t-u)*(t^2+t*u+u^2+a*w^2) := by
  linear_combination h-k

/-- nt.elliptic.reduction.proof step 2, coefficients after inserting the line. -/
theorem line (a b l m t : ℚ) :
    t^3+a*t*(l*t+m)^2+b*(l*t+m)^3-(l*t+m) =
    (1+a*l^2+b*l^3)*t^3+(2*a*l*m+3*b*l^2*m)*t^2+
      (a*m^2+3*b*l*m^2-l)*t+(b*m^3-m) := by ring

-- padicValRat assigns zero to zero, so include zero explicitly.
def High (p : ℕ) (n : ℤ) (q : ℚ) : Prop := q=0 ∨ n ≤ padicValRat p q

variable {n m : ℤ} {q z : ℚ}
omit [Fact p.Prime] in
lemma High.lower (h : High p n q) (e : m ≤ n) : High p m q :=
  h.imp_right (le_trans e)

lemma High.mul (h : High p n q) (k : High p m z) : High p (n+m) (q*z) := by
  by_cases a : q=0
  · exact Or.inl (by rw [a,zero_mul])
  by_cases b : z=0
  · exact Or.inl (by rw [b,mul_zero])
  right
  rw [padicValRat.mul a b]
  exact add_le_add (h.resolve_left a) (k.resolve_left b)

lemma High.add (h : High p n q) (k : High p n z) : High p n (q+z) := by
  rcases h with rfl|h
  · rwa [zero_add]
  rcases k with rfl|k
  · rw [add_zero]; exact Or.inr h
  by_cases e : q+z=0
  · exact Or.inl e
  exact Or.inr ((le_min h k).trans (padicValRat.min_le_padicValRat_add e))

omit [Fact p.Prime] in
lemma High.neg (h : High p n q) : High p n (-q) := by
  simpa [High,padicValRat.neg] using h

omit [Fact p.Prime] in
lemma High.int (a : ℤ) : High p 0 a :=
  Or.inr (by rw [padicValRat.of_int]; omega)

lemma High.unit (h : High p n q) (hn : 0<n) :
    1+q ≠ 0 ∧ padicValRat p (1+q)=0 := by
  rcases h with rfl|h
  · simp
  simpa using dominant (p:=p) (q:=1) (r:=q) one_ne_zero (by simpa using hn.trans_le h)

lemma High.divide (h : High p n q) (k : High p m z) (hm : 0 < m) :
    High p n (q/(1+z)) := by
  rcases h with rfl|h
  · exact Or.inl (zero_div _)
  by_cases e : q=0
  · exact Or.inl (by rw [e,zero_div])
  right
  rwa [padicValRat.div e (k.unit hm).1,(k.unit hm).2,sub_zero]

/-- nt.elliptic.reduction.proof step 2, slope, intercept and Vieta bounds
for the divided difference, also specialised to a repeated point. -/
theorem bounds (a b : ℤ) {r : ℤ} (hr : 1 ≤ r) {t u w v : ℚ}
    (ht : High p r t) (hu : High p r u) (hw : High p (3*r) w) (hv : High p (3*r) v) :
    let D := 1-a*u*(w+v)-b*(w^2+w*v+v^2)
    let l := (t^2+t*u+u^2+a*w^2)/D
    let c := w-l*t
    let B := 1+a*l^2+b*l^3
    let S := -(2*a*l*c+3*b*l^2*c)/B
    D ≠ 0 ∧ High p (2*r) l ∧ High p (3*r) c ∧ B ≠ 0 ∧ High p (5*r) S ∧
      High p r (S-t-u) ∧ High p (3*r) (l*(S-t-u)+c) := by
  intro D l c B S
  have ha := High.int (p:=p) a
  have hb := High.int (p:=p) b
  have ww := hw.mul hw
  have vv := hv.mul hv
  have den := (((ha.mul hu).mul (hw.add hv)).neg).add
    ((hb.mul ((ww.add (hw.mul hv)).add vv)).neg.lower (by omega))
  have de : D=1+(-(a*u*(w+v)) + -(b*(w*w+w*v+v*v))) := by unfold D; ring
  have hl : High p (2*r) l := by
    unfold l
    rw [de,sq,sq,sq]
    exact (((((ht.mul ht).add (ht.mul hu)).add (hu.mul hu)).add
      ((ha.mul ww).lower (by omega))).divide den (by omega)).lower (by omega)
  have hc : High p (3*r) c := by
    unfold c
    rw [sub_eq_add_neg]
    exact hw.add (((hl.mul ht).neg).lower (by omega))
  have ll := hl.mul hl
  have lead := (ha.mul ll).add ((hb.mul (ll.mul hl)).lower (by omega))
  have be : B=1+(a*(l*l)+b*(l*l*l)) := by unfold B; ring
  have hs : High p (5*r) S := by
    unfold S
    rw [be,sq]
    have h2 : High p 0 2 := by exact_mod_cast (High.int (p:=p) 2)
    have h3 : High p 0 3 := by exact_mod_cast (High.int (p:=p) 3)
    have first := ((h2.mul ha).mul hl).mul hc
    have second := ((h3.mul hb).mul ll).mul hc
    exact (((first.add (second.lower (by omega))).neg.divide lead (by omega))).lower (by omega)
  have third : High p r (S-t-u) := by
    rw [sub_eq_add_neg,sub_eq_add_neg]
    exact ((hs.lower (by omega)).add ht.neg).add hu.neg
  exact ⟨de.symm ▸ (den.unit (by omega)).1,hl,hc,be.symm ▸ (lead.unit (by omega)).1,
    hs,third,((hl.mul third).lower (by omega)).add hc⟩

/-- nt.elliptic.reduction.proof step 2. The line `y=mx+c` of the group law is
the line `w=lt+n` of the new chart: its slope is the divided difference, it
misses the origin, the third point is finite in the chart, and inserting the
line in the equation gives the sum of the three roots. -/
theorem chartLine {a b x y z w u v m c : ℚ} (hy : y ≠ 0) (hw : w ≠ 0)
    (f : y^2=x^3+a*x+b) (g : w^2=z^3+a*z+b)
    (ly : y=m*x+c) (lw : w=m*z+c) (lv : v=m*u+c)
    (e1 : x+z+u=m^2) (e2 : x*z+x*u+z*u=a-2*m*c) (e3 : x*z*u=c^2-b)
    (tan : x=z → y=w ∧ y ≠ 0 ∧ m*(2*y)=3*x^2+a) :
    let D := 1-a*(z/w)*(1/y+1/w)-b*((1/y)^2+1/y*(1/w)+(1/w)^2)
    let l := ((x/y)^2+x/y*(z/w)+(z/w)^2+a*(1/y)^2)/D
    let n := 1/y-l*(x/y)
    let B := 1+a*l^2+b*l^3
    D ≠ 0 → B ≠ 0 → v ≠ 0 ∧ 1/v=l*(u/v)+n ∧
      x/y+z/w+u/v = -(2*a*l*n+3*b*l^2*n)/B := by
  intro D l n B hD hB
  have chart {x y : ℚ} (hy : y ≠ 0) (f : y^2=x^3+a*x+b) :
      1/y=(x/y)^3+a*(x/y)*(1/y)^2+b*(1/y)^3 := by
    field_simp; linear_combination f
  have sec := secant (chart hy f) (chart hw g)
  have onx : m*(x/y)+c*(1/y)=1 := by field_simp; exact ly.symm
  have onz : m*(z/w)+c*(1/w)=1 := by field_simp; exact lw.symm
  -- the slope in the chart
  have key : c ≠ 0 ∧ -m = c*l := by
    have goal : c ≠ 0 ∧ -m*D = c*((x/y)^2+x/y*(z/w)+(z/w)^2+a*(1/y)^2) := by
      by_cases q : x/y=z/w
      · -- equal first coordinates force equal points
        have ww : 1/y=1/w := by
          have t : (1/y-1/w)*D=0 := by rw [sec,q,sub_self,zero_mul]
          exact sub_eq_zero.mp ((mul_eq_zero.mp t).resolve_right hD)
        have yw : y=w := by simpa using ww
        have xz : x=z := by rw [yw] at q; exact (div_left_inj₀ hw).mp q
        subst yw; subst xz
        obtain ⟨-,-,me⟩ := tan rfl
        have dy : y^2*D=y^2-2*a*x-3*b := by unfold D; field_simp; ring
        have ny : y^2*((x/y)^2+x/y*(x/y)+(x/y)^2+a*(1/y)^2)=3*x^2+a := by field_simp; ring
        have hc : c ≠ 0 := by
          intro h0
          apply mul_ne_zero (pow_ne_zero 2 hy) hD
          rw [dy]
          linear_combination 3*f-x*me-2*y*ly-2*y*h0
        refine ⟨hc,mul_left_cancel₀ (pow_ne_zero 2 hy) ?_⟩
        rw [mul_left_comm,dy,mul_left_comm,ny]
        linear_combination -3*m*f+y*me+(3*x^2+a)*ly
      · have hc : c ≠ 0 := by
          rintro rfl
          have hm : m ≠ 0 := by rintro rfl; simp at onx
          exact q (mul_left_cancel₀ hm (by linear_combination onx-onz))
        refine ⟨hc,mul_left_cancel₀ (sub_ne_zero.mpr q) ?_⟩
        change (1/y-1/w)*D=_ at sec
        linear_combination c*sec-D*(onx-onz)
    refine ⟨goal.1,?_⟩
    unfold l
    rw [← mul_div_assoc,← goal.2,mul_div_cancel_right₀ _ hD]
  obtain ⟨hc,lm⟩ := key
  have hl : l = -m/c := by rw [lm,mul_div_cancel_left₀ _ hc]
  have hn : n = 1/c := by
    unfold n
    rw [hl]
    field_simp
    linear_combination -ly
  -- product of the three second coordinates is the leading coefficient
  have lead : c^3*B=y*w*v := by
    unfold B
    rw [hl,ly,lw,lv]
    field_simp
    linear_combination -(m^2*c)*e2-m^3*e3-m*c^2*e1
  have hv : v ≠ 0 := by
    rintro rfl
    exact mul_ne_zero (pow_ne_zero 3 hc) hB (by rw [lead,mul_zero])
  refine ⟨hv,?_,?_⟩
  · rw [hl,hn]
    field_simp
    linear_combination -lv
  · rw [eq_div_iff hB]
    apply mul_left_cancel₀ (pow_ne_zero 3 hc)
    have : c^3*((x/y+z/w+u/v)*B)=x*w*v+z*y*v+u*y*w := by
      rw [mul_left_comm,lead]; field_simp
    rw [this,hl,hn,ly,lw,lv]
    field_simp
    linear_combination 3*m^2*e3+2*m*c*e2+c^2*e1

variable {a b : ℤ}

/-- The first coordinate `t=x/y` near infinity, with `t(O)=0`. -/
def T : (E (a:ℚ) b).Point → ℚ
  | .zero => 0
  | .some x y _ => x/y

/-- Membership in `E_r`: the point is `O`, or `v(x)=-2s`, `v(y)=-3s` with `s ≥ r`. -/
def Near (p : ℕ) (r : ℤ) : (E (a:ℚ) b).Point → Prop
  | .zero => True
  | .some x y _ => ∃ s : ℤ, r ≤ s ∧ padicValRat p x = -2*s ∧ padicValRat p y = -3*s

omit [Fact p.Prime] in
lemma minus (r : ℤ) (P : (E (a:ℚ) b).Point) : T (-P) = -T P ∧ (Near p r P → Near p r (-P)) := by
  cases P with
  | zero => exact ⟨by change (0:ℚ)= -0; simp, fun h => h⟩
  | some x y h =>
    obtain ⟨H,e⟩ := Line.negate h
    rw [e]
    refine ⟨div_neg _,?_⟩
    rintro ⟨s,hs,hx,hy⟩
    exact ⟨s,hs,hx,by rwa [padicValRat.neg]⟩

/-- The coordinates of a point of `E_r` in the new chart. -/
lemma coordinates {r s : ℤ} (hr : 1 ≤ r) {x y : ℚ} (hs : r ≤ s)
    (hx : padicValRat p x = -2*s) (hy : padicValRat p y = -3*s) :
    x ≠ 0 ∧ y ≠ 0 ∧ High p r (x/y) ∧ High p (3*r) (1/y) := by
  have nx : x ≠ 0 := by rintro rfl; simp at hx; omega
  have ny : y ≠ 0 := by rintro rfl; simp at hy; omega
  refine ⟨nx,ny,Or.inr ?_,Or.inr ?_⟩
  · rw [padicValRat.div nx ny]; omega
  · rw [padicValRat.div one_ne_zero ny]; simp; omega

/-- nt.elliptic.reduction.proof step 2: `P_3` lies in `E_r` and the sum of the
three first coordinates is small. -/
theorem sum {r : ℤ} (hr : 1 ≤ r) {P Q R : (E (a:ℚ) b).Point}
    (hP : Near p r P) (hQ : Near p r Q) (e : P+Q+R=0) :
    Near p r R ∧ High p (5*r) (T P+T Q+T R) := by
  have eR : R = -(P+Q) := (neg_eq_of_add_eq_zero_right e).symm
  cases P with
  | zero =>
    rw [(infinity Q).1] at eR
    subst R
    refine ⟨(minus r Q).2 hQ,Or.inl ?_⟩
    rw [(minus (p:=p) r Q).1]
    change 0+T Q+ -T Q=0
    ring
  | some x y h =>
  cases Q with
  | zero =>
    rw [(infinity _).2] at eR
    subst R
    refine ⟨(minus r _).2 hP,Or.inl ?_⟩
    rw [(minus (p:=p) r _).1]
    change _+0+ -_=(0:ℚ)
    ring
  | some z w k =>
  by_cases op : x=z ∧ y= -w
  · obtain ⟨rfl,rfl⟩ := op
    have t := vertical k h
    rw [add_comm,t,neg_zero] at eR
    subst R
    refine ⟨trivial,Or.inl ?_⟩
    change x/(-w)+x/w+0=0
    rw [div_neg]; ring
  obtain ⟨m,c,u,v,H,s,ly,lw,lv,e1,e2,e3,tan⟩ := Line.third h k op
  obtain rfl : Point.some u v H = R := add_left_cancel (s.trans e.symm)
  obtain ⟨i,hi,xi,yi⟩ := hP
  obtain ⟨j,hj,xj,yj⟩ := hQ
  obtain ⟨-,ny,tP,wP⟩ := coordinates hr hi xi yi
  obtain ⟨-,nw,tQ,wQ⟩ := coordinates hr hj xj yj
  obtain ⟨hD,-,-,hB,hS,ht,hw⟩ := bounds a b hr tP tQ wP wQ
  obtain ⟨nv,wR,sm⟩ := chartLine ny nw (eqn.mp h.1) (eqn.mp k.1) ly lw lv e1 e2 e3 tan hD hB
  have tR : u/v = -(2*a*(((x/y)^2+x/y*(z/w)+(z/w)^2+a*(1/y)^2)/
      (1-a*(z/w)*(1/y+1/w)-b*((1/y)^2+1/y*(1/w)+(1/w)^2)))*
      (1/y-((x/y)^2+x/y*(z/w)+(z/w)^2+a*(1/y)^2)/
      (1-a*(z/w)*(1/y+1/w)-b*((1/y)^2+1/y*(1/w)+(1/w)^2))*(x/y))+
      3*b*(((x/y)^2+x/y*(z/w)+(z/w)^2+a*(1/y)^2)/
      (1-a*(z/w)*(1/y+1/w)-b*((1/y)^2+1/y*(1/w)+(1/w)^2)))^2*
      (1/y-((x/y)^2+x/y*(z/w)+(z/w)^2+a*(1/y)^2)/
      (1-a*(z/w)*(1/y+1/w)-b*((1/y)^2+1/y*(1/w)+(1/w)^2))*(x/y)))/
      (1+a*(((x/y)^2+x/y*(z/w)+(z/w)^2+a*(1/y)^2)/
      (1-a*(z/w)*(1/y+1/w)-b*((1/y)^2+1/y*(1/w)+(1/w)^2)))^2+
      b*(((x/y)^2+x/y*(z/w)+(z/w)^2+a*(1/y)^2)/
      (1-a*(z/w)*(1/y+1/w)-b*((1/y)^2+1/y*(1/w)+(1/w)^2)))^3)-x/y-z/w := by
    linear_combination sm
  rw [← tR,← wR] at hw
  refine ⟨?_,sm.symm ▸ hS⟩
  -- the denominator of `y_3` is divisible by `p^(3r)`, so that of `x_3` is divisible by `p`
  have vy : padicValRat p v ≤ -3*r := by
    have := hw.resolve_left (one_div_ne_zero nv)
    rw [padicValRat.div one_ne_zero nv] at this
    simp at this
    omega
  have q := eqn.mp H.1
  have vx : padicValRat p u < 0 := by
    by_contra! n
    have hu : High p 0 u := Or.inr n
    have : High p 0 (v^2) := by
      rw [q,show u^3+(a:ℚ)*u+b=u*u*u+a*u+b by ring]
      exact ((((hu.mul hu).mul hu).lower (by omega)).add
        (((High.int a).mul hu).lower (by omega))).add (High.int b)
    have := this.resolve_left (pow_ne_zero 2 nv)
    rw [padicValRat.pow] at this
    norm_num at this
    omega
  obtain ⟨l,-,hx,hy,-⟩ := denominators q vx
  exact ⟨l,by omega,hx,hy⟩

/-- nt.elliptic.reduction.proof step 3: `t` is additive modulo `p^(5r)`. -/
theorem additive {r : ℤ} (hr : 1 ≤ r) {P Q : (E (a:ℚ) b).Point}
    (hP : Near p r P) (hQ : Near p r Q) :
    Near p r (P+Q) ∧ High p (5*r) (T (P+Q)-(T P+T Q)) := by
  obtain ⟨n,h⟩ := sum hr hP hQ (add_neg_cancel (P+Q))
  have n' := (minus r _).2 n
  rw [neg_neg] at n'
  refine ⟨n',?_⟩
  rw [(minus (p:=p) r _).1] at h
  convert h.neg using 1
  ring

/-- nt.elliptic.reduction.proof step 4: `t(nP)` is `n t(P)` modulo `p^(5r)`. -/
theorem multiple {r : ℤ} (hr : 1 ≤ r) {P : (E (a:ℚ) b).Point} (hP : Near p r P) (n : ℕ) :
    Near p r (n • P) ∧ High p (5*r) (T (n • P)-n*T P) := by
  induction n with
  | zero =>
    rw [zero_nsmul]
    refine ⟨trivial,Or.inl ?_⟩
    change (0:ℚ)-(0:ℕ)*T P=0
    simp
  | succ n ih =>
    obtain ⟨h,k⟩ := additive hr ih.1 hP
    rw [succ_nsmul]
    refine ⟨h,?_⟩
    convert k.add ih.2 using 1
    push_cast
    ring

/-- nt.elliptic.reduction.proof step 4. -/
theorem infiniteOrder {P : (E (a:ℚ) b).Point} (hP : Near p 1 P)
    (fin : IsOfFinAddOrder P) : P = 0 := by
  by_contra ne
  obtain ⟨l,hl,k,hk⟩ := Nat.exists_prime_and_dvd
    (fun e => ne (AddMonoid.addOrderOf_eq_one_iff.mp e))
  have pos := fin.addOrderOf_pos
  have kill : l • (k • P) = 0 := by
    rw [← mul_smul,← hk,addOrderOf_nsmul_eq_zero]
  have nz : k • P ≠ 0 := by
    intro e
    have d := Nat.le_of_dvd (by
      rcases Nat.eq_zero_or_pos k with h|h
      · rw [hk,h] at pos; omega
      · exact h) (addOrderOf_dvd_of_nsmul_eq_zero e)
    have := hl.two_le
    rw [hk] at d pos
    nlinarith
  have near := (multiple le_rfl hP k).1
  generalize k • P = Q at *
  cases Q with
  | zero => exact nz rfl
  | some x y h =>
    obtain ⟨s,hs,hx,hy⟩ := near
    obtain ⟨nx,ny,-,-⟩ := coordinates le_rfl hs hx hy
    have t := (multiple (r:=s) hs (P:=Point.some x y h) ⟨s,le_rfl,hx,hy⟩ l).2
    rw [kill] at t
    change High p (5*s) (0-l*(x/y)) at t
    have ln : (l:ℚ) ≠ 0 := by exact_mod_cast hl.ne_zero
    have q : x/y ≠ 0 := div_ne_zero nx ny
    have t := t.resolve_left (by rw [zero_sub]; exact neg_ne_zero.mpr (mul_ne_zero ln q))
    rw [zero_sub,padicValRat.neg,padicValRat.mul ln q,padicValRat.div nx ny,
      padicValRat.of_nat] at t
    have small : multiplicity p l ≤ 1 := by
      by_cases e : p=l
      · subst l; exact (Nat.multiplicity_self hl.one_lt).le
      · have : Fact l.Prime := ⟨hl⟩
        exact (multiplicity_primes e).le.trans zero_le_one
    omega

/-- nt.elliptic.reduction.proof, all three parts. -/
theorem reduction (a b : ℤ) (_hd : 4*a^3+27*b^2 ≠ 0) (p : ℕ) [Fact p.Prime] :
    (∀ x y : ℚ, y^2=x^3+a*x+b → padicValRat p x < 0 →
      ∃ s : ℤ, 1 ≤ s ∧ padicValRat p x = -2*s ∧ padicValRat p y = -3*s) ∧
    (∀ r : ℤ, 1 ≤ r → ∃ S : AddSubgroup (E (a:ℚ) b).Point, ∀ P, P ∈ S ↔ Near p r P) ∧
    (∀ P : (E (a:ℚ) b).Point, Near p 1 P → IsOfFinAddOrder P → P = 0) := by
  refine ⟨fun x y e h => ?_,fun r hr => ?_,fun P => infiniteOrder⟩
  · obtain ⟨s,h1,h2,h3,-⟩ := denominators e h
    exact ⟨s,h1,h2,h3⟩
  · exact ⟨{ carrier := {P | Near p r P}
             zero_mem' := trivial
             add_mem' := fun h k => (additive hr h k).1
             neg_mem' := fun {P} h => (minus r P).2 h }, fun _ => Iff.rfl⟩

end Arche.Lessons.EllipticCurves.Reduction
