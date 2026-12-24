import Arche.Lessons.EllipticCurves.Descent
import Arche.Lessons.EllipticCurves.TwoTorsion
import Arche.Lessons.EllipticCurves.Reduction
import Arche.Lessons.EllipticCurves.Torsion

/-! The descent homomorphism `P ↦ x(P) - e` to the square classes for `y² = (x-e)(x-f)(x-g)`
with `e+f+g=0`, its kernel, the possible classes for integral roots, and Mordell's theorem.
Prerequisites of `nt.elliptic.rank` and of its examples. -/
namespace Arche.Lessons.EllipticCurves.Shared
open WeierstrassCurve Affine Descent

/-- The square classes of nonzero rational numbers. -/
abbrev Sq := ℚˣ ⧸ (powMonoidHom 2 : ℚˣ →* ℚˣ).range

/-- The class of a rational number; the class of `0` is never used. -/
noncomputable def cls (q : ℚ) : Sq := if h : q = 0 then 1 else QuotientGroup.mk (Units.mk0 q h)

lemma cls_mul {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) : cls (a*b) = cls a * cls b := by
  simp only [cls, ha, hb, mul_ne_zero ha hb, dite_false, Units.mk0_mul, QuotientGroup.mk_mul]

lemma cls_eq_one {a : ℚ} (ha : a ≠ 0) : cls a = 1 ↔ IsSquare a := by
  simp only [cls, ha, dite_false, QuotientGroup.eq_one_iff]
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨u, ?_⟩
    have := congrArg Units.val hu
    simpa [sq] using this.symm
  · rintro ⟨r, hr⟩
    have h : r ≠ 0 := by rintro rfl; simp at hr; exact ha hr
    exact ⟨Units.mk0 r h, Units.ext (by simp [hr, sq])⟩

lemma cls_self (a : ℚ) : cls a * cls a = 1 := by
  by_cases h : a = 0
  · simp [cls, h]
  rw [← cls_mul h h, cls_eq_one (mul_ne_zero h h)]
  exact ⟨a, rfl⟩

lemma cls_eq {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) : cls a = cls b ↔ IsSquare (a*b) := by
  rw [← cls_eq_one (mul_ne_zero ha hb), cls_mul ha hb]
  constructor
  · intro h; rw [h, cls_self]
  · intro h; rw [← mul_one (cls a), ← cls_self b, ← mul_assoc, h, one_mul]

variable {e f g : ℚ}

/-- The representative `x - e`, with the exceptional value at the root `e`. -/
def val {W : Affine ℚ} (e f g : ℚ) : W.Point → ℚ
  | .zero => 1
  | .some x _ _ => if x = e then (e-f)*(e-g) else x-e

lemma val_zero {W : Affine ℚ} : val e f g (0 : W.Point) = 1 := rfl
lemma val_some {W : Affine ℚ} {x y : ℚ} (h : W.Nonsingular x y) :
    val e f g (Point.some x y h) = if x = e then (e-f)*(e-g) else x-e := rfl

/-- The roots are different and have the sum `0`. -/
def Split (e f g : ℚ) : Prop := e+f+g=0 ∧ e ≠ f ∧ e ≠ g ∧ f ≠ g

lemma eqn {x y : ℚ} (sum : e+f+g=0) : (E e f g).Equation x y ↔ y^2=(x-e)*(x-f)*(x-g) := by
  simp [equation_iff,E]
  rw [show (x-e)*(x-f)*(x-g) = x^3+(e*f+e*g+f*g)*x+ -(e*f*g) by linear_combination -x^2*sum]

lemma val_ne {W : Affine ℚ} (ef : e ≠ f) (eg : e ≠ g) (P : W.Point) : val e f g P ≠ 0 := by
  cases P with
  | zero => exact one_ne_zero
  | some x y h =>
    rw [val_some]
    split_ifs with k
    · exact mul_ne_zero (sub_ne_zero.mpr ef) (sub_ne_zero.mpr eg)
    · exact sub_ne_zero.mpr k

/-- Three points on one line: the product of the three values is a square, also at the root. -/
lemma onLine {x y z l m : ℚ} (ef : e ≠ f) (eg : e ≠ g)
    (fac : ∀ t : ℚ, (t-e)*(t-f)*(t-g)-(l*t+m)^2=(t-x)*(t-y)*(t-z)) :
    IsSquare ((if x = e then (e-f)*(e-g) else x-e)*(if y = e then (e-f)*(e-g) else y-e)*
      (if z = e then (e-f)*(e-g) else z-e)) := by
  have root (h : l*e+m=0) {u v : ℚ} (hu : ∀ t : ℚ, (t-x)*(t-y)*(t-z)=(t-e)*(t-u)*(t-v)) :
      (e-f)*(e-g)=(e-u)*(e-v) := by
    -- divide the identity by `t - e` and take `t = e`
    have a := fac (e+1)
    have b := fac (e-1)
    rw [hu] at a b
    have m0 : m = -l*e := by linear_combination h
    rw [m0] at a b
    linear_combination (a - b)/2
  have at0 := lineProduct e f g l m x y z fac
  have ne : (e-f)*(e-g) ≠ 0 := mul_ne_zero (sub_ne_zero.mpr ef) (sub_ne_zero.mpr eg)
  by_cases hx : x = e
  · have h0 : l*e+m=0 := by rw [hx] at at0; exact sq_eq_zero_iff.mp (by rw [← at0]; ring)
    have k := root h0 (u:=y) (v:=z) (fun t => by rw [hx])
    have hy : y ≠ e := by rintro rfl; exact ne (by rw [k]; ring)
    have hz : z ≠ e := by rintro rfl; exact ne (by rw [k]; ring)
    simp only [hx,hy,hz,ite_true,ite_false]
    exact ⟨(y-e)*(z-e), by rw [k]; ring⟩
  by_cases hy : y = e
  · have h0 : l*e+m=0 := by rw [hy] at at0; exact sq_eq_zero_iff.mp (by rw [← at0]; ring)
    have k := root h0 (u:=x) (v:=z) (fun t => by rw [hy]; ring)
    have hz : z ≠ e := by rintro rfl; exact ne (by rw [k]; ring)
    simp only [hx,hy,hz,ite_true,ite_false]
    exact ⟨(x-e)*(z-e), by rw [k]; ring⟩
  by_cases hz : z = e
  · have h0 : l*e+m=0 := by rw [hz] at at0; exact sq_eq_zero_iff.mp (by rw [← at0]; ring)
    have k := root h0 (u:=x) (v:=y) (fun t => by rw [hz]; ring)
    simp only [hx,hy,hz,ite_true,ite_false]
    exact ⟨(x-e)*(y-e), by rw [k]; ring⟩
  simp only [hx,hy,hz,ite_false]
  exact ⟨l*e+m, by rw [at0]; ring⟩

/-- The slope of the chord, or of the tangent. -/
def chordSlope (e f g x y z w : ℚ) : ℚ :=
  if x=z then (3*x^2+(e*f+e*g+f*g))/(2*y) else (y-w)/(x-z)

lemma chordFac {x y z w : ℚ} (sum : e+f+g=0) (p : y^2=(x-e)*(x-f)*(x-g))
    (q : w^2=(z-e)*(z-f)*(z-g)) (c : ¬(x=z ∧ y = -w)) (t : ℚ) :
    (t-e)*(t-f)*(t-g)-(chordSlope e f g x y z w*t+(y-chordSlope e f g x y z w*x))^2 =
      (t-x)*(t-z)*(t-(chordSlope e f g x y z w^2-x-z)) := by
  by_cases xz : x = z
  · subst xz
    have yw : y = w := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (p.trans q.symm) with r|r
      · exact r
      · exact absurd ⟨rfl,r⟩ c
    have y0 : y ≠ 0 := by rintro rfl; exact c ⟨rfl, by rw [← yw, neg_zero]⟩
    have d : 2*y*chordSlope e f g x y x w = 3*x^2+(e*f+e*g+f*g) := by
      rw [chordSlope, ite_eq_left rfl]; field_simp
    generalize chordSlope e f g x y x w = l at d ⊢
    linear_combination -p - (t-x)*d + (x^2-t^2)*sum
  · have n := sub_ne_zero.mpr xz
    have d : (x-z)*chordSlope e f g x y z w = y-w := by
      rw [chordSlope, ite_eq_right xz]; field_simp
    generalize chordSlope e f g x y z w = l at d ⊢
    apply mul_left_cancel₀ n
    linear_combination -(t-z)*p + (t-x)*q - (t-x)*(w+y-l*(x-z))*d +
      ((t-z)*x^2-(t-x)*z^2-(x-z)*t^2)*sum

/-- The value is multiplicative up to squares. -/
lemma val_add (sum : e+f+g=0) (ef : e ≠ f) (eg : e ≠ g) (P Q : (E e f g).Point) :
    IsSquare (val e f g P * val e f g Q * val e f g (P+Q)) := by
  cases P with
  | zero => rw [← Point.zero_def, zero_add, val_zero]; exact ⟨val e f g Q, by ring⟩
  | some x y h =>
  cases Q with
  | zero => rw [← Point.zero_def, add_zero, val_zero]; exact ⟨val e f g (.some x y h), by ring⟩
  | some z w k =>
  by_cases c : x=z ∧ y = -w
  · obtain ⟨rfl,rfl⟩ := c
    have := TwoTorsion.vertical (a := e*f+e*g+f*g) (b := -e*f*g) k h
    rw [add_comm, show Point.some x w k + Point.some x (-w) h = 0 from this]
    rw [val_zero, val_some, val_some]; exact ⟨_, mul_one _⟩
  obtain ⟨H,s⟩ := TwoTorsion.chord (a := e*f+e*g+f*g) (b := -e*f*g) h k c
  have p := (eqn sum).mp h.1
  have q := (eqn sum).mp k.1
  have s' : Point.some x y h + Point.some z w k = Point.some (chordSlope e f g x y z w^2-x-z)
    (-(chordSlope e f g x y z w*(chordSlope e f g x y z w^2-x-z-x)+y)) H := s
  rw [s']
  exact onLine ef eg (chordFac sum p q c)

variable {W : Affine ℚ}

/-- The descent homomorphism attached to the root `e`. -/
noncomputable def phi (hW : W = E e f g) (s : Split e f g) : W.Point →+ Additive Sq :=
  AddMonoidHom.mk' (fun P => Additive.ofMul (cls (val e f g P))) (by
    subst hW
    intro P Q
    have h := val_add s.1 s.2.1 s.2.2.1 P Q
    have nP := val_ne (W := E e f g) s.2.1 s.2.2.1 P
    have nQ := val_ne (W := E e f g) s.2.1 s.2.2.1 Q
    rw [← ofMul_mul, ← cls_mul nP nQ]
    congr 1
    rw [mul_comm] at h
    exact (cls_eq (val_ne s.2.1 s.2.2.1 _) (mul_ne_zero nP nQ)).mpr h)

lemma phi_apply (hW : W = E e f g) (s : Split e f g) (P : W.Point) :
    phi hW s P = Additive.ofMul (cls (val e f g P)) := rfl

lemma Split.rot (s : Split e f g) : Split g e f :=
  ⟨by linarith [s.1], s.2.2.1.symm, s.2.2.2.symm, s.2.1⟩

lemma E_rot : E e f g = E g e f := by unfold E; congr 1 <;> ring

/-- The pair of the classes at `e` and at `g`; it determines the third class. -/
noncomputable def Phi (hW : W = E e f g) (s : Split e f g) :
    W.Point →+ Additive Sq × Additive Sq :=
  (phi hW s).prod (phi (hW.trans E_rot) s.rot)

/-- A point whose classes at `e` and `g` are trivial is a double. -/
lemma double_of_Phi (hW : W = E e f g) (s : Split e f g) (P : W.Point) (h : Phi hW s P = 0) :
    ∃ Q, Q+Q=P := by
  subst hW
  have h1 : IsSquare (val e f g P) :=
    (cls_eq_one (val_ne s.2.1 s.2.2.1 P)).mp (congrArg (fun z => z.1.toMul) h)
  have h2 : IsSquare (val g e f P) :=
    (cls_eq_one (val_ne s.rot.2.1 s.rot.2.2.1 P)).mp (congrArg (fun z => z.2.toMul) h)
  cases P with
  | zero => exact ⟨0, zero_add _⟩
  | some x y H =>
  rw [val_some] at h1 h2
  have p := (eqn s.1).mp H.1
  obtain ⟨sum,ef,eg,fg⟩ := s
  have quot {a b c : ℚ} (ha : IsSquare a) (hc : IsSquare c) (a0 : a ≠ 0) (e : a*b=c) :
      IsSquare b := by
    rw [show b = c/a by field_simp; linarith]; exact hc.div ha
  apply half sum ef eg fg H
  · by_cases k : x = e
    · rw [k, sub_self]; exact IsSquare.zero
    · rwa [ite_eq_right k] at h1
  · by_cases k : x = e
    · have n : x ≠ g := k ▸ eg
      rw [ite_eq_left k] at h1; rw [ite_eq_right n, k] at h2
      rw [k]
      exact quot h2 h1 (sub_ne_zero.mpr eg) (by ring)
    · by_cases l : x = g
      · rw [ite_eq_right k, l] at h1; rw [ite_eq_left l] at h2
        rw [l]
        exact quot h1 h2 (sub_ne_zero.mpr eg.symm) (by ring)
      · rw [ite_eq_right k] at h1; rw [ite_eq_right l] at h2
        exact quot (h1.mul h2) (c := y^2) ⟨y, sq y⟩
          (mul_ne_zero (sub_ne_zero.mpr k) (sub_ne_zero.mpr l)) (by rw [p]; ring)
  · by_cases k : x = g
    · rw [k, sub_self]; exact IsSquare.zero
    · rwa [ite_eq_right k] at h2

/-- nt.elliptic.descent, the kernel of the pair of classes consists of the doubles. -/
lemma ker_Phi (hW : W = E e f g) (s : Split e f g) :
    (Phi hW s).ker = (nsmulAddMonoidHom (α := W.Point) 2).range := by
  ext P
  constructor
  · intro h
    obtain ⟨Q,hQ⟩ := double_of_Phi hW s P h
    exact ⟨Q, by simpa [two_nsmul] using hQ⟩
  · rintro ⟨Q,rfl⟩
    rw [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply, map_nsmul, two_nsmul]
    exact Prod.ext (cls_self _) (cls_self _)

/-- nt.elliptic.reduction, the form of the coordinates: `x = m/d²` in lowest terms, and
`m-ed²`, `m-fd²`, `m-gd²` have a square as their product. -/
lemma coords {e f g : ℤ} (sum : e+f+g=0) {x y : ℚ} (p : y^2=(x-e)*(x-f)*(x-g)) :
    ∃ m d n : ℤ, 0 < d ∧ IsCoprime m d ∧ x = m/d^2 ∧ y = n/d^3 ∧
      n^2=(m-e*d^2)*(m-f*d^2)*(m-g*d^2) := by
  have sq' : IsSquare x.den := by
    refine Nat.isSquare_iff_even_factorization.mpr fun q hq => ?_
    have : Fact q.Prime := ⟨hq⟩
    rw [Nat.factorization_def _ hq]
    by_cases h : q ∣ x.den
    · have nd : ¬ q ∣ x.num.natAbs := fun k =>
        hq.not_dvd_one (x.reduced ▸ Nat.dvd_gcd k h : q ∣ 1)
      have v : padicValRat q x = -(multiplicity q x.den : ℤ) := by
        rw [padicValRat_def, padicValInt, multiplicity_eq_zero_of_not_dvd nd]; simp
      have pos : 0 < multiplicity q x.den :=
        Nat.pos_of_ne_zero (dvd_iff_multiplicity_ne_zero x.den_ne_zero |>.mp h)
      have sumQ : (e:ℚ)+f+g=0 := by exact_mod_cast sum
      obtain ⟨s,-,hs,-⟩ := Reduction.denominators (p:=q) (x:=x) (y:=y) (a:=e*f+e*g+f*g)
        (b:=-e*f*g) (by push_cast; linear_combination p - x^2*sumQ) (by omega)
      exact (Int.even_natCast _).mp ⟨s, by omega⟩
    · rw [multiplicity_eq_zero_of_not_dvd h]; exact Even.zero
  obtain ⟨d,hd⟩ := sq'
  have d0 : d ≠ 0 := by rintro rfl; exact x.den_ne_zero hd
  have dq : (d:ℚ) ≠ 0 := by exact_mod_cast d0
  have hx : x = x.num/(d:ℚ)^2 := by
    conv_lhs => rw [← x.num_div_den, hd]
    push_cast; ring
  have key : (y*d^3)^2 = ((x.num-e*d^2)*(x.num-f*d^2)*(x.num-g*d^2) : ℤ) := by
    push_cast
    generalize (x.num:ℚ) = m at hx
    rw [mul_pow, p, hx]
    field_simp
  obtain ⟨n,hn⟩ := (Torsion.squareTest _).mp ⟨_,key⟩
  refine ⟨x.num,d,n,by exact_mod_cast Nat.pos_of_ne_zero d0,?_,by exact_mod_cast hx,?_,?_⟩
  · rw [Int.isCoprime_iff_gcd_eq_one]
    exact Nat.Coprime.coprime_dvd_right ⟨d,hd⟩ x.reduced
  · push_cast; rw [← hn]; field_simp
  · rw [hn] at key; exact_mod_cast key

/-- nt.elliptic.descent, a prime with an odd exponent in the value divides a difference of roots. -/
lemma odd_support {e f g : ℤ} (sum : e+f+g=0) (hW : W = E e f g)
    (P : W.Point) {p : ℕ} (hp : p.Prime) (odd : Odd (padicValRat p (val e f g P))) :
    (p:ℤ) ∣ e-f ∨ (p:ℤ) ∣ e-g := by
  subst hW
  have : Fact p.Prime := ⟨hp⟩
  have int {z : ℤ} (h : Odd (padicValRat p z)) : (p:ℤ) ∣ z := by
    by_contra n
    rw [padicValRat.of_int, padicValInt.eq_zero_of_not_dvd n] at h
    simp at h
  have prime := Nat.prime_iff_prime_int.mp hp
  cases P with
  | zero => rw [← Point.zero_def, val_zero] at odd; simp at odd
  | some x y H =>
  have q := (eqn (by exact_mod_cast sum)).mp H.1
  rw [val_some] at odd
  split_ifs at odd with k
  · exact prime.dvd_or_dvd (int (by exact_mod_cast odd))
  by_cases xf : x = f
  · left
    rw [xf] at odd
    exact (dvd_sub_comm).mp (int (z := f-e) (by exact_mod_cast odd))
  by_cases xg : x = g
  · right
    rw [xg] at odd
    exact (dvd_sub_comm).mp (int (z := g-e) (by exact_mod_cast odd))
  obtain ⟨m,d,n,d0,cop,hx,hy,prod⟩ := coords sum q
  have dq : (d:ℚ) ≠ 0 := by exact_mod_cast d0.ne'
  have n0 : n ≠ 0 := by
    rintro rfl
    rw [show y = 0 by rw [hy]; simp] at q
    have := mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr k) (sub_ne_zero.mpr xf)) (sub_ne_zero.mpr xg)
    exact this (by rw [← q]; ring)
  have m0 : (((m-e*d^2 : ℤ)) : ℚ) ≠ 0 := by
    intro h; apply k; rw [hx]; push_cast at h; field_simp; linear_combination h
  refine support cop n0 prod ?_
  rw [show x-e = ((m-e*d^2 : ℤ) : ℚ)/(d:ℚ)^2 by rw [hx]; push_cast; field_simp,
    padicValRat.div m0 (pow_ne_zero 2 dq), padicValRat.pow, padicValRat.of_int] at odd
  have : Odd ((padicValInt p (m-e*d^2) : ℤ)) := by
    obtain ⟨r,hr⟩ := odd
    push_cast at hr
    exact ⟨r+padicValRat p (d:ℚ), by linear_combination hr⟩
  exact (Int.odd_natCast _).mp this

/-- A rational number whose odd exponents are supported in `N` has a squarefree
representative that divides `N`, of the same sign. -/
lemma representative {q : ℚ} (hq : q ≠ 0) {N : ℤ}
    (h : ∀ p : ℕ, p.Prime → Odd (padicValRat p q) → (p:ℤ) ∣ N) :
    ∃ b : ℤ, b ∣ N ∧ Squarefree b ∧ IsSquare (q*b) := by
  obtain ⟨c,a,hac,ha⟩ := exists_sq_mul_squarefree (q.num.natAbs*q.den)
  have nz : q.num.natAbs*q.den ≠ 0 :=
    mul_ne_zero (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hq)) q.den_ne_zero
  have a0 : a ≠ 0 := by rintro rfl; exact nz (by rw [← hac, mul_zero])
  have c0 : c ≠ 0 := by rintro rfl; exact nz (by rw [← hac]; simp)
  have aq : (a:ℚ) ≠ 0 := by exact_mod_cast a0
  have cq : (c:ℚ) ≠ 0 := by exact_mod_cast c0
  have dq : (q.den:ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have abs : |q| = a*(c/q.den)^2 := by
    have e : (q.num.natAbs:ℚ)*q.den = c^2*a := by exact_mod_cast hac.symm
    have : |q| = q.num.natAbs/q.den := by
      conv_lhs => rw [← q.num_div_den]
      rw [abs_div, Nat.abs_cast, Nat.cast_natAbs, Int.cast_abs]
    rw [this]; field_simp; linear_combination e
  have hN : (a:ℤ) ∣ N := by
    rw [Int.natCast_dvd, ← Nat.prod_primeFactors_of_squarefree ha]
    refine Finset.prod_primes_dvd _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).prime)
      fun p hp => ?_
    have pp := Nat.prime_of_mem_primeFactors hp
    have : Fact p.Prime := ⟨pp⟩
    refine Int.natCast_dvd.mp (h p pp ?_)
    have one : multiplicity p a = 1 := by
      rw [← Nat.factorization_def _ pp]
      have u := (Nat.squarefree_iff_factorization_le_one a0).mp ha p
      have := (pp.dvd_iff_one_le_factorization a0).mp (Nat.dvd_of_mem_primeFactors hp)
      omega
    have v : padicValRat p q = padicValRat p |q| := by
      rcases abs_choice q with r|r <;> rw [r]
      rw [padicValRat.neg]
    rw [v, abs, padicValRat.mul aq (pow_ne_zero 2 (div_ne_zero cq dq)), padicValRat.pow,
      padicValRat.of_nat, one]
    exact ⟨padicValRat p (c/q.den), by push_cast; ring⟩
  rcases abs_choice q with r|r
  · refine ⟨a,hN,Int.squarefree_natCast.mpr ha,a*(c/q.den),?_⟩
    have := r.symm.trans abs
    push_cast; linear_combination (a:ℚ)*this
  · refine ⟨-a,(neg_dvd).mpr hN,(Associated.squarefree_iff (Associated.neg_left (Associated.refl _))).mpr
      (Int.squarefree_natCast.mpr ha),a*(c/q.den),?_⟩
    have : q = -(a*(c/q.den)^2) := by linarith
    push_cast; linear_combination (-(a:ℚ))*this

lemma Split.ofInt {e f g : ℤ} (sum : e+f+g=0) (ef : e ≠ f) (eg : e ≠ g) (fg : f ≠ g) :
    Split (e:ℚ) f g :=
  ⟨by exact_mod_cast sum, by exact_mod_cast ef, by exact_mod_cast eg, by exact_mod_cast fg⟩

lemma elliptic (hW : W = E e f g) (s : Split e f g) : W.IsElliptic := by
  subst hW
  obtain ⟨sum,ef,eg,fg⟩ := s
  refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
  have : (E e f g).Δ = 16*((e-f)*(e-g)*(f-g))^2 := by
    simp only [E, WeierstrassCurve.Δ, b₂, b₄, b₆, b₈]
    rw [show g = -e-f by linarith]
    ring
  rw [this]
  exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero
    (sub_ne_zero.mpr ef) (sub_ne_zero.mpr eg)) (sub_ne_zero.mpr fg)))

/-- nt.elliptic.descent, finitely many classes for integral roots. -/
lemma finite_range {e f g : ℤ} (hW : W = E e f g) (s : Split (e:ℚ) f g) :
    (Set.range (Phi hW s)).Finite := by
  have sum : e+f+g=0 := by exact_mod_cast s.1
  have one {e f g : ℤ} (hW : W = E e f g) (s : Split (e:ℚ) f g) (sum : e+f+g=0) (P : W.Point) :
      ∃ b ∈ {b : ℤ | b ∣ (e-f)*(e-g)}, phi hW s P = Additive.ofMul (cls b) := by
    have n := val_ne (W:=W) s.2.1 s.2.2.1 P
    obtain ⟨b,hb,hs,sq⟩ := representative n (N := (e-f)*(e-g)) fun p hp o =>
      (odd_support sum hW P hp o).elim (dvd_mul_of_dvd_left · _) (dvd_mul_of_dvd_right · _)
    exact ⟨b,hb,congrArg Additive.ofMul ((cls_eq n (by exact_mod_cast hs.ne_zero)).mpr sq)⟩
  have fin {e f g : ℤ} (s : Split (e:ℚ) f g) : {b : ℤ | b ∣ (e-f)*(e-g)}.Finite := by
    have h : (e-f)*(e-g) ≠ 0 := mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast s.2.1))
      (sub_ne_zero.mpr (by exact_mod_cast s.2.2.1))
    refine (Set.finite_Icc (-|(e-f)*(e-g)|) |(e-f)*(e-g)|).subset fun b hb => ?_
    exact abs_le.mp (Int.le_of_dvd (abs_pos.mpr h) ((abs_dvd_abs _ _).mpr hb))
  refine (((fin s).image fun b : ℤ => Additive.ofMul (cls b)).prod
    ((fin s.rot).image fun b : ℤ => Additive.ofMul (cls b))).subset ?_
  rintro _ ⟨P,rfl⟩
  obtain ⟨b,hb,h⟩ := one hW s sum P
  obtain ⟨c,hc,k⟩ := one (hW.trans E_rot) s.rot (by linarith) P
  exact ⟨⟨b,hb,h.symm⟩,⟨c,hc,k.symm⟩⟩

/-- nt.elliptic.mordell for integral roots: the descent gives finitely many classes modulo
doubles, and the height of Mathlib finishes. -/
theorem mordell {e f g : ℤ} (hW : W = E e f g) (s : Split (e:ℚ) f g) : AddGroup.FG W.Point := by
  have := elliptic hW s
  have : Finite (Phi hW s).range := (finite_range hW s).to_subtype
  have fin : (Phi hW s).ker.FiniteIndex := inferInstance
  rw [ker_Phi] at fin
  obtain ⟨C,hC⟩ := approx_parallelogram_law W
  exact AddCommGroup.fg_of_descent' (h := Point.naiveHeight) fin
    (fun P => by rw [P.naiveHeight_eq_logHeight]; exact Height.logHeight_nonneg _) hC

end Arche.Lessons.EllipticCurves.Shared
