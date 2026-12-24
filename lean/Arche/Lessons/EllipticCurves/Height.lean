import Arche.Lessons.EllipticCurves.HeightForms
import Arche.Lessons.EllipticCurves.Reduction
import Arche.Lessons.EllipticCurves.TwoTorsion
namespace Arche.Lessons.EllipticCurves.Height
open WeierstrassCurve Affine

def curve (a b : ℤ) : Affine ℚ := ⟨0,0,0,a,b⟩
variable {a b : ℤ}

noncomputable def h : (curve a b).Point → ℝ
  | .zero => 0
  | .some x _ _ => Real.log (max |(x.num : ℝ)| (x.den : ℝ))

lemma fractions (c : ℝ) :
    {x : ℚ | Real.log (max |(x.num : ℝ)| (x.den : ℝ)) ≤ c}.Finite := by
  obtain ⟨N,hN⟩ := exists_nat_gt (Real.exp c)
  refine (((Set.finite_Icc (-(N:ℤ)) N).prod (Set.finite_Iic N)).image
    (fun p : ℤ × ℕ => (p.1 : ℚ) / p.2)).subset ?_
  intro x hx
  have pos : (0:ℝ) < x.den := by exact_mod_cast x.den_pos
  have t := (Real.log_le_iff_le_exp (lt_of_lt_of_le pos (le_max_right _ _))).mp hx
  obtain ⟨m,d⟩ := max_le_iff.mp (t.trans hN.le)
  refine ⟨(x.num,x.den), ⟨?_,?_⟩, Rat.num_div_den x⟩
  · change -(N:ℤ) ≤ x.num ∧ x.num ≤ N
    exact_mod_cast abs_le.mp m
  · change x.den ≤ N
    exact_mod_cast d

def fiber (a b : ℤ) (x : ℚ) : Set (curve a b).Point :=
  {P | ∃ y H, P = Point.some x y H}

lemma twoValues (x : ℚ) : (fiber a b x).Finite := by
  classical
  by_cases e : (fiber a b x).Nonempty
  · obtain ⟨_,y,H,rfl⟩ := e
    have eqn (z : ℚ) (hz : (curve a b).Nonsingular x z) :
        z^2 = x^3+a*x+b := by simpa [equation_iff,curve] using hz.1
    let g (z : ℚ) : (curve a b).Point :=
      if k : (curve a b).Nonsingular x z then .some x z k else 0
    refine (((Set.finite_singleton (-y)).insert y).image g).subset ?_
    rintro _ ⟨z,k,rfl⟩
    exact ⟨z, by simpa using sq_eq_sq_iff_eq_or_eq_neg.mp ((eqn z k).trans (eqn y H).symm), by simp [g,k]⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp e]
    exact Set.finite_empty

/-- nt.elliptic.height.proof, step 1: bounded fractions and their two possible ordinates. -/
theorem finiteHeight (a b : ℤ) (c : ℝ) :
    {P : (curve a b).Point | h P ≤ c}.Finite := by
  refine (((fractions c).biUnion (fun x _ => twoValues (a:=a) (b:=b) x)).insert 0).subset ?_
  intro P hp
  cases P with
  | zero => exact Set.mem_insert _ _
  | some x y H => exact Or.inr (Set.mem_biUnion hp ⟨y,H,rfl⟩)

/-- nt.elliptic.height.proof, step 2: the secant fraction before reduction. -/
theorem translate {x y u v : ℚ} (p : y^2=x^3+a*x+b) (q : v^2=u^3+a*u+b)
    (n : x ≠ u) :
    ((y-v)/(x-u))^2-x-u =
      (u*x^2+(u^2+a)*x+a*u+2*b-2*v*y)/(x-u)^2 := by
  have hn := sub_ne_zero.mpr n
  field_simp
  linear_combination p + q

/-- nt.elliptic.height.proof, step 2: the ordinate estimate. -/
theorem ordinate (A B m d n : ℝ) (p : n^2=m^3+A*m*d^4+B*d^6) :
    let H := max |m| (d^2)
    n^2 ≤ (1+|A|+|B|)*H^3 := by
  intro H
  have hm : |m| ≤ H := le_max_left _ _
  have hd : d^2 ≤ H := le_max_right _ _
  have h0 : 0 ≤ H := (sq_nonneg d).trans hd
  calc
    _ ≤ |m^3+A*m*d^4+B*d^6| := p.le.trans (le_abs_self _)
    _ ≤ |m^3|+|A*m*d^4|+|B*d^6| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ = |m|^3+|A| *|m| *(d^2)^2+|B| *(d^2)^3 := by
      rw [show d^4=(d^2)^2 by ring, show d^6=(d^2)^3 by ring]
      simp [abs_mul,abs_pow]
    _ ≤ H^3+|A| *H*H^2+|B| *H^3 := by gcongr
    _ = _ := by ring

/-- nt.elliptic.height.proof, step 4: the common-divisor calculation. -/
theorem cancellation {m e R u v s t D f g : ℤ} (cop : IsCoprime m e)
    (i : u*f+v*g=R*m^7) (j : s*f+t*g=R*e^7) (df : D ∣ f) (dg : D ∣ g) :
    D ∣ R := by
  have dm : D ∣ R*m^7 := i ▸ dvd_add (dvd_mul_of_dvd_right df _) (dvd_mul_of_dvd_right dg _)
  have de : D ∣ R*e^7 := j ▸ dvd_add (dvd_mul_of_dvd_right df _) (dvd_mul_of_dvd_right dg _)
  obtain ⟨x,y,hxy⟩ := (cop.pow : IsCoprime (m^7) (e^7))
  rw [show R = x*(R*m^7)+y*(R*e^7) by linear_combination -R*hxy]
  exact dvd_add (dvd_mul_of_dvd_right dm _) (dvd_mul_of_dvd_right de _)

/-- The larger of the absolute numerator and the denominator, so that `h = log M`. -/
noncomputable def M (q : ℚ) : ℝ := max |(q.num : ℝ)| (q.den : ℝ)

lemma one_le_M (q : ℚ) : 1 ≤ M q :=
  le_max_of_le_right (by exact_mod_cast q.den_pos)

/-- The two members of a fraction are the reduced ones times the common divisor `D`. -/
lemma reduce {A B : ℤ} (hB : B ≠ 0) {q : ℚ} (hq : q = A/B) :
    ∃ D : ℤ, 1 ≤ |D| ∧ D ∣ A ∧ D ∣ B ∧ max |(A:ℝ)| |(B:ℝ)| = |(D:ℝ)| * M q := by
  obtain ⟨D,hA,hD⟩ := Rat.exists_eq_mul_div_num_and_eq_mul_div_den A hB
  rw [← hq] at hA hD
  have D0 : D ≠ 0 := fun h => hB (by rw [hD,h,zero_mul])
  refine ⟨D, Int.one_le_abs D0, ⟨_,hA⟩, ⟨_,hD⟩, ?_⟩
  have rA : (A:ℝ) = D*q.num := by exact_mod_cast hA
  have rB : (B:ℝ) = D*q.den := by exact_mod_cast hD
  rw [rA, rB, abs_mul, abs_mul, Nat.abs_cast, M, mul_max_of_nonneg _ _ (abs_nonneg _)]

lemma M_le {A B : ℤ} (hB : B ≠ 0) {q : ℚ} (hq : q = A/B) : M q ≤ max |(A:ℝ)| |(B:ℝ)| := by
  obtain ⟨D,hD,-,-,e⟩ := reduce hB hq
  rw [e]
  have : (1:ℝ) ≤ |(D:ℝ)| := by exact_mod_cast hD
  exact le_mul_of_one_le_left (zero_le_one.trans (one_le_M q)) this

/-- Finitely many points can be left out of an upper bound. -/
lemma patch {X : Type*} {S : Set X} (hS : S.Finite) (φ : X → ℝ) (c : ℝ)
    (H : ∀ x, x ∉ S → φ x ≤ c) : ∃ c', ∀ x, φ x ≤ c' := by
  obtain ⟨k,hk⟩ := (hS.image φ).bddAbove
  refine ⟨max c k, fun x => ?_⟩
  by_cases hx : x ∈ S
  · exact le_max_of_le_right (hk ⟨x,hx,rfl⟩)
  · exact le_max_of_le_left (H x hx)

lemma equation {x y : ℚ} (H : (curve a b).Nonsingular x y) : y^2 = x^3+a*x+b := by
  simpa [equation_iff,curve] using H.1

/-- The form of the coordinates, `x = m/d²` and `y = n/d³`, from the exponents in
nt.elliptic.reduction (a). -/
lemma shape {x y : ℚ} (e : y^2=x^3+a*x+b) :
    ∃ (d : ℕ) (n : ℤ), 1 ≤ d ∧ x.den = d^2 ∧ y = n/(d:ℚ)^3 := by
  have even (p : ℕ) (hp : p ∈ x.den.primeFactors) : 2 ∣ x.den.factorization p := by
    have pp := Nat.prime_of_mem_primeFactors hp
    have := Fact.mk pp
    have dv := Nat.dvd_of_mem_primeFactors hp
    have nn : ¬ p ∣ x.num.natAbs := fun h =>
      pp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes x.reduced h dv)
    have v : padicValRat p x = -(x.den.factorization p : ℤ) := by
      rw [padicValRat, padicValInt, multiplicity_eq_zero_of_not_dvd nn,
        Nat.factorization_def _ pp]
      simp
    have pos : 0 < x.den.factorization p := pp.factorization_pos_of_dvd x.den_ne_zero dv
    obtain ⟨s,-,hs,-⟩ := Reduction.denominators (p:=p) e (by rw [v]; omega)
    omega
  let d := ∏ p ∈ x.den.primeFactors, p^(x.den.factorization p/2)
  have hd : x.den = d^2 := by
    rw [← Finset.prod_pow]
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self x.den_ne_zero]
    exact Finset.prod_congr rfl fun p hp => by
      rw [← pow_mul, Nat.div_mul_cancel (even p hp)]
  have d0 : d ≠ 0 := fun h => x.den_ne_zero (by rw [hd,h]; rfl)
  have dq : (d:ℚ) ≠ 0 := by exact_mod_cast d0
  have hx : x*(d:ℚ)^2 = x.num := by
    have := Rat.mul_den_eq_num x
    rwa [hd, Nat.cast_pow] at this
  have sq : (y*(d:ℚ)^3)^2 = ((x.num^3+a*x.num*d^4+b*d^6 : ℤ) : ℚ) := by
    push_cast
    rw [← hx]
    linear_combination (d:ℚ)^6*e
  have den : (y*(d:ℚ)^3).den = 1 := by
    have := congrArg Rat.den sq
    rw [Rat.den_pow, Rat.den_intCast] at this
    exact (pow_eq_one_iff.mp this).resolve_right two_ne_zero
  refine ⟨d, (y*(d:ℚ)^3).num, Nat.one_le_iff_ne_zero.mpr d0, hd, ?_⟩
  rw [Rat.intCast_num_of_den_eq_one den]
  field_simp

/-- The product `nd` is at most a constant times `H²`. -/
lemma product {k d H K : ℝ} (hK : 1 ≤ K) (hH : 1 ≤ H) (hd : d^2 ≤ H) (hk : k^2 ≤ K*H^3) :
    |k*d| ≤ K*H^2 := by
  apply abs_le_of_sq_le_sq _ (by positivity)
  calc
    _ = k^2*d^2 := by ring
    _ ≤ (K*H^3)*H := by gcongr
    _ = K*H^4 := by ring
    _ ≤ K^2*H^4 := by gcongr; nlinarith
    _ = _ := by ring

/-- The members of the secant fraction are at most a constant times `H²`. -/
lemma quadratic {m D w H K : ℝ} (c₁ c₂ c₃ c₄ : ℝ) (hm : |m| ≤ H) (hD : |D| ≤ H)
    (hw : |w| ≤ K*H^2) :
    |c₁*m^2+c₂*(m*D)+c₃*D^2-c₄*w| ≤ (|c₁|+|c₂|+|c₃|+|c₄| *K)*H^2 := by
  have h0 := (abs_nonneg _).trans hm
  calc
    _ ≤ |c₁*m^2|+|c₂*(m*D)|+|c₃*D^2|+|c₄*w| :=
      (abs_sub _ _).trans (add_le_add (abs_add_three _ _ _) le_rfl)
    _ = |c₁| *|m|^2+|c₂| *(|m| *|D|)+|c₃| *|D|^2+|c₄| *|w| := by simp only [abs_mul,abs_pow]
    _ ≤ |c₁| *H^2+|c₂| *(H*H)+|c₃| *H^2+|c₄| *(K*H^2) := by gcongr
    _ = _ := by ring

lemma h_some {x y : ℚ} (H : (curve a b).Nonsingular x y) :
    h (Point.some x y H) = Real.log (M x) := rfl

/-- The first coordinate of a sum with `x ≠ u`. -/
lemma chord {x y u v : ℚ} (H : (curve a b).Nonsingular x y)
    (H₀ : (curve a b).Nonsingular u v) (n : x ≠ u) :
    ∃ (w : ℚ) (H' : (curve a b).Nonsingular (((y-v)/(x-u))^2-x-u) w),
      Point.some x y H + Point.some u v H₀ = Point.some _ w H' := by
  obtain ⟨H',e⟩ := TwoTorsion.chord H H₀ (fun t => n t.1)
  simp only [ite_eq_right n] at H' e
  exact ⟨_,H',e⟩

/-- The first coordinate of a double, from nt.elliptic.two-torsion (b). -/
lemma double {x y : ℚ} (H : (curve a b).Nonsingular x y) (y0 : y ≠ 0) :
    ∃ (w : ℚ) (H' : (curve a b).Nonsingular
        ((x^4-2*a*x^2-8*b*x+a^2)/(4*(x^3+a*x+b))) w),
      Point.some x y H + Point.some x y H = Point.some _ w H' :=
  (TwoTorsion.double two_ne_zero H y0).2

/-- nt.elliptic.height.proof, step 2: numerator and denominator of the secant fraction,
multiplied by `d⁴` and by a fixed integer, are at most a constant times `H²`. -/
theorem secantBound (a b : ℤ) (u v : ℚ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : ℚ, y^2 = x^3+a*x+b → x ≠ u →
      M ((u*x^2+(u^2+a)*x+a*u+2*b-2*v*y)/(x-u)^2) ≤ C*(M x)^2 := by
  obtain ⟨r,s,s0,hu⟩ : ∃ r s : ℤ, (s:ℚ) ≠ 0 ∧ u = r/(s:ℚ) :=
    ⟨u.num, u.den, by exact_mod_cast u.den_ne_zero, (Rat.num_div_den u).symm⟩
  obtain ⟨p,q,q0,hv⟩ : ∃ p q : ℤ, (q:ℚ) ≠ 0 ∧ v = p/(q:ℚ) :=
    ⟨v.num, v.den, by exact_mod_cast v.den_ne_zero, (Rat.num_div_den v).symm⟩
  obtain ⟨K,hK⟩ : ∃ K : ℝ, K = 1+|(a:ℝ)|+|(b:ℝ)| := ⟨_,rfl⟩
  have K1 : 1 ≤ K := by linarith [abs_nonneg (a:ℝ), abs_nonneg (b:ℝ)]
  obtain ⟨C₁,h₁⟩ : ∃ C : ℝ, C = |(q*r*s:ℝ)|+|(q*(r^2+a*s^2):ℝ)|+
      |(q*(a*r*s+2*b*s^2):ℝ)|+|(2*p*s^2:ℝ)| *K := ⟨_,rfl⟩
  obtain ⟨C₂,h₂⟩ : ∃ C : ℝ, C = |(q*s^2:ℝ)|+|(-2*q*r*s:ℝ)|+|(q*r^2:ℝ)|+|(0:ℝ)| *K := ⟨_,rfl⟩
  have c1 : 0 ≤ C₁ := by rw [h₁]; positivity
  have c2 : 0 ≤ C₂ := by rw [h₂]; positivity
  refine ⟨C₁+C₂+1, by positivity, fun x y eq n => ?_⟩
  obtain ⟨d,k,hd,dx,hy⟩ := shape eq
  have d0 : (d:ℚ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hx : x = x.num/(d:ℚ)^2 := by
    conv_lhs => rw [← Rat.num_div_den x, dx, Nat.cast_pow]
  have hM : M x = max |(x.num:ℝ)| ((d:ℝ)^2) := by rw [M,dx,Nat.cast_pow]
  have h1 := one_le_M x
  generalize x.num = m at hx hM
  obtain ⟨A,eA⟩ : ∃ A : ℤ, A = q*r*s*m^2+q*(r^2+a*s^2)*(m*d^2)+
    q*(a*r*s+2*b*s^2)*(d^2)^2-2*p*s^2*(k*d) := ⟨_,rfl⟩
  obtain ⟨B,eB⟩ : ∃ B : ℤ, B = q*s^2*m^2+(-2*q*r*s)*(m*d^2)+q*r^2*(d^2)^2-0*(k*d) := ⟨_,rfl⟩
  have hB : (B:ℚ) = q*s^2*(d:ℚ)^4*(x-u)^2 := by
    rw [eB]; push_cast
    rw [hx,hu]; field_simp; ring
  have hA : (A:ℚ) = q*s^2*(d:ℚ)^4*(u*x^2+(u^2+a)*x+a*u+2*b-2*v*y) := by
    rw [eA]; push_cast
    rw [hx,hu,hv,hy]; field_simp; ring
  have f0 : (q:ℚ)*s^2*(d:ℚ)^4 ≠ 0 :=
    mul_ne_zero (mul_ne_zero q0 (pow_ne_zero 2 s0)) (pow_ne_zero 4 d0)
  have B0 : B ≠ 0 := by
    have : (B:ℚ) ≠ 0 := by
      rw [hB]; exact mul_ne_zero f0 (pow_ne_zero 2 (sub_ne_zero.mpr n))
    exact_mod_cast this
  have quot : (u*x^2+(u^2+a)*x+a*u+2*b-2*v*y)/(x-u)^2 = (A:ℚ)/B := by
    rw [hA,hB,mul_div_mul_left _ _ f0]
  have ord : (k:ℝ)^2 ≤ K*(M x)^3 := by
    rw [hM,hK]
    refine ordinate a b m d k ?_
    have : (k:ℚ)^2 = m^3+a*m*(d:ℚ)^4+b*(d:ℚ)^6 := by
      have t := eq
      rw [hx,hy] at t
      field_simp at t
      linear_combination t
    exact_mod_cast this
  have mM : |(m:ℝ)| ≤ M x := hM ▸ le_max_left _ _
  have dM : (d:ℝ)^2 ≤ M x := hM ▸ le_max_right _ _
  have dM' : |(d:ℝ)^2| ≤ M x := by rwa [abs_of_nonneg (sq_nonneg _)]
  have kd : |(k:ℝ)*d| ≤ K*(M x)^2 := product K1 h1 dM ord
  have bA : |(A:ℝ)| ≤ C₁*(M x)^2 := by
    rw [eA,h₁]; push_cast
    exact quadratic _ _ _ _ mM dM' kd
  have bB : |(B:ℝ)| ≤ C₂*(M x)^2 := by
    rw [eB,h₂]; push_cast
    exact quadratic _ _ _ _ mM dM' kd
  refine (M_le B0 quot).trans (max_le (bA.trans ?_) (bB.trans ?_)) <;> gcongr <;> linarith

/-- nt.elliptic.height.proof, step 2: part (b). -/
theorem addFixed (a b : ℤ) (P₀ : (curve a b).Point) :
    ∃ c₀ : ℝ, ∀ P : (curve a b).Point, h (P+P₀) ≤ 2*h P+c₀ := by
  cases P₀ with
  | zero =>
    refine ⟨0, fun P => ?_⟩
    have nn : 0 ≤ h P := by
      cases P with
      | zero => exact le_rfl
      | some x y H => exact Real.log_nonneg (one_le_M x)
    rw [← Point.zero_def, add_zero]
    linarith
  | some u v H₀ =>
    obtain ⟨C,C0,hC⟩ := secantBound a b u v
    have bound : ∀ P : (curve a b).Point, P ∉ insert 0 (fiber a b u) →
        h (P+Point.some u v H₀)-2*h P ≤ Real.log C := by
      intro P hP
      cases P with
      | zero => exact absurd (Set.mem_insert _ _) hP
      | some x y H =>
        have n : x ≠ u := by
          rintro rfl
          exact hP (Or.inr ⟨y,H,rfl⟩)
        obtain ⟨w,H',e⟩ := chord H H₀ n
        have x1 := one_le_M x
        have l := Real.log_le_log (zero_lt_one.trans_le (one_le_M _)) (hC x y (equation H) n)
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
          ← translate (equation H) (equation H₀) n] at l
        rw [e, h_some, h_some]
        push_cast at l
        linarith
    obtain ⟨c,hc⟩ := patch ((twoValues (a:=a) (b:=b) u).insert 0) _ _ bound
    exact ⟨c, fun P => by linarith [hc P]⟩

/-- The points with `2P = O` are finitely many, by nt.elliptic.two-torsion (a). -/
lemma kernelFinite (disc : 4*a^3+27*b^2 ≠ 0) : {P : (curve a b).Point | P+P=0}.Finite := by
  obtain ⟨S,hS,c⟩ := TwoTorsion.size (K:=ℚ) (a:=a) (b:=b) two_ne_zero (by exact_mod_cast disc)
  have : S.carrier.Finite := Set.finite_of_ncard_ne_zero (by omega)
  exact this.subset fun P hP => (hS P).mpr hP

/-- nt.elliptic.height.proof, step 4: part (c). -/
theorem doubling (disc : 4*a^3+27*b^2 ≠ 0) :
    ∃ c₁ : ℝ, ∀ P : (curve a b).Point, |h (2•P)-4*h P| ≤ c₁ := by
  obtain ⟨R,hR,u₁,v₁,u₂,v₂,du,dv,ds,dt,i,j⟩ := HeightForms.forms a b disc
  have hF : (HeightForms.F a b).IsHomogeneous 4 := by
    rw [← HeightForms.homF]; exact Polynomial.isHomogeneous_homogenize _
  have hG : (HeightForms.G a b).IsHomogeneous 4 := by
    rw [← HeightForms.homG]; exact Polynomial.isHomogeneous_homogenize _
  obtain ⟨cF,F0,bF⟩ := HeightForms.size _ hF
  obtain ⟨cG,G0,bG⟩ := HeightForms.size _ hG
  obtain ⟨c₁,h₁,b₁⟩ := HeightForms.size _ du
  obtain ⟨c₂,h₂,b₂⟩ := HeightForms.size _ dv
  obtain ⟨c₃,h₃,b₃⟩ := HeightForms.size _ ds
  obtain ⟨c₄,h₄,b₄⟩ := HeightForms.size _ dt
  let C := cF+cG+1
  let C' := c₁+c₂+c₃+c₄+1
  refine patch (kernelFinite disc) (fun P => |h (2•P)-4*h P|)
    (max (Real.log C) (Real.log C')) fun P hP => ?_
  cases P with
  | zero => exact absurd (add_zero (0 : (curve a b).Point)) hP
  | some x y H =>
    have y0 : y ≠ 0 := fun k => hP ((TwoTorsion.self two_ne_zero H).mpr k)
    obtain ⟨z,H',e⟩ := double H y0
    simp only [two_nsmul]
    rw [e, h_some, h_some]
    have f0 : x^3+a*x+b ≠ 0 := equation H ▸ pow_ne_zero 2 y0
    let m := x.num
    let t : ℤ := x.den
    have t0 : (t:ℚ) ≠ 0 := Int.cast_ne_zero.mpr (Int.natCast_ne_zero.mpr x.den_ne_zero)
    have hx : x = m/(t:ℚ) := (Rat.num_div_den x).symm
    let A : ℤ := MvPolynomial.eval ![m,t] (HeightForms.F a b)
    let B : ℤ := MvPolynomial.eval ![m,t] (HeightForms.G a b)
    have hA : (A:ℚ) = (t:ℚ)^4*(x^4-2*a*x^2-8*b*x+a^2) := by
      simp only [A,HeightForms.F]; simp
      rw [hx]; field_simp
    have hB : (B:ℚ) = (t:ℚ)^4*(4*(x^3+a*x+b)) := by
      simp only [B,HeightForms.G]; simp
      rw [hx]; field_simp
    have B0 : B ≠ 0 := by
      have : (B:ℚ) ≠ 0 := by
        rw [hB]; exact mul_ne_zero (pow_ne_zero 4 t0) (mul_ne_zero four_ne_zero f0)
      exact_mod_cast this
    have quot : (x^4-2*a*x^2-8*b*x+a^2)/(4*(x^3+a*x+b)) = (A:ℚ)/B := by
      rw [hA,hB,mul_div_mul_left _ _ (pow_ne_zero 4 t0)]
    generalize (x^4-2*a*x^2-8*b*x+a^2)/(4*(x^3+a*x+b)) = w at *
    have h1 := one_le_M x
    have w1 := one_le_M w
    have mM : |(m:ℝ)| ≤ M x := le_max_left _ _
    have tM : |(t:ℝ)| ≤ M x := by simp [t, M]
    -- the upper bound
    have up : M w ≤ C*(M x)^4 := by
      refine (M_le B0 quot).trans (max_le ((bF m t _ mM tM).trans ?_)
        ((bG m t _ mM tM).trans ?_)) <;> gcongr <;> simp only [C] <;> linarith
    -- the common divisor divides `R`
    have i' : MvPolynomial.eval ![m,t] u₁*A+MvPolynomial.eval ![m,t] v₁*B = R*m^7 := by
      simpa using congrArg (MvPolynomial.eval ![m,t]) i
    have j' : MvPolynomial.eval ![m,t] u₂*A+MvPolynomial.eval ![m,t] v₂*B = R*t^7 := by
      simpa using congrArg (MvPolynomial.eval ![m,t]) j
    obtain ⟨D,-,dA,dB,red⟩ := reduce B0 quot
    have dR := cancellation (Rat.isCoprime_num_den x) i' j' dA dB
    have DR : |(D:ℝ)| ≤ R := by
      have := Int.le_of_dvd (by omega) ((abs_dvd D R).mpr dR)
      exact_mod_cast this
    have R0 : (0:ℝ) < R := by exact_mod_cast (show 0 < R by omega)
    -- `R H⁷ ≤ C' H³ max(|F|,|G|)`
    let N := max |(A:ℝ)| |(B:ℝ)|
    have N0 : 0 ≤ N := (abs_nonneg _).trans (le_max_left _ _)
    have one (r s k : ℤ) (c d : ℝ) (c0 : 0 ≤ c) (d0 : 0 ≤ d) (hc : c+d ≤ C')
        (hr : |(r:ℝ)| ≤ c*(M x)^3) (hs : |(s:ℝ)| ≤ d*(M x)^3)
        (E : r*A+s*B = R*k^7) : R*|(k:ℝ)|^7 ≤ C'*(M x)^3*N := by
      have E' : (r:ℝ)*A+s*B = R*(k:ℝ)^7 := by exact_mod_cast E
      calc
        _ = |(r:ℝ)*A+s*B| := by rw [E',abs_mul,abs_pow,abs_of_pos R0]
        _ ≤ |(r:ℝ)| *|(A:ℝ)|+|(s:ℝ)| *|(B:ℝ)| := by
          simpa only [abs_mul] using abs_add_le ((r:ℝ)*A) (s*B)
        _ ≤ (c*(M x)^3)*N+(d*(M x)^3)*N := by
          gcongr
          · exact le_max_left _ _
          · exact le_max_right _ _
        _ = (c+d)*(M x)^3*N := by ring
        _ ≤ _ := by gcongr
    have big : R*(M x)^7 ≤ C'*(M x)^3*N := by
      have p := one _ _ _ c₁ c₂ h₁ h₂ (by simp only [C']; linarith)
        (b₁ m t _ mM tM) (b₂ m t _ mM tM) i'
      have q := one _ _ _ c₃ c₄ h₃ h₄ (by simp only [C']; linarith)
        (b₃ m t _ mM tM) (b₄ m t _ mM tM) j'
      have ms : M x = max |(m:ℝ)| |(t:ℝ)| := by simp [M,m,t]
      rcases max_choice |(m:ℝ)| |(t:ℝ)| with k | k
      · rwa [← k, ← ms] at p
      · rwa [← k, ← ms] at q
    have low : (M x)^4 ≤ C'*M w := by
      have C0 : 0 ≤ C' := by positivity
      have : (R*(M x)^3)*(M x)^4 ≤ (R*(M x)^3)*(C'*M w) := by
        calc
          _ = R*(M x)^7 := by ring
          _ ≤ C'*(M x)^3*(|(D:ℝ)| *M w) := red ▸ big
          _ ≤ C'*(M x)^3*(R*M w) := by gcongr
          _ = _ := by ring
      exact le_of_mul_le_mul_left this (by positivity)
    have l₁ := Real.log_le_log (by positivity) up
    have l₂ := Real.log_le_log (by positivity) low
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at l₁
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at l₂
    push_cast at l₁ l₂
    rw [abs_le]
    constructor
    · linarith [le_max_right (Real.log C) (Real.log C')]
    · linarith [le_max_left (Real.log C) (Real.log C')]

/-- nt.elliptic.height.proof: finiteness, addition of a fixed point, and doubling. -/
theorem height (a b : ℤ) (disc : 4*a^3+27*b^2 ≠ 0) :
    (∀ c : ℝ, {P : (curve a b).Point | h P ≤ c}.Finite) ∧
    (∀ P₀ : (curve a b).Point, ∃ c₀ : ℝ, ∀ P : (curve a b).Point,
      h (P+P₀) ≤ 2*h P+c₀) ∧
    (∃ c₁ : ℝ, ∀ P : (curve a b).Point, |h (2•P)-4*h P| ≤ c₁) :=
  ⟨finiteHeight a b, addFixed a b, doubling disc⟩

end Arche.Lessons.EllipticCurves.Height
