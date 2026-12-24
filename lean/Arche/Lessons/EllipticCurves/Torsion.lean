import Arche.Lessons.EllipticCurves.Reduction
namespace Arche.Lessons.EllipticCurves.Torsion
open WeierstrassCurve Affine TwoTorsion
/-- nt.elliptic.torsion.proof step 1, the denominator test. -/
theorem integerTest (x : ℚ) :
    (∃ z : ℤ, x = z) ↔ ∀ p : ℕ, p.Prime → 0 ≤ padicValRat p x := by
  constructor
  · rintro ⟨z,rfl⟩ p _
    rw [padicValRat.of_int]
    omega
  intro h
  have hd : x.den = 1 := by
    by_contra n
    obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd n
    have : Fact p.Prime := ⟨hp⟩
    have nd : ¬ p ∣ x.num.natAbs := fun e =>
      hp.not_dvd_one (x.reduced ▸ Nat.dvd_gcd e d : p ∣ 1)
    have nz := (dvd_iff_multiplicity_ne_zero x.den_ne_zero).mp d
    specialize h p hp
    rw [padicValRat,padicValInt,multiplicity_eq_zero_of_not_dvd nd] at h
    omega
  exact ⟨x.num,by simpa [hd] using x.num_div_den.symm⟩

/-- nt.elliptic.torsion.proof step 1, an integral square has integral rational roots. -/
theorem squareTest (y : ℚ) : (∃ z : ℤ, y^2 = z) ↔ ∃ z : ℤ, y=z := by
  rw [integerTest,integerTest]
  constructor <;> intro h p hp <;> have : Fact p.Prime := ⟨hp⟩
  · specialize h p hp
    rw [padicValRat.pow] at h
    norm_num at h
    omega
  · rw [padicValRat.pow]
    exact mul_nonneg (by norm_num) (h p hp)

/-- nt.elliptic.torsion.proof step 2, the polynomial identity. -/
theorem identity (a b x : ℤ) :
    (3*x^2+4*a)*(x^4-2*a*x^2-8*b*x+a^2) -
    (3*x^3-5*a*x-27*b)*(x^3+a*x+b) = 4*a^3+27*b^2 := by ring

variable {a b : ℤ}

/-- nt.elliptic.torsion.proof step 1. No prime divides a denominator. -/
theorem integers {x y : ℚ} (h : (E (a:ℚ) b).Nonsingular x y)
    (fin : IsOfFinAddOrder (Point.some x y h)) :
    ∃ u v : ℤ, x=u ∧ y=v := by
  have e := eqn.mp h.1
  have hx : ∃ u : ℤ, x=u := by
    rw [integerTest]
    intro p hp
    have : Fact p.Prime := ⟨hp⟩
    by_contra! neg
    obtain ⟨s,hs,h1,h2,-⟩ := Reduction.denominators e neg
    exact Point.some_ne_zero h (Reduction.infiniteOrder (p:=p) ⟨s,hs,h1,h2⟩ fin)
  obtain ⟨u,hu⟩ := hx
  obtain ⟨v,hv⟩ := (squareTest y).mp ⟨u^3+a*u+b,by rw [e,hu]; push_cast; ring⟩
  exact ⟨u,v,hu,hv⟩

/-- nt.elliptic.torsion.proof step 2, applied to the double of the point. -/
theorem second {x y : ℤ} (h : (E (a:ℚ) b).Nonsingular x y)
    (fin : IsOfFinAddOrder (Point.some (x:ℚ) y h)) (hy : y ≠ 0) :
    y^2 ∣ 4*a^3+27*b^2 := by
  have e := eqn.mp h.1
  have yq : (y:ℚ) ≠ 0 := by exact_mod_cast hy
  obtain ⟨-,z,H,d⟩ := double two_ne_zero h yq
  have fin2 : IsOfFinAddOrder (Point.some (x:ℚ) y h+Point.some (x:ℚ) y h) := fin.add fin
  rw [d] at fin2
  obtain ⟨u,-,hu,-⟩ := integers H fin2
  rw [← e,div_eq_iff (by positivity)] at hu
  have hF : x^4-2*a*x^2-8*b*x+a^2 = u*(4*y^2) := by exact_mod_cast hu
  have hf : y^2=x^3+a*x+b := by exact_mod_cast e
  rw [← identity a b x,hF,← hf]
  exact ⟨(3*x^2+4*a)*(4*u)-(3*x^3-5*a*x-27*b),by ring⟩

/-- nt.elliptic.torsion.proof step 3. If `p` divided the denominator of the slope
`m`, with exponent `s`, then after multiplication by `p^(2s)` the coefficient of
`x^2` would be a unit on the left and divisible by `p` on the right. -/
theorem slope {m : ℚ} {x y z : ℤ} (coef : (x:ℚ)+y+z=m^2) : ∃ n : ℤ, m=n := by
  rw [integerTest]
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  by_contra! neg
  obtain ⟨s,hs⟩ : ∃ s : ℕ, padicValRat p m = -s := ⟨(-padicValRat p m).toNat,by omega⟩
  have nm : m ≠ 0 := by rintro rfl; simp at neg
  have pq : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have scaled : ((p:ℚ)^s*m)^2=(p:ℚ)^(2*s)*((x+y+z : ℤ):ℚ) := by
    push_cast; rw [coef]; ring
  have nz : ((x+y+z : ℤ):ℚ) ≠ 0 := by
    push_cast; rw [coef]; exact pow_ne_zero 2 nm
  have v := congrArg (padicValRat p) scaled
  rw [padicValRat.pow,padicValRat.mul (pow_ne_zero _ pq) nm,
    padicValRat.mul (pow_ne_zero _ pq) nz,padicValRat.pow,padicValRat.pow,
    padicValRat.self hp.one_lt,padicValRat.of_int,hs] at v
  push_cast at v
  omega

section Collinear
variable {K : Type*} [Field K] [DecidableEq K] {a b : K}

/-- nt.elliptic.torsion.proof step 3. Three points that are the three intersections
of a line with a smooth cubic, counted with multiplicity, have the sum `O`. -/
theorem collinear (h2 : (2:K) ≠ 0) (hd : 4*a^3+27*b^2 ≠ 0) {x y z w u v m c : K}
    (h : (E a b).Nonsingular x y) (k : (E a b).Nonsingular z w) (l : (E a b).Nonsingular u v)
    (ly : y=m*x+c) (lw : w=m*z+c) (lv : v=m*u+c)
    (e1 : x+z+u=m^2) (e2 : x*z+x*u+z*u=a-2*m*c) :
    Point.some x y h + Point.some z w k + Point.some u v l = 0 := by
  have tan (q : x=z) : m*(2*y)=3*x^2+a := by
    subst q
    linear_combination 2*m*ly-2*x*e1+e2
  have op : ¬ (x=z ∧ y = -w) := by
    rintro ⟨q,o⟩
    have y0 : y=0 := by
      apply (mul_eq_zero.mp (show 2*y=0 by subst q; linear_combination o+ly-lw)).resolve_left h2
    have f := eqn.mp h.1
    apply simple hd (x:=x) (by rw [← f,y0]; ring)
    rw [← tan q,y0]; ring
  obtain ⟨H,e⟩ := chord h k op
  have hm : (if x=z then (3*x^2+a)/(2*y) else (y-w)/(x-z)) = m := by
    by_cases q : x=z
    · rw [ite_eq_left q,div_eq_iff]
      · exact (tan q).symm
      · intro t
        have y0 := (mul_eq_zero.mp t).resolve_left h2
        exact op ⟨q,by subst q; linear_combination 2*y0-ly+lw⟩
    · rw [ite_eq_right q,div_eq_iff (sub_ne_zero.mpr q)]
      linear_combination ly-lw
  simp only [hm] at H e
  obtain ⟨H',n⟩ := Line.negate l
  have same : Point.some _ _ H = Point.some u (-v) H' := by
    rw [Point.some.injEq]
    have : m^2-x-z=u := by linear_combination -e1
    exact ⟨this,by rw [this]; linear_combination -ly+lv⟩
  rw [e,same,← n,neg_add_cancel]
end Collinear

section Reduce
variable {p : ℕ} [Fact p.Prime]

lemma good (hp : ¬ (p:ℤ) ∣ 2*(4*a^3+27*b^2)) :
    (2:ZMod p) ≠ 0 ∧ 4*(a:ZMod p)^3+27*(b:ZMod p)^2 ≠ 0 := by
  have h : ((2*(4*a^3+27*b^2) : ℤ):ZMod p) ≠ 0 := by
    rwa [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast at h
  exact ⟨left_ne_zero_of_mul h,right_ne_zero_of_mul h⟩

/-- The reduced curve is smooth. -/
lemma smooth (hp : ¬ (p:ℤ) ∣ 2*(4*a^3+27*b^2)) {x y : ZMod p}
    (e : y^2=x^3+a*x+b) : (E (a:ZMod p) b).Nonsingular x y := by
  obtain ⟨h2,hd⟩ := good hp
  by_cases hy : y=0
  · subst y
    exact rootPoint hd (by rw [← e]; ring)
  · rw [nonsingular_iff,eqn]
    refine ⟨e,Or.inr ?_⟩
    intro t
    simp only [E,zero_mul,sub_zero] at t
    exact mul_ne_zero h2 hy (by linear_combination t)

/-- Reduction of the coordinates; it is used only for integer coordinates. -/
noncomputable def red (hp : ¬ (p:ℤ) ∣ 2*(4*a^3+27*b^2)) :
    (E (a:ℚ) b).Point → (E (a:ZMod p) b).Point
  | .zero => 0
  | .some x y _ =>
    open Classical in
    if e : ((y.num:ℤ):ZMod p)^2=((x.num:ℤ):ZMod p)^3+a*((x.num:ℤ):ZMod p)+b
    then .some _ _ (smooth hp e) else 0

lemma modEqn {x y : ℤ} (h : (E (a:ℚ) b).Nonsingular x y) :
    (y:ZMod p)^2=(x:ZMod p)^3+a*x+b := by
  have e : y^2=x^3+a*x+b := by exact_mod_cast eqn.mp h.1
  exact_mod_cast congrArg (Int.cast (R:=ZMod p)) e

lemma redInt (hp : ¬ (p:ℤ) ∣ 2*(4*a^3+27*b^2)) {x y : ℤ}
    (h : (E (a:ℚ) b).Nonsingular x y) :
    red hp (.some (x:ℚ) y h) = .some (x:ZMod p) y (smooth hp (modEqn h)) := by
  unfold red
  simp only [Rat.num_intCast]
  exact dite_eq_left (modEqn h)

lemma redNeg (hp : ¬ (p:ℤ) ∣ 2*(4*a^3+27*b^2)) {P : (E (a:ℚ) b).Point}
    (fin : IsOfFinAddOrder P) : red hp (-P) = -red hp P := by
  cases P with
  | zero => change red hp 0 = -0; rw [neg_zero]; rfl
  | some x y h =>
    obtain ⟨x,y,rfl,rfl⟩ := integers h fin
    obtain ⟨H,e⟩ := Line.negate h
    obtain ⟨H',e'⟩ := Line.negate (smooth hp (modEqn (p:=p) h))
    have H2 : (E (a:ℚ) b).Nonsingular (x:ℚ) ((-y:ℤ):ℚ) := by push_cast; exact H
    have t : Point.some (x:ℚ) (-(y:ℚ)) H = Point.some (x:ℚ) ((-y:ℤ):ℚ) H2 := by
      rw [Point.some.injEq]; exact ⟨rfl,by push_cast; rfl⟩
    rw [e,t,redInt hp,redInt hp,e',Point.some.injEq]
    exact ⟨rfl,by push_cast; rfl⟩

/-- nt.elliptic.torsion.proof step 3: the reduction is additive. -/
theorem redAdd (hp : ¬ (p:ℤ) ∣ 2*(4*a^3+27*b^2)) {P Q : (E (a:ℚ) b).Point}
    (hP : IsOfFinAddOrder P) (hQ : IsOfFinAddOrder Q) :
    red hp (P+Q) = red hp P + red hp Q := by
  cases P with
  | zero => rw [(infinity Q).1]; exact (zero_add _).symm
  | some x y h =>
  cases Q with
  | zero => rw [(infinity _).2]; exact (add_zero _).symm
  | some z w k =>
  by_cases op : x=z ∧ y = -w
  · have o : Point.some x y h = -Point.some z w k := by
      obtain ⟨H,e⟩ := Line.negate k
      rw [e,Point.some.injEq]; exact op
    rw [o,redNeg hp hQ,neg_add_cancel,neg_add_cancel]; rfl
  obtain ⟨m,c,u,v,H,s,ly,lw,lv,e1,e2,-⟩ := Line.third h k op
  have hR : IsOfFinAddOrder (Point.some u v H) := by
    rw [← neg_eq_of_add_eq_zero_right s]
    exact (hP.add hQ).neg
  have sum : Point.some x y h+Point.some z w k = -Point.some u v H :=
    eq_neg_of_add_eq_zero_left s
  rw [sum,redNeg hp hR]
  obtain ⟨x,y,rfl,rfl⟩ := integers h hP
  obtain ⟨z,w,rfl,rfl⟩ := integers k hQ
  obtain ⟨u,v,rfl,rfl⟩ := integers H hR
  obtain ⟨m,rfl⟩ := slope e1
  obtain ⟨c,rfl⟩ : ∃ d : ℤ, c=d := ⟨y-m*x,by push_cast; linear_combination -ly⟩
  have cast {q r : ℤ} (t : (q:ℚ)=r) : (q:ZMod p)=r := by
    rw [show q=r by exact_mod_cast t]
  rw [redInt hp,redInt hp,redInt hp]
  refine (eq_neg_of_add_eq_zero_left (collinear (m:=(m:ZMod p)) (c:=(c:ZMod p))
    (good hp).1 (good hp).2 _ _ _ ?_ ?_ ?_ ?_ ?_)).symm
  · exact_mod_cast cast (q:=y) (r:=m*x+c) (by push_cast; exact ly)
  · exact_mod_cast cast (q:=w) (r:=m*z+c) (by push_cast; exact lw)
  · exact_mod_cast cast (q:=v) (r:=m*u+c) (by push_cast; exact lv)
  · exact_mod_cast cast (q:=x+z+u) (r:=m^(2:ℕ)) (by push_cast; exact e1)
  · exact_mod_cast cast (q:=x*z+x*u+z*u) (r:=a-2*m*c) (by push_cast; exact e2)

instance finitePoints (c d : ZMod p) : Finite (E c d).Point := by
  let g : (E c d).Point → Option (ZMod p × ZMod p)
    | .zero => none
    | .some x y _ => some (x,y)
  apply Finite.of_injective g
  intro P Q e
  cases P <;> cases Q <;> simp_all [g]

end Reduce

/-- nt.elliptic.torsion.proof, both parts. -/
theorem torsion (a b : ℤ) (_hD : 4*a^3+27*b^2 ≠ 0) :
    (∀ P : (E (a:ℚ) b).Point, IsOfFinAddOrder P → P ≠ 0 →
      ∃ x y : ℤ, ∃ h, P = Point.some (x:ℚ) y h ∧ (y=0 ∨ y^2 ∣ 4*a^3+27*b^2)) ∧
    (∀ p : ℕ, ∀ _ : Fact p.Prime, ¬ (p:ℤ) ∣ 2*(4*a^3+27*b^2) →
      (∃ f : AddCommGroup.torsion (E (a:ℚ) b).Point →+ (E (a:ZMod p) b).Point,
        Function.Injective f ∧
        ∀ (x y : ℤ) (h : (E (a:ℚ) b).Nonsingular x y)
          (ht : Point.some (x:ℚ) y h ∈ AddCommGroup.torsion (E (a:ℚ) b).Point),
          ∃ H, f ⟨_,ht⟩ = Point.some (x:ZMod p) y H) ∧
      Finite (AddCommGroup.torsion (E (a:ℚ) b).Point) ∧ Finite (E (a:ZMod p) b).Point ∧
      Nat.card (AddCommGroup.torsion (E (a:ℚ) b).Point) ∣
        Nat.card (E (a:ZMod p) b).Point) := by
  constructor
  · intro P fin ne
    cases P with
    | zero => exact (ne rfl).elim
    | some x y h =>
      obtain ⟨x,y,rfl,rfl⟩ := integers h fin
      refine ⟨x,y,h,rfl,?_⟩
      by_cases hy : y=0
      · exact Or.inl hy
      · exact Or.inr (second h fin hy)
  · intro p _ hp
    let f : AddCommGroup.torsion (E (a:ℚ) b).Point →+ (E (a:ZMod p) b).Point :=
      AddMonoidHom.mk' (fun P => red hp P.1) (fun P Q => redAdd hp P.2 Q.2)
    have inj : Function.Injective f := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨P,hP⟩ e
      change red hp P = 0 at e
      cases P with
      | zero => rfl
      | some x y h =>
        obtain ⟨x,y,rfl,rfl⟩ := integers h hP
        rw [redInt hp] at e
        exact (Point.some_ne_zero _ e).elim
    exact ⟨⟨f,inj,fun x y h _ => ⟨_,redInt hp h⟩⟩,
      Finite.of_injective f inj,inferInstance,AddSubgroup.card_dvd_of_injective f inj⟩

end Arche.Lessons.EllipticCurves.Torsion
