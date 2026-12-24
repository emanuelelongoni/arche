import Arche.Lessons.EllipticCurves.FrobeniusConjugation
import Arche.Lessons.EllipticCurves.FrobeniusRational

namespace Arche.Lessons.EllipticCurves.FrobeniusDegrees
open WeierstrassCurve Affine TwoTorsion SumDifference FrobeniusPolynomials
  FrobeniusRational FrobeniusConjugation
open Polynomial hiding X C
open scoped Polynomial

section Points
variable {F : Type*} [Field F] {L : Type*} [Field L] [DecidableEq L]
  [Algebra (RatFunc F) L]

local notation "φ" => algebraMap (RatFunc F) L
local notation "ι" => algebraMap F[X] (RatFunc F)

/-- The curve over `L`. -/
noncomputable abbrev EL (L : Type*) [Field L] [Algebra (RatFunc F) L] (a b : F) : Affine L :=
  E (algebraMap (RatFunc F) L (RatFunc.C a)) (algebraMap (RatFunc F) L (RatFunc.C b))

variable {a b : F}

/-- The first coordinate of `P` is the rational function `x`. -/
def Coord (P : (EL L a b).Point) (x : RatFunc F) : Prop :=
  ∃ y H, P = .some (φ x) y H

omit [DecidableEq L] in
lemma Coord.unique {P : (EL L a b).Point} {x z : RatFunc F} (h : Coord P x)
    (k : Coord P z) : x = z := by
  obtain ⟨y,H,e⟩ := h
  obtain ⟨w,H',e'⟩ := k
  exact (algebraMap (RatFunc F) L).injective (Point.some.inj (e.symm.trans e')).1

omit [DecidableEq L] in
lemma Coord.neg {P : (EL L a b).Point} {x : RatFunc F} (h : Coord P x) : Coord (-P) x := by
  obtain ⟨y,H,rfl⟩ := h
  obtain ⟨k,e⟩ := negPoint H
  exact ⟨_,k,e⟩

open Classical in
/-- The degree of the numerator of the first coordinate in lowest terms, and `0` at `O`. -/
noncomputable def deg (P : (EL L a b).Point) : ℕ :=
  if h : ∃ x, Coord P x then h.choose.num.natDegree else 0

omit [DecidableEq L] in
lemma Coord.deg {P : (EL L a b).Point} {x : RatFunc F} (h : Coord P x) :
    deg P = x.num.natDegree := by
  have ex : ∃ x, Coord P x := ⟨x,h⟩
  rw [FrobeniusDegrees.deg,dite_eq_left ex,ex.choose_spec.unique h]

omit [DecidableEq L] in
lemma degZero : deg (0 : (EL L a b).Point) = 0 := by
  rw [deg,dite_eq_right]
  rintro ⟨x,y,H,e⟩
  exact Point.some_ne_zero H e.symm

variable (two : (2:F) ≠ 0) (disc : 4*a^3+27*b^2 ≠ 0)

omit [DecidableEq L] in
include two in
lemma twoL : (2:RatFunc F) ≠ 0 ∧ (2:L) ≠ 0 := by
  have t : (2:RatFunc F) ≠ 0 := by
    rw [← map_ofNat (RatFunc.C : F →+* RatFunc F) 2]
    exact (_root_.map_ne_zero _).mpr two
  refine ⟨t,?_⟩
  rw [← map_ofNat φ 2]
  exact (_root_.map_ne_zero _).mpr t

omit [DecidableEq L] in
include disc in
lemma discL : 4*(φ (RatFunc.C a))^3+27*(φ (RatFunc.C b))^2 ≠ 0 := by
  have : φ (RatFunc.C (4*a^3+27*b^2)) ≠ 0 := (_root_.map_ne_zero _).mpr ((_root_.map_ne_zero _).mpr disc)
  simpa only [map_add,map_mul,map_pow,map_ofNat] using this

/-- `f(t)` in the field of rational functions. -/
lemma cubicImage : ι (cubic a b) = RatFunc.X^3+RatFunc.C a*RatFunc.X+RatFunc.C b := by
  simp only [cubic,map_add,map_mul,map_pow,RatFunc.algebraMap_X,RatFunc.algebraMap_C]

/-- `f(t)` has an odd degree, so it is not a square. -/
lemma notSquare : ¬ IsSquare (ι (cubic a b)) := by
  have d : (cubic a b).natDegree = 3 := by unfold cubic; compute_degree!
  rintro ⟨w,e⟩
  have nz : ι (cubic a b) ≠ 0 := RatFunc.algebraMap_ne_zero (by
    intro z; rw [z,natDegree_zero] at d; omega)
  have nw : w ≠ 0 := by rintro rfl; exact nz (by rw [e,mul_zero])
  have := congrArg RatFunc.intDegree e
  rw [RatFunc.intDegree_mul nw nw,RatFunc.intDegree_polynomial,d] at this
  omega

/-- Part (a): `P = O`, or its first coordinate is a rational function of positive degree. -/
def Good (P : (EL L a b).Point) : Prop := P = 0 ∨ ∃ x, Coord P x ∧ 0 < x.intDegree

include two disc in
/-- The first coordinate of `2Q`, in lowest terms, has numerator of degree 4. -/
lemma doubleQ {s : L} {HQ : (EL L a b).Nonsingular (φ RatFunc.X) s} (ns : s ≠ 0) :
    ∃ x, Coord (Point.some _ _ HQ+Point.some _ _ HQ) x ∧ 0 < x.intDegree ∧
      x.num.natDegree = 4 := by
  let g : F[X] := cubic' a^2-8*Polynomial.X*cubic a b
  let h : F[X] := 4*cubic a b
  have cop' := cubicCoprime (a := a) (b := b) disc
  have u4 : IsUnit (4:F[X]) := by
    have : (4:F) ≠ 0 := by rw [show (4:F)=2^2 by ring]; exact pow_ne_zero 2 two
    exact (map_ofNat (Polynomial.C : F →+* F[X]) 4) ▸ isUnit_C.mpr this.isUnit
  have cop : IsCoprime g h := by
    apply IsCoprime.symm
    apply (isCoprime_mul_unit_left_left u4 _ _).mpr
    have := (cop'.pow_right (n := 2)).add_mul_left_right (-(8*Polynomial.X))
    convert this using 1
    unfold g; ring
  have ge : g = Polynomial.X^4-Polynomial.C (2*a)*Polynomial.X^2-
      Polynomial.C (8*b)*Polynomial.X+Polynomial.C (a^2) := by
    unfold g cubic cubic'
    simp only [map_mul,map_pow,map_ofNat]
    ring
  have dg : g.natDegree = 4 := by rw [ge]; compute_degree!
  have nf : cubic a b ≠ 0 := by
    intro z
    have d : (cubic a b).natDegree = 3 := by unfold cubic; compute_degree!
    rw [z,natDegree_zero] at d; omega
  have nh : h ≠ 0 := mul_ne_zero u4.ne_zero nf
  have dh : h.natDegree ≤ 3 := by
    unfold h
    rw [← map_ofNat (Polynomial.C : F →+* F[X]) 4]
    refine (natDegree_C_mul_le _ _).trans ?_
    unfold cubic; compute_degree
  obtain ⟨l1,l2⟩ := lowest cop nh
  refine ⟨ι g/ι h,?_,by rw [l2]; omega,by rw [l1,dg]⟩
  obtain ⟨_,y,H,e⟩ := double (twoL (L := L) two).2 HQ ns
  have q : φ (ι g/ι h) = ((φ RatFunc.X)^4-2*φ (RatFunc.C a)*(φ RatFunc.X)^2-
      8*φ (RatFunc.C b)*φ RatFunc.X+(φ (RatFunc.C a))^2)/
      (4*((φ RatFunc.X)^3+φ (RatFunc.C a)*φ RatFunc.X+φ (RatFunc.C b))) := by
    rw [ge]
    simp only [h,cubic,map_div₀,map_add,map_sub,map_mul,map_pow,map_ofNat,
      RatFunc.algebraMap_X,RatFunc.algebraMap_C]
  unfold Coord
  rw [q]
  exact ⟨y,H,e⟩

include two disc in
/-- Steps 2 and 4. The neighbours of a point `P` of the group of Step 1. -/
theorem neighbours {s : L} {HQ : (EL L a b).Nonsingular (φ RatFunc.X) s} (ns : s ≠ 0)
    {P : (EL L a b).Point}
    (rat : ∀ R : (EL L a b).Point, (R = P+Point.some _ _ HQ ∨ R = P-Point.some _ _ HQ) →
      R ≠ 0 → ∃ x, Coord R x)
    (good : Good P) :
    Good (P+Point.some _ _ HQ) ∧ Good (P-Point.some _ _ HQ) ∧
      deg (P+Point.some _ _ HQ)+deg (P-Point.some _ _ HQ) = 2*deg P+2 := by
  have cQ : Coord (Point.some _ _ HQ) RatFunc.X := ⟨s,HQ,rfl⟩
  have gX : 0 < (RatFunc.X : RatFunc F).intDegree := by rw [RatFunc.intDegree_X]; decide
  have nX : (RatFunc.X : RatFunc F).num.natDegree = 1 := by
    rw [RatFunc.num_X,natDegree_X]
  obtain ⟨z,cz,gz,dz⟩ := doubleQ (HQ := HQ) two disc ns
  rcases good with rfl|⟨x,cx,gx⟩
  · -- `P = O`
    rw [zero_add,zero_sub,cQ.neg.deg,cQ.deg,degZero,nX]
    exact ⟨Or.inr ⟨_,cQ,gX⟩,Or.inr ⟨_,cQ.neg,gX⟩,rfl⟩
  by_cases ne : x = RatFunc.X
  · -- `P = ±Q`
    subst ne
    obtain ⟨y,H,rfl⟩ := cx
    have sq : y^2 = s^2 := (eqn.mp H.1).trans (eqn.mp HQ.1).symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with rfl|rfl
    · rw [sub_self,cz.deg,degZero,cQ.deg,nX,dz]
      exact ⟨Or.inr ⟨_,cz,gz⟩,Or.inl rfl,rfl⟩
    · obtain ⟨k,e⟩ := negPoint HQ
      have e' : Point.some _ _ H = -Point.some _ _ HQ := e.symm
      rw [e',neg_add_cancel,← neg_add',cz.neg.deg,degZero,cQ.neg.deg,nX,dz]
      exact ⟨Or.inl rfl,Or.inr ⟨_,cz.neg,gz⟩,rfl⟩
  · -- the general case
    have cx' := cx
    obtain ⟨y,H,rfl⟩ := cx
    have ne' : φ x ≠ φ RatFunc.X := fun e => ne ((algebraMap (RatFunc F) L).injective e)
    obtain ⟨_,yp,Hp,_,ym,Hm,ep,em,sum,prod⟩ := sumDifference H HQ ne'
    obtain ⟨u,cu⟩ := rat _ (Or.inl rfl) (by rw [ep]; exact Point.some_ne_zero _)
    obtain ⟨v,cv⟩ := rat _ (Or.inr rfl) (by rw [em]; exact Point.some_ne_zero _)
    obtain ⟨_,_,eu⟩ := cu
    obtain ⟨_,_,ev⟩ := cv
    rw [(Point.some.inj (ep.symm.trans eu)).1,(Point.some.inj (em.symm.trans ev)).1] at sum prod
    have sum' : u+v = (2*(x+RatFunc.X)*(x*RatFunc.X+RatFunc.C a)+4*RatFunc.C b)/
        (x-RatFunc.X)^2 := by
      apply (algebraMap (RatFunc F) L).injective
      simpa only [map_div₀,map_add,map_sub,map_mul,map_pow,map_ofNat] using sum
    have prod' : u*v = ((x*RatFunc.X-RatFunc.C a)^2-4*RatFunc.C b*(x+RatFunc.X))/
        (x-RatFunc.X)^2 := by
      apply (algebraMap (RatFunc F) L).injective
      simpa only [map_div₀,map_add,map_sub,map_mul,map_pow,map_ofNat] using prod
    obtain ⟨pu,pv⟩ := positive gx ne sum' prod'
    have cu : Coord (Point.some _ _ H+Point.some _ _ HQ) u := ⟨_,_,eu⟩
    have cv : Coord (Point.some _ _ H-Point.some _ _ HQ) v := ⟨_,_,ev⟩
    refine ⟨Or.inr ⟨u,cu,pu⟩,Or.inr ⟨v,cv,pv⟩,?_⟩
    rw [cu.deg,cv.deg,cx'.deg]
    exact recursion two disc gx ne sum' prod'

section Finite
variable [Fintype F]

include two disc in
/-- The points over a finite field, counted by their first coordinates. -/
lemma cardPoints : Nat.card (E a b).Point = 1+∑ c, fibre a b c := by
  let e : (E a b).Point ≃ Option (Σ c : F, {y : F // y^2 = c^3+a*c+b}) :=
    { toFun := fun P => match P with
        | .zero => none
        | .some x y h => some ⟨x,y,eqn.mp h.1⟩
      invFun := fun P => match P with
        | none => .zero
        | some ⟨x,y,h⟩ => .some x y (smooth two disc h)
      left_inv := by rintro (_|_) <;> rfl
      right_inv := by rintro (_|⟨_,_,_⟩) <;> rfl }
  rw [Nat.card_congr e,Finite.card_option,Nat.card_sigma,add_comm]
  rfl

include two disc in
/-- Step 5. The degree at `-1` is the number of points of the curve over `F`. -/
theorem minusOne {s : L} (hs : s^2 = φ (ι (cubic a b))) {q m : ℕ}
    (hq : Fintype.card F = q) (hm : q = 2*m+1) (pos : 0 < m)
    (HQ : (EL L a b).Nonsingular (φ RatFunc.X) s)
    (HP : (EL L a b).Nonsingular ((φ RatFunc.X)^q) (s^q)) :
    deg (Point.some _ _ HP-Point.some _ _ HQ) = Nat.card (E a b).Point := by
  obtain ⟨G,g,h,eg,eh,cop,dg⟩ := cancelled (a := a) (b := b) two disc hq hm pos
  have nD : (Polynomial.X^q-Polynomial.X : F[X]) ≠ 0 :=
    Polynomial.X_pow_sub_X_ne_zero (by omega)
  have nGh : G*h ≠ 0 := eh ▸ pow_ne_zero 2 nD
  have nG := RatFunc.algebraMap_ne_zero (left_ne_zero_of_mul nGh)
  have nD' : (RatFunc.X^q-RatFunc.X : RatFunc F) ≠ 0 := by
    have := RatFunc.algebraMap_ne_zero nD
    simpa only [map_sub,map_pow,RatFunc.algebraMap_X] using this
  have ne : (φ RatFunc.X)^q ≠ φ RatFunc.X := by
    intro e
    apply nD'
    apply (algebraMap (RatFunc F) L).injective
    rw [map_sub,map_pow,e,sub_self,map_zero]
  have nL : (φ RatFunc.X)^q-φ RatFunc.X ≠ 0 := sub_ne_zero.mpr ne
  -- `s^q = f(t)^m s`
  have sq : s^q = (φ (ι (cubic a b)))^m*s := by rw [← hs,hm]; ring
  obtain ⟨y,H,e⟩ := (coordinates HP HQ ne).2
  have coord : (s^q+s)^2/((φ RatFunc.X)^q-φ RatFunc.X)^2-((φ RatFunc.X)^q+φ RatFunc.X) =
      φ (ι g/ι h) := by
    have cancel : ι g/ι h = ι (numer a b q m)/ι ((Polynomial.X^q-Polynomial.X)^2) := by
      rw [eg,eh,map_mul,map_mul,mul_div_mul_left _ _ nG]
    have num : (s^q+s)^2 = φ (ι (cubic a b))*((φ (ι (cubic a b)))^m+1)^2 := by
      rw [sq]
      linear_combination ((φ (ι (cubic a b)))^m+1)^2*hs
    rw [cancel,num]
    simp only [numer,map_div₀,map_add,map_sub,map_mul,map_pow,map_one,RatFunc.algebraMap_X]
    field_simp
  have c : Coord (Point.some _ _ HP-Point.some _ _ HQ) (ι g/ι h) := by
    unfold Coord
    rw [← coord]
    exact ⟨y,H,e⟩
  rw [c.deg,(lowest cop (right_ne_zero_of_mul nGh)).1,dg,cardPoints two disc]

/-- nt.elliptic.frobenius-degrees.proof, parts (a), (b) and (c). Here `L = K(s)` with
`K = F(t)` and `s² = f(t)`, and `P n = P₀ + nQ`. -/
theorem frobeniusDegrees (odd : Odd (Fintype.card F)) (disc : 4*a^3+27*b^2 ≠ 0) {s : L}
    (hs : s^2 = φ (ι (cubic a b))) (gen : IntermediateField.adjoin (RatFunc F) {s} = ⊤) :
    ∃ (HQ : (EL L a b).Nonsingular (φ RatFunc.X) s)
      (HP : (EL L a b).Nonsingular ((φ RatFunc.X)^Fintype.card F) (s^Fintype.card F)),
      let P : ℤ → (EL L a b).Point := fun n => Point.some _ _ HP+n • Point.some _ _ HQ
      ∃ d : ℤ → ℕ,
        (∀ n, P n = 0 → d n = 0) ∧
        (∀ n, P n ≠ 0 → ∃ g h : F[X], IsCoprime g h ∧ h ≠ 0 ∧
          (∃ y H, P n = Point.some (φ (ι g/ι h)) y H) ∧
          h.natDegree < g.natDegree ∧ d n = g.natDegree) ∧
        (∀ n, d (n+1)+d (n-1) = 2*d n+2) ∧
        d 0 = Fintype.card F ∧ d (-1) = Nat.card (E a b).Point ∧
        ∀ n : ℤ, (d n : ℤ) =
          n^2+((Fintype.card F : ℤ)+1-Nat.card (E a b).Point)*n+Fintype.card F := by
  generalize hq : Fintype.card F = q at *
  obtain ⟨m,hm⟩ := odd
  have big : 1 < q := hq ▸ Fintype.one_lt_card
  have pos : 0 < m := by omega
  have two : (2:F) ≠ 0 := by
    intro z
    have c := Nat.cast_card_eq_zero F
    rw [hq,hm] at c
    push_cast at c
    rw [z,zero_mul,zero_add] at c
    exact one_ne_zero c
  obtain ⟨twoK,two'⟩ := twoL (L := L) two
  have disc' := discL (L := L) disc
  have curve : s^2 = (φ RatFunc.X)^3+φ (RatFunc.C a)*φ RatFunc.X+φ (RatFunc.C b) := by
    rw [hs,cubicImage]
    simp only [map_add,map_mul,map_pow]
  have HQ : (EL L a b).Nonsingular (φ RatFunc.X) s := smooth two' disc' curve
  have fixed (c : F) : (φ (RatFunc.C c))^q = φ (RatFunc.C c) := by
    rw [← map_pow,← map_pow,← hq,FiniteField.pow_card]
  -- The power map respects sums and products and fixes `F`, so `P₀` lies on the curve.
  have frob (u v : L) : (u+v)^q = u^q+v^q := by
    obtain ⟨p,hp⟩ := CharP.exists F
    obtain ⟨k,pr,e⟩ := FiniteField.card F p
    have : CharP (RatFunc F) p := charP_of_injective_algebraMap (algebraMap F (RatFunc F)).injective p
    have : CharP L p := charP_of_injective_algebraMap (algebraMap (RatFunc F) L).injective p
    have : Fact p.Prime := ⟨pr⟩
    rw [← hq,e]
    exact add_pow_char_pow (x := u) (y := v) p k
  have HP : (EL L a b).Nonsingular ((φ RatFunc.X)^q) (s^q) := by
    apply smooth two' disc'
    rw [← pow_mul,mul_comm,pow_mul,curve,frob,frob,mul_pow,fixed,fixed,← pow_mul,← pow_mul,
      mul_comm 3]
  have ns : s ≠ 0 := by
    rintro rfl
    have z := curve
    apply notSquare (a := a) (b := b)
    refine ⟨0,?_⟩
    apply (algebraMap (RatFunc F) L).injective
    rw [← hs]; simp
  refine ⟨HQ,HP,?_⟩
  intro P
  -- Step 1. The first coordinates belong to `K`.
  obtain ⟨σ,sσ,fix⟩ := conjugation twoK notSquare hs gen
  let S := antiGroup (α := φ (RatFunc.C a)) (β := φ (RatFunc.C b)) (σ : L →+* L)
    (σ.commutes _)
  have SQ : Point.some _ _ HQ ∈ S := ⟨σ.commutes _,sσ⟩
  have SP : Point.some _ _ HP ∈ S := by
    constructor
    · change σ _ = _
      rw [map_pow,σ.commutes]
    · change σ _ = _
      rw [map_pow,sσ,hm,Odd.neg_pow ⟨m,rfl⟩]
  have rat (R : (EL L a b).Point) (mem : R ∈ S) (nz : R ≠ 0) : ∃ x, Coord R x := by
    cases R with
    | zero => exact (nz rfl).elim
    | some x y H =>
      obtain ⟨u,rfl⟩ := fix x mem.1
      exact ⟨u,y,H,rfl⟩
  have SPn (n : ℤ) : P n ∈ S := S.add_mem SP (S.zsmul_mem SQ n)
  have next (n : ℤ) : P (n+1) = P n+Point.some _ _ HQ := by
    simp only [P,add_zsmul,one_zsmul,add_assoc]
  have prev (n : ℤ) : P (n-1) = P n-Point.some _ _ HQ := by
    simp only [P,sub_zsmul,one_zsmul]
    abel
  have nb (n : ℤ) (g : Good (P n)) : Good (P (n+1)) ∧ Good (P (n-1)) ∧
      deg (P (n+1))+deg (P (n-1)) = 2*deg (P n)+2 := by
    rw [next,prev]
    apply neighbours two disc ns _ g
    rintro R (rfl|rfl) nz
    · exact rat _ (S.add_mem (SPn n) SQ) nz
    · exact rat _ (S.sub_mem (SPn n) SQ) nz
  have P0 : P 0 = Point.some _ _ HP := by simp only [P,zero_zsmul,add_zero]
  have l0 := lowest (F := F) (isCoprime_one_right (x := Polynomial.X^q)) one_ne_zero
  rw [map_one,div_one,natDegree_X_pow,natDegree_one] at l0
  have c0 : Coord (P 0) (ι (Polynomial.X^q)) := by
    unfold Coord
    rw [P0,map_pow,RatFunc.algebraMap_X,map_pow]
    exact ⟨_,HP,rfl⟩
  -- Part (a), in both directions from `n = 0`.
  have good (n : ℤ) : Good (P n) := by
    induction n using Int.induction_on with
    | zero => exact Or.inr ⟨_,c0,by rw [l0.2]; omega⟩
    | succ n ih => exact (nb _ ih).1
    | pred n ih => exact (nb _ ih).2.1
  have step (n : ℤ) := (nb n (good n)).2.2
  have d0 : deg (P 0) = q := by rw [c0.deg,l0.1]
  have d1 : deg (P (-1)) = Nat.card (E a b).Point := by
    rw [show (-1:ℤ) = 0-1 by ring,prev,P0]
    exact minusOne two disc hs hq hm pos HQ HP
  refine ⟨fun n => deg (P n),fun n z => by simp only [z,degZero],fun n nz => ?_,step,d0,d1,?_⟩
  · obtain ⟨x,cx,gx⟩ := (good n).resolve_left nz
    refine ⟨x.num,x.denom,RatFunc.isCoprime_num_denom x,x.denom_ne_zero,?_,?_,cx.deg⟩
    · rw [RatFunc.num_div_denom]; exact cx
    · unfold RatFunc.intDegree at gx; omega
  · -- Step 6. Two neighbouring values determine the sequence.
    generalize Nat.card (E a b).Point = N at d1
    let e (n : ℤ) : ℤ := n^2+((q:ℤ)+1-N)*n+q
    have re (n : ℤ) : e (n+1)+e (n-1) = 2*e n+2 := by unfold e; ring
    have rd (n : ℤ) : (deg (P (n+1)):ℤ)+deg (P (n-1)) = 2*deg (P n)+2 := by
      exact_mod_cast step n
    have both (n : ℤ) : (deg (P n):ℤ) = e n ∧ (deg (P (n-1)):ℤ) = e (n-1) := by
      induction n using Int.induction_on with
      | zero =>
        constructor
        · rw [d0]; unfold e; ring
        · rw [zero_sub,d1]; unfold e; ring
      | succ n ih =>
        have r1 := rd n
        have r2 := re n
        rw [add_sub_cancel_right]
        exact ⟨by linarith [ih.1,ih.2],ih.1⟩
      | pred n ih =>
        have r1 := rd (-n-1)
        have r2 := re (-n-1)
        rw [sub_add_cancel] at r1 r2
        exact ⟨ih.2,by linarith [ih.1,ih.2]⟩
    exact fun n => (both n).1

end Finite
end Points
end Arche.Lessons.EllipticCurves.FrobeniusDegrees
