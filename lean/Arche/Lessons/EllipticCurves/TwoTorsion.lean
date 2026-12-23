import Mathlib
namespace Arche.Lessons.EllipticCurves.TwoTorsion
open WeierstrassCurve Affine
variable {K : Type*} [Field K] [DecidableEq K] {a b : K}
def E (a b : K) : Affine K := ⟨0,0,0,a,b⟩

omit [DecidableEq K] in
lemma eqn {x y : K} : (E a b).Equation x y ↔ y^2 = x^3+a*x+b := by
  simp [equation_iff, E]

-- Compare the chord and tangent rules before using the ambient group.
lemma chord {x y z w : K} (h : (E a b).Nonsingular x y)
    (k : (E a b).Nonsingular z w) (hn : ¬ (x=z ∧ y = -w)) :
    let m := if x=z then (3*x^2+a)/(2*y) else (y-w)/(x-z)
    let r := m^2-x-z
    ∃ H, Point.some x y h + Point.some z w k =
      Point.some r (-(m*(r-x)+y)) H := by
  have ne : ¬ (x=z ∧ y = (E a b).negY z w) := by simpa [negY,E] using hn
  have sl : (E a b).slope x z y w =
      if x=z then (3*x^2+a)/(2*y) else (y-w)/(x-z) := by
    by_cases e : x=z
    · subst z
      have n : y ≠ -w := fun t => hn ⟨rfl,t⟩
      simp [Affine.slope,E,negY,n,two_mul]
    · simp [Affine.slope,e]
  rw [Point.add_some ne]
  have H := nonsingular_add h k ne
  simp only [sl] at H ⊢
  simp only [addY, negAddY, addX, negY, E, zero_mul, add_zero, sub_zero] at H ⊢
  exact ⟨H,trivial⟩

lemma vertical {x y : K} (h : (E a b).Nonsingular x y)
    (k : (E a b).Nonsingular x (-y)) :
    Point.some x y h + Point.some x (-y) k = 0 :=
  Point.add_of_Y_eq rfl (by simp [E,negY])

lemma infinity (P : (E a b).Point) : Point.zero + P = P ∧ P + Point.zero = P := by
  cases P <;> exact ⟨rfl,rfl⟩

variable (h2 : (2:K) ≠ 0) (hd : 4*a^3+27*b^2 ≠ 0)
include h2 in
/-- nt.elliptic.two-torsion.proof (a), finite points. -/
theorem self {x y : K} (h : (E a b).Nonsingular x y) :
    Point.some x y h + Point.some x y h = 0 ↔ y = 0 := by
  have neg : (E a b).negY x y = -y := by simp [E, negY]
  by_cases e : y = (E a b).negY x y
  · rw [Point.add_self_of_Y_eq e,eq_self, true_iff]
    rw [neg] at e
    exact (mul_eq_zero.mp (show 2*y=0 by linear_combination e)).resolve_left h2
  · rw [Point.add_self_of_Y_ne e]
    simp only [Point.some_ne_zero, false_iff]
    exact fun hy => e (by rw [neg, hy, neg_zero])

omit [DecidableEq K] in
include hd in
lemma simple {x : K} (hx : x^3+a*x+b=0) : 3*x^2+a ≠ 0 := by
  intro e
  apply hd
  have A : a = -3*x^2 := by linear_combination e
  rw [A] at hx ⊢
  have B : b = 2*x^3 := by linear_combination hx
  rw [B]
  ring

omit [DecidableEq K] in
include hd in
lemma rootPoint {x : K} (hx : x^3+a*x+b=0) : (E a b).Nonsingular x 0 := by
  rw [nonsingular_iff, eqn]
  exact ⟨by simp [hx], Or.inl (by simpa [E] using (simple hd hx).symm)⟩

include h2 hd in
/-- nt.elliptic.two-torsion.proof (a), kernel and its cardinality. -/
theorem size :
    ∃ S : AddSubgroup (E a b).Point, (∀ P, P ∈ S ↔ P+P=0) ∧
      (S.carrier.ncard = 1 ∨ S.carrier.ncard = 2 ∨ S.carrier.ncard = 4) := by
  classical
  let S : AddSubgroup (E a b).Point :=
    { carrier := {P | P+P=0}
      zero_mem' := zero_add _
      add_mem' := by
        intro P Q hp hq
        change P+P=0 at hp
        change Q+Q=0 at hq
        change P+Q+(P+Q)=0
        rw [add_add_add_comm,hp,hq,zero_add]
      neg_mem' := by
        intro P hp
        change P+P=0 at hp
        change -P + -P = 0
        rw [← neg_add,hp,neg_zero] }
  refine ⟨S,fun _ => Iff.rfl,?_⟩
  let R : Set K := {x | x^3+a*x+b=0}
  let g : R → (E a b).Point := fun x => .some x.val 0 (rootPoint hd x.property)
  have gi : Function.Injective g := by
    intro x y e
    exact Subtype.ext (Point.some.inj e).1
  have desc : S.carrier = insert 0 (Set.range g) := by
    ext P
    change P+P=0 ↔ P ∈ insert 0 (Set.range g)
    cases P with
    | zero => simp [← Point.zero_def]
    | some x y h =>
      rw [self h2 h]
      simp only [Set.mem_insert_iff, Point.some_ne_zero, false_or, Set.mem_range]
      constructor
      · intro e
        subst y
        exact ⟨⟨x, by simpa [R] using (eqn.mp h.1).symm⟩,rfl⟩
      · rintro ⟨u,e⟩
        exact (Point.some.inj e).2.symm
  have count : R.Finite ∧ (R.ncard=0 ∨ R.ncard=1 ∨ R.ncard=3) := by
    by_cases small : R.Subsingleton
    · have : Finite R := small.finite
      have := Set.ncard_le_one_iff_subsingleton.mpr small
      exact ⟨small.finite, by omega⟩
    obtain ⟨x,hx,y,hy,n⟩ := Set.not_subsingleton_iff.mp small
    change x^3+a*x+b=0 at hx
    change y^3+a*y+b=0 at hy
    have d : x^2+x*y+y^2+a=0 := by
      apply (mul_eq_zero.mp (show (x-y)*(x^2+x*y+y^2+a)=0 by
        linear_combination hx - hy)).resolve_left (sub_ne_zero.mpr n)
    have fac (t : K) : t^3+a*t+b=(t-x)*(t-y)*(t-(-x-y)) := by
      linear_combination hx + (t-x)*d
    have ne (u v : K) (hu : u^3+a*u+b=0) (du : u^2+u*v+v^2+a=0) :
        u ≠ -u-v := by
      intro e
      apply simple hd hu
      linear_combination du + (u-v)*e
    have nx := ne x y hx d
    have ny : y ≠ -x-y := by
      rw [show -x-y = -y-x by ring]
      exact ne y x hy (by linear_combination d)
    have ids : R = {x,y,-x-y} := by
      ext t
      simp [R,fac t,mul_eq_zero,sub_eq_zero,or_assoc]
    rw [ids]
    exact ⟨by simp, Or.inr (Or.inr (by simp [Set.ncard_insert_of_notMem,n,nx,ny]))⟩
  have : Finite R := count.1
  rw [desc,Set.ncard_insert_of_notMem (by simp [g]) (Set.finite_range g),
    Set.ncard_range_of_injective gi]
  have hc := count.2
  change Nat.card R = 0 ∨ Nat.card R = 1 ∨ Nat.card R = 3 at hc
  omega

include h2 in
/-- nt.elliptic.two-torsion.proof (b), the tangent and expanded numerator. -/
theorem double {x y : K} (h : (E a b).Nonsingular x y) (hy : y ≠ 0) :
    let f := x^3+a*x+b
    let F := x^4-2*a*x^2-8*b*x+a^2
    F = (3*x^2+a)^2-8*x*f ∧
    ∃ z H, Point.some x y h + Point.some x y h = Point.some (F/(4*f)) z H := by
  have n : y ≠ -y := fun e => mul_ne_zero h2 hy (by linear_combination e)
  obtain ⟨H,e⟩ := chord h h (fun t => n t.2)
  have f := eqn.mp h.1

  have ident : x^4-2*a*x^2-8*b*x+a^2 = (3*x^2+a)^2-8*x*(x^3+a*x+b) := by ring
  refine ⟨ident,?_⟩
  have m : ((3*x^2+a)/(2*y))^2-x-x =
      (x^4-2*a*x^2-8*b*x+a^2)/(4*(x^3+a*x+b)) := by
    rw [ident,← f,show (4:K)=2^2 by ring]
    field_simp
    ring
  simp only [ite_true, m] at e
  exact ⟨_,_,e⟩
include h2 hd in
/-- nt.elliptic.two-torsion.proof, both parts for a smooth short cubic. -/
theorem twoTorsion :
    (∃ S : AddSubgroup (E a b).Point, (∀ P, P ∈ S ↔ P+P=0) ∧
      (S.carrier.ncard = 1 ∨ S.carrier.ncard = 2 ∨ S.carrier.ncard = 4)) ∧
    (∀ x : K, x^3+a*x+b=0 → (E a b).Nonsingular x 0) ∧
    (∀ x y : K, ∀ h : (E a b).Nonsingular x y,
      (Point.some x y h + Point.some x y h = 0 ↔ y=0) ∧
      (y ≠ 0 →
        let f := x^3+a*x+b
        let F := x^4-2*a*x^2-8*b*x+a^2
        F = (3*x^2+a)^2-8*x*f ∧
        ∃ z H, Point.some x y h + Point.some x y h = Point.some (F/(4*f)) z H)) :=
  ⟨size h2 hd, fun _ => rootPoint hd, fun _ _ h => ⟨self h2 h,double h2 h⟩⟩

end Arche.Lessons.EllipticCurves.TwoTorsion
