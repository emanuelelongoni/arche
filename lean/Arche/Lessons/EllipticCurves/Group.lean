import Arche.Lessons.EllipticCurves.GroupClasses
import Arche.Lessons.EllipticCurves.TwoTorsion
/-!
`nt.elliptic.group.proof`. The set `E(K)` with `O`, the negative and the sum is Mathlib's
`WeierstrassCurve.Affine.Point` for the coefficients `0,0,0,a,b`. Only its operations are used,
never its group instance. The lemmas `add_opposite`, `neg_point` and `TwoTorsion.chord` show that
they are the operations of `nt.elliptic.curve`: `-(x,y) = (x,-y)`, `P+(-P) = O`, and otherwise
`P+Q = (r,-(m(r-x)+y))` with the slope `m` of the chord or of the tangent and `r = m²-x-z`.
-/
namespace Arche.Lessons.EllipticCurves.Group
open Ideal Polynomial WeierstrassCurve Affine GroupIdeals GroupClasses
open TwoTorsion (E eqn chord)
variable {K : Type*} [Field K] [DecidableEq K] {a b : K}

/-- The third point of a line: `f(t)-(mt+μ)² = (t-x)(t-z)(t-r)`, compared by coefficients. -/
lemma three_points (two : (2:K) ≠ 0) {x y z w m : K} (h : y^2 = x^3+a*x+b)
    (k : w^2 = z^3+a*z+b) (hn : ¬ (x = z ∧ y = -w))
    (hm : m = if x = z then (3*x^2+a)/(2*y) else (y-w)/(x-z)) :
    w = m*(z-x)+y ∧ a-2*m*(y-m*x) = x*z+(x+z)*(m^2-x-z) ∧
      (y-m*x)^2-b = x*z*(m^2-x-z) := by
  by_cases e : x = z
  · subst e
    have yw : (y-w)*(y+w) = 0 := by linear_combination h-k
    have p : y+w ≠ 0 := fun t => hn ⟨rfl, by linear_combination t⟩
    have q : y = w := sub_eq_zero.mp ((mul_eq_zero.mp yw).resolve_right p)
    subst q
    have ny : y ≠ 0 := by intro t; apply p; rw [t, add_zero]
    rw [ite_eq_left rfl] at hm
    have s : m*(2*y) = 3*x^2+a := by rw [hm, div_mul_cancel₀ _ (mul_ne_zero two ny)]
    refine ⟨by ring, by linear_combination -s, by linear_combination h-x*s⟩
  · rw [ite_eq_right e] at hm
    have d : x-z ≠ 0 := sub_ne_zero.mpr e
    have s : m*(x-z) = y-w := by rw [hm, div_mul_cancel₀ _ d]
    have hw : w = m*(z-x)+y := by linear_combination s
    rw [hw] at k
    have c : a-2*m*(y-m*x) = x*z+(x+z)*(m^2-x-z) := by
      apply mul_right_cancel₀ d
      linear_combination k-h
    exact ⟨hw, c, by linear_combination h+x*c⟩

/-- nt.elliptic.group.proof step 4, the class of a point, `[I_P]` for `P ≠ O` and `[A]` for `O`. -/
noncomputable def c : (E a b).Point → (equivalence a b).Quotient
  | .zero => 1
  | .some x y _ => cls (I a b x y)

omit [DecidableEq K] in
lemma neg_point {x y : K} (h : (E a b).Nonsingular x y) :
    ∃ k, -Point.some x y h = Point.some x (-y) k := by
  have e : (E a b).negY x y = -y := by simp [E, negY]
  have k := (nonsingular_neg x y).mpr h
  rw [e] at k
  exact ⟨k, by rw [Point.neg_some]; simp only [e]⟩

lemma add_opposite {x y : K} (h : (E a b).Nonsingular x y) (k : (E a b).Nonsingular x (-y)) :
    Point.some x y h+Point.some x (-y) k = 0 := TwoTorsion.vertical h k

omit [DecidableEq K] in
lemma poly_ne (t : K) : algebraMap K[X] (A a b) (X-C t) ≠ 0 := by
  rw [Ne, map_eq_zero_iff _ QuadraticAlgebra.algebraMap_injective]
  exact X_sub_C_ne_zero t

section
variable (two : (2:K) ≠ 0) (disc : 4*a^3+27*b^2 ≠ 0)
include two disc

omit [DecidableEq K] in
/-- `c(P)c(-P) = [A]`. -/
lemma class_opposite {x y : K} (h : y^2 = x^3+a*x+b) :
    cls (I a b x y)*cls (I a b x (-y)) = 1 := by
  rw [← cls_mul, step1 two disc h, cls_principal (poly_ne x)]

/-- `c(P)c(Q) = c(P+Q)`. -/
theorem class_add (P Q : (E a b).Point) : c (P+Q) = c P*c Q := by
  rcases P with _ | ⟨x, y, h⟩
  · rw [(TwoTorsion.infinity Q).1]; exact (one_mul _).symm
  rcases Q with _ | ⟨z, w, k⟩
  · rw [(TwoTorsion.infinity _).2]; exact (mul_one _).symm
  have h' := eqn.mp h.1
  have k' := eqn.mp k.1
  by_cases e : x = z ∧ y = -w
  · obtain ⟨rfl, rfl⟩ := e
    have := add_opposite k h
    have s : Point.some x (-w) h+Point.some x w k = 0 :=
      Point.add_of_Y_eq rfl (by simp [E, negY])
    rw [s]
    exact ((mul_comm _ _).trans (class_opposite two disc k')).symm
  obtain ⟨H, sum⟩ := chord h k e
  rw [sum]
  have H' := eqn.mp H.1
  generalize hm : (if x = z then (3*x^2+a)/(2*y) else (y-w)/(x-z)) = m at H H' ⊢
  obtain ⟨hw, c1, c0⟩ := three_points two h' k' e hm.symm
  let r := m^2-x-z
  let μ := y-m*x
  have ey : y = m*x+μ := by unfold μ; ring
  have ew : w = m*z+μ := by rw [hw]; unfold μ; ring
  have er : m*(m^2-x-z-x)+y = m*r+μ := by unfold μ r; ring
  -- the cubic equation of the line in the ring `A`
  have cub : (x' a b-algebraMap K _ x)*(x' a b-algebraMap K _ z)*(x' a b-algebraMap K _ r) =
      (y' a b)^2-(algebraMap K _ m*x' a b+algebraMap K _ μ)^2 := by
    have c1' := congrArg (algebraMap K (A a b)) c1
    have c0' := congrArg (algebraMap K (A a b)) c0
    rw [curve]
    unfold r μ
    simp only [map_sub, map_mul, map_add, map_pow, map_ofNat] at c1' c0' ⊢
    linear_combination -x' a b*c1' + c0'
  have ne : y' a b+(algebraMap K _ m*x' a b+algebraMap K _ μ) ≠ 0 := by
    intro t
    have := congrArg QuadraticAlgebra.im t
    rw [const, const, x', ← map_mul, ← map_add, QuadraticAlgebra.im_add,
      QuadraticAlgebra.algebraMap_im, y', QuadraticAlgebra.im_omega] at this
    simp at this
  have nl : y' a b-(algebraMap K _ m*x' a b+algebraMap K _ μ) ≠ 0 := by
    intro t
    have := congrArg QuadraticAlgebra.im t
    rw [const, const, x', ← map_mul, ← map_add, QuadraticAlgebra.im_sub,
      QuadraticAlgebra.algebraMap_im, y', QuadraticAlgebra.im_omega] at this
    simp at this
  have R : (m*r+μ)^2 = r^3+a*r+b := by rw [← er, ← neg_sq]; exact H'
  have line := lineProduct two disc curve (by rw [← ey]; exact h') (by rw [← ew]; exact k')
    R cub ne
  rw [← ey, ← ew] at line
  have L : cls (I a b x y)*cls (I a b z w)*cls (I a b r (m*r+μ)) = 1 := by
    rw [← cls_mul, ← cls_mul, line, cls_principal nl]
  change cls (I a b r (-(m*(r-x)+y))) = cls (I a b x y)*cls (I a b z w)
  rw [show m*(r-x)+y = m*r+μ from er]
  calc _ = (cls (I a b x y)*cls (I a b z w)*cls (I a b r (m*r+μ)))*
        cls (I a b r (-(m*r+μ))) := by rw [L, one_mul]
    _ = _ := by rw [mul_assoc, class_opposite two disc R, mul_one]

omit [DecidableEq K] in
/-- By step 3 the map `c` is injective. -/
theorem class_inj : Function.Injective (c : (E a b).Point → _) := by
  rintro (_ | ⟨x, y, h⟩) (_ | ⟨z, w, k⟩) e
  · rfl
  · exact (not_trivial two disc (eqn.mp k.1) e.symm).elim
  · exact (not_trivial two disc (eqn.mp h.1) e).elim
  · obtain ⟨rfl, rfl⟩ := class_injective two disc (eqn.mp h.1) (eqn.mp k.1) e
    rfl

/-- nt.elliptic.group.proof step 4, the associative law. -/
theorem assoc (P Q R : (E a b).Point) : (P+Q)+R = P+(Q+R) := by
  apply class_inj two disc
  rw [class_add two disc, class_add two disc, class_add two disc, class_add two disc, mul_assoc]

/-- The commutative law, seen in the same way. -/
theorem comm (P Q : (E a b).Point) : P+Q = Q+P := by
  apply class_inj two disc
  rw [class_add two disc, class_add two disc, mul_comm]
end

omit [DecidableEq K] in
/-- The points of the type are all solutions of the equation. -/
lemma all_points (two : (2:K) ≠ 0) (disc : 4*a^3+27*b^2 ≠ 0) {x y : K} :
    (E a b).Nonsingular x y ↔ y^2 = x^3+a*x+b := by
  rw [nonsingular_iff', eqn]
  refine ⟨And.left, fun h => ⟨h, ?_⟩⟩
  by_cases n : y = 0
  · left
    have := TwoTorsion.simple disc (x := x) (by rw [← h, n]; ring)
    intro t
    apply this
    simp only [E, zero_mul, mul_zero, add_zero, zero_sub] at t
    linear_combination -t
  · right
    simpa [E] using ⟨two, n⟩

section
variable {L : Type*} [Field L] [DecidableEq L] [Algebra K L]
local notation "ι" => algebraMap K L

omit [DecidableEq K] [DecidableEq L] in
lemma incl_point (two : (2:K) ≠ 0) (disc : 4*a^3+27*b^2 ≠ 0) {x y : K}
    (h : (E a b).Nonsingular x y) : (E (ι a) (ι b)).Nonsingular (ι x) (ι y) := by
  have inj := (algebraMap K L).injective
  refine (all_points (fun t => two (inj ?_)) (fun t => disc (inj ?_))).mpr ?_
  · rw [map_zero, map_ofNat, t]
  · simp only [map_add, map_mul, map_pow, map_ofNat, map_zero, t]
  · simpa only [map_add, map_mul, map_pow] using congrArg ι ((all_points two disc).mp h)

/-- The inclusion of `E(K)` in `E(L)`. -/
def incl (two : (2:K) ≠ 0) (disc : 4*a^3+27*b^2 ≠ 0) :
    (E a b).Point → (E (ι a) (ι b)).Point
  | .zero => .zero
  | .some x y h => .some (ι x) (ι y) (incl_point two disc h)

/-- The formulas are the same for `K` and `L`. -/
theorem incl_add (two : (2:K) ≠ 0) (disc : 4*a^3+27*b^2 ≠ 0) (P Q : (E a b).Point) :
    incl (L := L) two disc (P+Q) = incl two disc P+incl two disc Q := by
  rcases P with _ | ⟨x, y, h⟩
  · rw [(TwoTorsion.infinity Q).1]; exact (TwoTorsion.infinity _).1.symm
  rcases Q with _ | ⟨z, w, k⟩
  · rw [(TwoTorsion.infinity _).2]; exact (TwoTorsion.infinity _).2.symm
  have inj := (algebraMap K L).injective
  by_cases e : x = z ∧ y = -w
  · rw [Point.add_of_Y_eq e.1 (by simp [E, negY, e.2])]
    exact (Point.add_of_Y_eq (congrArg ι e.1) (by simp [E, negY, e.2])).symm
  have e' : ¬ (ι x = ι z ∧ ι y = -ι w) := by
    rw [← map_neg]; exact fun t => e ⟨inj t.1, inj t.2⟩
  obtain ⟨H, s⟩ := chord h k e
  obtain ⟨H', s'⟩ := chord (a := ι a) (b := ι b) (incl_point (L := L) two disc h) 
    (incl_point (L := L) two disc k) e'
  rw [s]
  refine Eq.trans ?_ s'.symm
  have m : (if ι x = ι z then (3*(ι x)^2+ι a)/(2*ι y) else (ι y-ι w)/(ι x-ι z)) =
      ι (if x = z then (3*x^2+a)/(2*y) else (y-w)/(x-z)) := by
    by_cases t : x = z
    · rw [ite_eq_left t, ite_eq_left (congrArg ι t)]
      simp only [map_div₀, map_add, map_mul, map_pow, map_ofNat]
    · rw [ite_eq_right t, ite_eq_right (fun q => t (inj q))]; simp
  simp only [incl, Point.some.injEq, m]
  generalize (if x = z then (3*x^2+a)/(2*y) else (y-w)/(x-z)) = n
  constructor <;> simp

/-- nt.elliptic.group.proof. For `2 ≠ 0` and `4a³+27b² ≠ 0` the points, which are `O` and all
solutions of `y² = x³+ax+b`, satisfy all laws of an abelian group with the neutral element `O`.
For a field `L` over `K` the inclusion `E(K) → E(L)` is injective and respects the sum, `O` and
negatives, so `E(K)` is a subgroup of `E(L)`. -/
theorem group (two : (2:K) ≠ 0) (disc : 4*a^3+27*b^2 ≠ 0) :
    (∀ x y : K, (E a b).Nonsingular x y ↔ y^2 = x^3+a*x+b) ∧
    ((∀ P Q R : (E a b).Point, (P+Q)+R = P+(Q+R)) ∧
      (∀ P Q : (E a b).Point, P+Q = Q+P) ∧
      (∀ P : (E a b).Point, 0+P = P ∧ P+0 = P) ∧
      (∀ P : (E a b).Point, P+(-P) = 0 ∧ -P+P = 0)) ∧
    ∃ i : (E a b).Point → (E (ι a) (ι b)).Point, Function.Injective i ∧
      (∀ x y h, ∃ h', i (.some x y h) = .some (ι x) (ι y) h') ∧ i 0 = 0 ∧
      (∀ P Q, i (P+Q) = i P+i Q) ∧ ∀ P, i (-P) = -i P := by
  have opp (P : (E a b).Point) : P+(-P) = 0 := by
    rcases P with _ | ⟨x, y, h⟩
    · rfl
    · obtain ⟨k, e⟩ := neg_point h
      rw [e]; exact add_opposite h k
  refine ⟨fun _ _ => all_points two disc, ⟨assoc two disc, comm two disc, TwoTorsion.infinity,
    fun P => ⟨opp P, by rw [comm two disc, opp]⟩⟩, incl two disc, ?_, fun _ _ _ => ⟨_, rfl⟩, rfl,
    incl_add two disc, ?_⟩
  · rintro (_ | ⟨x, y, h⟩) (_ | ⟨z, w, k⟩) e
    · rfl
    · exact (Point.some_ne_zero _ e.symm).elim
    · exact (Point.some_ne_zero _ e).elim
    · obtain ⟨e1, e2⟩ := Point.some.inj e
      obtain rfl := (algebraMap K L).injective e1
      obtain rfl := (algebraMap K L).injective e2
      rfl
  · rintro (_ | ⟨x, y, h⟩)
    · rfl
    · obtain ⟨k, e⟩ := neg_point h
      rw [e]
      obtain ⟨k', e'⟩ := neg_point (a := ι a) (b := ι b) (incl_point (L := L) two disc h)
      refine Eq.trans ?_ e'.symm
      simp only [incl, map_neg]
end
end Arche.Lessons.EllipticCurves.Group
