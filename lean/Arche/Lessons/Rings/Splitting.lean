import Arche.Lessons.Rings.ZeroDivisors
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Algebra.Ring.Equiv

/-! Roman III, Exercise 2.25. An Ideal in Mathlib is a left ideal.
Roman's unqualified ideal also needs IsTwoSided. -/

namespace Arche.RingSplitting

variable {R : Type*} [Ring R]

/-- Keep the generator on the right, with no commutativity assumption. -/
def part (e : R) : Ideal R where
  carrier := {x | ∃ r, r * e = x}
  zero_mem' := ⟨0, zero_mul _⟩
  add_mem' := by
    rintro _ _ ⟨r, rfl⟩ ⟨s, rfl⟩
    exact ⟨r+s, add_mul _ _ _⟩
  smul_mem' := by
    rintro r _ ⟨s, rfl⟩
    exact ⟨r*s, mul_assoc _ _ _⟩

theorem negative (e r : R) : -(r*e) ∈ part e :=
  ⟨-r, neg_mul _ _⟩

theorem generator (e : R) : e ∈ part e := ⟨1, one_mul e⟩

def Split (I J : Ideal R) : Prop :=
  (∀ r, ∃ x ∈ I, ∃ y ∈ J, x + y = r) ∧ (∀ x, x ∈ I → x ∈ J → x = 0)

def Central (e : R) : Prop := ∀ r, e * r = r * e

def Identity (I : Ideal R) (e : R) : Prop := ∀ x ∈ I, x * e = x ∧ e * x = x

theorem partZero (e : R) : e = 0 ↔ part e = ⊥ := by
  constructor
  · rintro rfl
    apply bot_unique
    rintro _ ⟨r, rfl⟩
    exact (Submodule.mem_bot _).mpr (mul_zero r)
  · intro h
    have he := generator e
    rw [h] at he
    exact (Submodule.mem_bot _).mp he

variable {I J : Ideal R} {e f : R}

theorem mixed [I.IsTwoSided] [J.IsTwoSided] (s : Split I J)
    {x y : R} (hx : x ∈ I) (hy : y ∈ J) : x * y = 0 ∧ y * x = 0 :=
  ⟨s.2 _ (I.mul_mem_right y hx) (J.mul_mem_left x hy),
   s.2 _ (I.mul_mem_left y hx) (J.mul_mem_right x hy)⟩

theorem exchange (s : Split I J) : Split J I := by
  refine ⟨fun r => ?_, fun x hy hx => s.2 x hx hy⟩
  obtain ⟨x, hx, y, hy, rfl⟩ := s.1 r
  exact ⟨y, hy, x, hx, add_comm _ _⟩

theorem recover [I.IsTwoSided] [J.IsTwoSided] (s : Split I J)
    (he : e ∈ I) (hf : f ∈ J) (u : e + f = 1) :
    e * e = e ∧ Identity I e ∧ I = part e ∧ Central e := by
  have sq : e * e = e := by
    have h := congrArg (e * ·) u
    rwa [mul_add, (mixed s he hf).1, add_zero, mul_one] at h
  have unit : Identity I e := by
    intro x hx
    obtain ⟨hxf, hfx⟩ := mixed s hx hf
    have right := congrArg (x * ·) u
    have left := congrArg (· * x) u
    rw [mul_add, hxf, add_zero, mul_one] at right
    rw [add_mul, hfx, add_zero, one_mul] at left
    exact ⟨right, left⟩
  have image : I = part e := by
    apply Ideal.ext
    intro x
    refine ⟨fun hx => ⟨x, (unit x hx).1⟩, ?_⟩
    rintro ⟨r, rfl⟩
    exact I.mul_mem_left r he
  refine ⟨sq, unit, image, ?_⟩
  intro r
  obtain ⟨x, hx, y, hy, rfl⟩ := s.1 r
  obtain ⟨hxe, hex⟩ := unit x hx
  obtain ⟨hey, hye⟩ := mixed s he hy
  rw [mul_add, add_mul, hex, hxe, hey, hye]

theorem splitOne (I J : Ideal R) [I.IsTwoSided] [J.IsTwoSided] (s : Split I J) :
    ∃ e f : R, e + f = 1 ∧ e * e = e ∧ f * f = f ∧ e * f = 0 ∧ f * e = 0 ∧
      I = part e ∧ J = part f ∧ Identity I e ∧ Identity J f ∧ Central e ∧ Central f ∧
      (e = 0 ↔ I = ⊥) ∧ (f = 0 ↔ J = ⊥) := by
  obtain ⟨e, he, f, hf, u⟩ := s.1 1
  obtain ⟨ef, fe⟩ := mixed s he hf
  obtain ⟨ee, ie, hi, ce⟩ := recover s he hf u
  obtain ⟨ff, jf, hj, cf⟩ := recover (exchange s) hf he ((add_comm _ _).trans u)
  exact ⟨e, f, u, ee, ff, ef, fe, hi, hj, ie, jf, ce, cf,
    hi.symm ▸ partZero e, hj.symm ▸ partZero f⟩


/-- The extra adjective in the first demand requires additional hypotheses. -/
theorem nonzeroParts (I J : Ideal R) [I.IsTwoSided] [J.IsTwoSided]
    (s : Split I J) (hi : I ≠ ⊥) (hj : J ≠ ⊥) :
    ∃ e f : R, e ≠ 0 ∧ f ≠ 0 ∧ e + f = 1 ∧ e * e = e ∧ f * f = f ∧
      e * f = 0 ∧ f * e = 0 ∧ I = part e ∧ J = part f := by
  obtain ⟨e, f, u, ee, ff, ef, fe, i, j, _, _, _, _, ei, fj⟩ := splitOne I J s
  exact ⟨e, f, mt ei.mp hi, mt fj.mp hj, u, ee, ff, ef, fe, i, j⟩

theorem zeroWitness :
    Split (⊥ : Ideal ℤ) ⊤ ∧
    ¬ ∃ e f : ℤ, e ≠ 0 ∧ f ≠ 0 ∧ e * e = e ∧ f * f = f ∧
      e * f = 0 ∧ f * e = 0 ∧ (⊥ : Ideal ℤ) = part e ∧ ⊤ = part f := by
  refine ⟨⟨fun r => ⟨0, Submodule.zero_mem _, r, trivial, zero_add _⟩,
    fun _ hx _ => (Submodule.mem_bot ℤ).mp hx⟩, ?_⟩
  rintro ⟨e, _, ne, _, _, _, _, _, h, _⟩
  exact ne ((partZero e).mpr h.symm)

theorem endpoints :
    (part (0 : R), part (1 - 0 : R)) = (⊥, ⊤) ∧
    (part (1 : R), part (1 - 1 : R)) = (⊤, ⊥) ∧
    ((1 : R) = 0 → ∀ r : R, r = 0 ∧ part r = ⊥) := by
  have full : part (1 : R) = ⊤ := by
    apply top_unique
    exact fun r _ => ⟨r, mul_one r⟩
  have empty := (partZero (0 : R)).mp rfl
  refine ⟨by rw [sub_zero, full, empty], by rw [sub_self, full, empty], ?_⟩
  intro u r
  have hr := ZeroDivisors.collapse.mp u r
  exact ⟨hr, (partZero r).mp hr⟩

structure Pair (e f : R) : Prop where
  ee : e * e = e
  ff : f * f = f
  ef : e * f = 0
  fe : f * e = 0
  sum : e + f = 1

theorem complement (h : e * e = e) : Pair e (1-e) := by
  have ef : e * (1 - e) = 0 := by rw [mul_sub, mul_one, h, sub_self]
  have fe : (1 - e) * e = 0 := by rw [sub_mul, one_mul, h, sub_self]
  have ff : (1 - e) * (1 - e) = 1 - e := by rw [sub_mul, one_mul, ef, sub_zero]
  exact ⟨h, ff, ef, fe, by rw [add_comm, sub_add_cancel]⟩

theorem readFirst (h : Pair e f) {x : R} (hx : x ∈ part e) :
    x * e = x ∧ x * f = 0 := by
  obtain ⟨r, rfl⟩ := hx
  rw [mul_assoc, mul_assoc, h.ee, h.ef, mul_zero]
  exact ⟨rfl, rfl⟩

theorem Pair.flip (h : Pair e f) : Pair f e :=
  ⟨h.ff, h.ee, h.fe, h.ef, (add_comm _ _).trans h.sum⟩

theorem rejoin (h : Pair e f) (r : R) : r * e + r * f = r := by
  rw [← mul_add, h.sum, mul_one]

theorem additive (h : Pair e f) : Split (part e) (part f) := by
  refine ⟨fun r => ⟨r*e, ⟨r,rfl⟩, r*f, ⟨r,rfl⟩, rejoin h r⟩, ?_⟩
  intro z he hf
  exact (readFirst h he).1.symm.trans (readFirst h.flip hf).2

def coords (e f r : R) : part e × part f := (⟨r*e, r, rfl⟩, ⟨r*f, r, rfl⟩)

def coordinates (h : Pair e f) : R ≃+ part e × part f where
  toFun := coords e f
  invFun v := v.1.val + v.2.val
  left_inv := rejoin h
  right_inv := by
    rintro ⟨x, y⟩
    obtain ⟨xe, xf⟩ := readFirst h x.property
    obtain ⟨yf, ye⟩ := readFirst h.flip y.property
    apply Prod.ext
    · exact Subtype.ext (show (x.val + y.val) * e = x.val by rw [add_mul, xe, ye, add_zero])
    · exact Subtype.ext (show (x.val + y.val) * f = y.val by rw [add_mul, xf, yf, zero_add])
  map_add' r s := Prod.ext (Subtype.ext (add_mul r s e)) (Subtype.ext (add_mul r s f))

theorem otherCentral (h : Pair e f) (ce : Central e) : Central f := by
  have eq : f = 1 - e := by rw [← h.sum, add_sub_cancel_left]
  intro r
  rw [eq, sub_mul, mul_sub, one_mul, mul_one, ce r]

theorem absorb (ce : Central e) : (part e).IsTwoSided := by
  constructor
  rintro _ s ⟨r, rfl⟩
  exact ⟨r*s, by rw [mul_assoc, mul_assoc, ce s]⟩

theorem criterion (h : Pair e f) :
    (part e).IsTwoSided ∧ (part f).IsTwoSided ↔ Central e := by
  constructor
  · rintro ⟨he, hf⟩
    exact (recover (additive h) (generator e) (generator f) h.sum).2.2.2
  · intro ce
    exact ⟨absorb ce, absorb (otherCentral h ce)⟩

theorem movement (ce : Central e) (ee : e * e = e) (r s : R) :
    (r * e) * (s * e) = (r * s) * e := by
  rw [← mul_assoc, mul_assoc r e s, ce s, ← mul_assoc r s e, mul_assoc (r*s), ee]

def multiply (h : Pair e f) (ce : Central e) : R ≃+* part e × part f where
  __ := coordinates h
  map_mul' r s := Prod.ext (Subtype.ext (movement ce h.ee r s).symm)
    (Subtype.ext (movement (otherCentral h ce) h.ff r s).symm)

/-- Give each ideal its own identity without claiming its inclusion is unital. -/
@[instance_reducible] def factorRing (e : R) (unit : Identity (part e) e) : Ring (part e) where
  __ : NonUnitalRing (part e) := inferInstance
  one := ⟨e, generator e⟩
  one_mul x := Subtype.ext (unit x.val x.property).2
  mul_one x := Subtype.ext (unit x.val x.property).1

theorem ringProduct (ee : e * e = e) (ce : Central e) :
    let f := 1 - e
    Pair e f ∧ Central f ∧ (part e).IsTwoSided ∧ (part f).IsTwoSided ∧
    Identity (part e) e ∧ Identity (part f) f ∧
    ∃ p : R ≃+* part e × part f, (∀ r, p r = coords e f r) ∧
      (∀ v, p.symm v = v.1.val + v.2.val) ∧ (p 1).1.val = e ∧ (p 1).2.val = f := by
  let f := 1 - e
  have h := complement ee
  obtain ⟨he, hf⟩ := (criterion h).mpr ce
  have ie := (recover (additive h) (generator e) (generator f) h.sum).2.1
  have jf := (recover (additive h.flip) (generator f) (generator e) h.flip.sum).2.1
  exact ⟨h, otherCentral h ce, he, hf, ie, jf, multiply h ce, fun _ => rfl,
    fun _ => rfl, one_mul e, one_mul f⟩

theorem rightFromOther (h : Pair e f)
    (other : ∀ r s, (r*s)*f = (r*f)*(s*f)) : (part e).IsTwoSided := by
  constructor
  intro x s hx
  have zero : (x*s)*f = 0 := by rw [other, (readFirst h hx).2, zero_mul]
  have same := rejoin h (x*s)
  rw [zero, add_zero] at same
  exact ⟨x*s, same⟩

/-- If the two people can always work separately then one of them
receiving zero must still receive zero after right multiplication. -/
theorem separateIff (h : Pair e f) :
    (∀ r s, coords e f (r*s) = coords e f r * coords e f s) ↔ Central e := by
  constructor
  · intro hm
    have i := rightFromOther h fun r s =>
      congrArg (fun v : part e × part f => v.2.val) (hm r s)
    have j := rightFromOther h.flip fun r s =>
      congrArg (fun v : part e × part f => v.1.val) (hm r s)
    exact (criterion h).mp ⟨i, j⟩
  · exact fun ce => (multiply h ce).map_mul

section Matrices
open ZeroDivisors

theorem diagonals : Pair P Q where
  ee := by rw [P, Matrix.mul_fin_two]; rfl
  ff := by rw [Q, Matrix.mul_fin_two]; rfl
  ef := by
    rw [P, Q, Matrix.mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  fe := newWitness
  sum := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl

theorem products : P * N = 0 ∧ N * P = N ∧ Q * N = N ∧ N * Q = 0 := by
  refine ⟨forward, backward, ?_, ?_⟩
  · rw [Q, N, Matrix.mul_fin_two]
    rfl
  · rw [Q, N, Matrix.mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl

theorem escape : Q * N ∉ part Q := by
  have hn : N ∈ part P := ⟨N, backward⟩
  rw [products.2.2.1]
  exact fun h => entries.2.1 ((additive diagonals).2 _ hn h)

theorem lostEntry :
    coords P Q Q * coords P Q N = 0 ∧ coords P Q (Q*N) ≠ 0 := by
  obtain ⟨_, np, qn, nq⟩ := products
  constructor
  · apply Prod.ext
    · exact Subtype.ext (show Q * P * (N * P) = 0 by rw [diagonals.fe, zero_mul])
    · exact Subtype.ext (show Q * Q * (N * Q) = 0 by rw [nq, mul_zero])
  · intro h
    have wrong : (Q*N)*P = 0 := congrArg (fun v : part P × part Q => v.1.val) h
    rw [qn, np] at wrong
    exact entries.2.1 wrong

theorem matrixFailure :
    P ≠ 0 ∧ Q ≠ 0 ∧ N ≠ 0 ∧ Pair P Q ∧
    P * N = 0 ∧ N * P = N ∧ Q * N = N ∧ N * Q = 0 ∧ P * N ≠ N * P ∧
    Split (part P) (part Q) ∧ Q ∈ part Q ∧ Q * N ∉ part Q ∧
    ¬ (part Q).IsTwoSided ∧
    coords P Q Q * coords P Q N = 0 ∧ coords P Q (Q*N) ≠ 0 ∧
    coords P Q (Q*N) ≠ coords P Q Q * coords P Q N := by
  obtain ⟨hp, hn, hq⟩ := entries
  obtain ⟨pn, np, qn, nq⟩ := products
  obtain ⟨zero, nonzero⟩ := lostEntry
  exact ⟨hp, hq, hn, diagonals, pn, np, qn, nq, by rw [pn, np]; exact Ne.symm hn,
    additive diagonals, generator Q, escape,
    fun h => escape (h.mul_mem_of_left N (generator Q)),
    zero, nonzero, fun eq => nonzero (eq.trans zero)⟩

end Matrices

theorem triples :
    let e : R × R × R := (1, 0, 1)
    let f : R × R × R := (0, 1, 0)
    (∀ g : R × R × R, (∀ a b c, (a,b,c) * g = (a,0,c)) → g = e) ∧
    (∀ a b c, (a,b,c) * e = (a,0,c) ∧ e * (a,b,c) = (a,0,c) ∧
      (a,b,c) * f = (0,b,0)) ∧
    Pair e f ∧ (part e).IsTwoSided ∧ (part f).IsTwoSided ∧
    Identity (part e) e ∧ Identity (part f) f ∧
    (∃ p : (R × R × R) ≃+* part e × part f, ∀ r, p r = coords e f r) ∧
    ((1 : R) = 0 → e = 0 ∧ f = 0) := by
  let e : R × R × R := (1, 0, 1)
  let f : R × R × R := (0, 1, 0)
  have forced : ∀ g : R × R × R, (∀ a b c, (a,b,c) * g = (a,0,c)) → g = e := by
    intro g hg
    exact (one_mul g).symm.trans (hg 1 1 1)
  have calcTriple : ∀ a b c, (a,b,c) * e = (a,0,c) ∧ e * (a,b,c) = (a,0,c) ∧
      (a,b,c) * f = (0,b,0) := by
    intro a b c
    simp [e, f]
  have ce : Central e := by
    rintro ⟨a,b,c⟩
    exact (calcTriple a b c).2.1.trans (calcTriple a b c).1.symm
  have ee : e * e = e := (calcTriple 1 0 1).1
  have hf : 1 - e = f := by
    apply Prod.ext
    · exact sub_self _
    · exact Prod.ext (sub_zero _) (sub_self _)
  have result := ringProduct ee ce
  dsimp only at result
  rw [hf] at result
  obtain ⟨h, _, i, j, ie, jf, p, hp, _⟩ := result
  refine ⟨forced, calcTriple, h, i, j, ie, jf, ⟨p,hp⟩, ?_⟩
  intro u
  rw [u]
  exact ⟨rfl, rfl⟩

end Arche.RingSplitting
