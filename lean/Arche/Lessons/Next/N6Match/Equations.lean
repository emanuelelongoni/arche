import Arche.Lessons.Next.N6Match.Subgroups
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Tactic

/-!
Which inclusions are equalisers: x.cat.match.equations.solution.
In Lean `f ≫ g` is the prose `g ∘ f`. Monoids written with addition are written with multiplication
through `Multiplicative`, and `Mon` is the category of all monoids with all homomorphisms.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N6Match.Equations

open CategoryTheory Arche.Lessons.Category Multiplicative Subgroups
open Universal (Equaliser)
open OneObjectMonoids (Mon MonoidMap)

/-! ### Step 1, groups -/

/-- (a) `A₃` is the set where the sign and the trivial homomorphism agree. -/
theorem alternating : Equaliser (GrpCat.ofHom (alternatingGroup (Fin 3)).subtype)
    (GrpCat.ofHom (Equiv.Perm.sign : S3 →* ℤˣ)) (GrpCat.ofHom (1 : S3 →* ℤˣ)) :=
  inclusionEqualiser _ _ _ fun _ => Equiv.Perm.mem_alternatingGroup

/-- (b) `{e, (1 2)}` is the set where `λ` and `μ` agree. -/
theorem transposition : Equaliser (GrpCat.ofHom two.subtype)
    (GrpCat.ofHom lam3) (GrpCat.ofHom mu3) :=
  inclusionEqualiser _ _ _ agree3

/-! ### Step 2, epic inclusions -/

/-- cat.equalisers.epic: an epic arrow that is no isomorphism is not an equaliser. -/
theorem notEqualiser {C : Type*} [Category C] {E X : C} (e : E ⟶ X) (epic : Epi e)
    (no : ¬ IsIso e) : ¬ ∃ (Y : C) (f g : X ⟶ Y), Equaliser e f g := by
  rintro ⟨Y, f, g, h⟩
  have clauses := Equalisers.epic.1 e f g h
  exact no (clauses.2.1.1 (clauses.1.1 epic))

/-- The inclusion of the natural numbers in the integers, among monoids. -/
def natInt : Mon.mk (Multiplicative ℕ) ⟶ Mon.mk (Multiplicative ℤ) := OneObjectMonoids.inclusion

/-- (c), from cat.group.nat-int. -/
theorem naturals : ¬ ∃ (Y : Mon.{0}) (f g : Mon.mk (Multiplicative ℤ) ⟶ Y),
    Equaliser natInt f g :=
  have facts := OneObjectMonoids.natInt.{0}.2.2.2
  notEqualiser natInt facts.2.1 facts.2.2

/-- The inclusion of the integers in the fractions. -/
def intRat : CommRingCat.of ℤ ⟶ CommRingCat.of ℚ := CommRingCat.ofHom (Int.castRingHom ℚ)

/-- Step 2. Two homomorphisms of rings that agree on the integers agree on the fractions. -/
theorem fractions {R : Type*} [CommRing R] (g h : ℚ →+* R) (agree : ∀ m : ℤ, g m = h m) :
    g = h := by
  -- `g(1/n)` and `h(1/n)` are both inverse to `g(n) = h(n)`.
  have reciprocal (n : ℕ) (hn : n ≠ 0) : g (1 / (n : ℚ)) = h (1 / (n : ℚ)) := by
    have cancel : (1 / (n : ℚ)) * n = 1 := one_div_mul_cancel (Nat.cast_ne_zero.2 hn)
    have same : g (n : ℚ) = h (n : ℚ) := by exact_mod_cast agree n
    have left : g (1 / (n : ℚ)) * g (n : ℚ) = 1 := by rw [← map_mul, cancel, map_one]
    have right : g (n : ℚ) * h (1 / (n : ℚ)) = 1 := by
      rw [same, ← map_mul, mul_comm, cancel, map_one]
    exact left_inv_eq_right_inv left right
  ext q
  have split : q = (q.num : ℚ) * (1 / (q.den : ℚ)) := by
    rw [mul_one_div, Rat.num_div_den]
  rw [split, map_mul, map_mul, agree, reciprocal _ q.den_nz]

theorem intRat_epic : Epi intRat where
  left_cancellation g h same := CommRingCat.hom_ext (fractions g.hom h.hom fun m =>
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom same) m)

/-- `1/2` is not an integer. -/
theorem notSurjective : ¬ Function.Surjective (fun m : ℤ => (m : ℚ)) := by
  intro all
  obtain ⟨m, hm⟩ := all (1 / 2)
  have double : ((2 * m : ℤ) : ℚ) = (1 : ℤ) := by
    push_cast
    rw [show (m : ℚ) = 1 / 2 from hm]
    norm_num
  have := Int.cast_injective double
  omega

theorem intRat_notIso : ¬ IsIso intRat := by
  intro iso
  apply notSurjective
  intro q
  exact ⟨(inv intRat).hom q,
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (IsIso.inv_hom_id intRat)) q⟩

/-- (e). -/
theorem integers : ¬ ∃ (Y : CommRingCat.{0}) (f g : CommRingCat.of ℚ ⟶ Y),
    Equaliser intRat f g :=
  notEqualiser intRat intRat_epic intRat_notIso

/-! ### Step 3, a number line with two ones -/

/-- The set `{0, 1, 1', 2, 3, …}`. -/
inductive Line : Type
  | number (n : ℕ)
  | otherOne
  deriving DecidableEq

namespace Line

/-- Each element has its number as size, and `1'` has the size `1`. -/
def size : Line → ℕ
  | number n => n
  | otherOne => 1

/-- `0` is neutral, and otherwise the sum is the number that is the sum of the sizes. -/
def plus (x y : Line) : Line :=
  if x = number 0 then y else if y = number 0 then x else number (x.size + y.size)

theorem zero_plus (y : Line) : plus (number 0) y = y := ite_eq_left rfl

theorem plus_zero (x : Line) : plus x (number 0) = x := by
  by_cases h : x = number 0
  · rw [h, zero_plus]
  · rw [plus, ite_eq_right h, ite_eq_left rfl]

theorem plus_other {x y : Line} (hx : x ≠ number 0) (hy : y ≠ number 0) :
    plus x y = number (x.size + y.size) := by rw [plus, ite_eq_right hx, ite_eq_right hy]

theorem size_pos {x : Line} (hx : x ≠ number 0) : 1 ≤ x.size := by
  cases x with
  | number n => exact Nat.one_le_iff_ne_zero.2 fun h => hx (congrArg number h)
  | otherOne => exact le_rfl

/-- A sum of two elements other than `0` has at least the size `2`. -/
theorem two_le {x y : Line} (hx : x ≠ number 0) (hy : y ≠ number 0) : 2 ≤ x.size + y.size :=
  Nat.add_le_add (size_pos hx) (size_pos hy)

theorem plus_ne {x y : Line} (hx : x ≠ number 0) (hy : y ≠ number 0) : plus x y ≠ number 0 := by
  rw [plus_other hx hy]
  intro h
  have := two_le hx hy
  have := number.inj h
  omega

/-- An element `0` can be left out; otherwise both sides are the sum of the three sizes. -/
theorem associative (x y z : Line) : plus (plus x y) z = plus x (plus y z) := by
  by_cases hx : x = number 0
  · rw [hx, zero_plus, zero_plus]
  by_cases hy : y = number 0
  · rw [hy, plus_zero, zero_plus]
  by_cases hz : z = number 0
  · rw [hz, plus_zero, plus_zero]
  rw [plus_other (plus_ne hx hy) hz, plus_other hx (plus_ne hy hz), plus_other hx hy,
    plus_other hy hz]
  exact congrArg number (Nat.add_assoc _ _ _)

end Line

open Line

/-- The operation of `N`, written as a product. -/
instance : Monoid Line where
  one := number 0
  mul := plus
  mul_assoc := associative
  one_mul := zero_plus
  mul_one := plus_zero

/-- A map from the numbers that sends `0` to `0`, is right from `2` on and keeps the sizes is a
homomorphism, since a sum of two numbers other than `0` is never `1`. -/
def sizeMap (v : ℕ → Line) (zero : v 0 = number 0) (large : ∀ n, 2 ≤ n → v n = number n)
    (sizes : ∀ n, (v n).size = n) : MonoidMap (Multiplicative ℕ) Line where
  val x := v (toAdd x)
  unit := zero
  product x y := by
    change v (toAdd x + toAdd y) = plus (v (toAdd x)) (v (toAdd y))
    generalize toAdd x = m
    generalize toAdd y = n
    have nonzero {k : ℕ} (hk : k ≠ 0) : v k ≠ number 0 := fun h =>
      hk ((sizes k).symm.trans (congrArg size h))
    by_cases hm : m = 0
    · rw [hm, zero, zero_plus, Nat.zero_add]
    by_cases hn : n = 0
    · rw [hn, zero, plus_zero, Nat.add_zero]
    rw [plus_other (nonzero hm) (nonzero hn), sizes, sizes, large _ (by omega)]

/-- `f` sends each number to the element with the same name. -/
def same : MonoidMap (Multiplicative ℕ) Line :=
  sizeMap number rfl (fun _ _ => rfl) fun _ => rfl

/-- `g` does the same, except that `g(1) = 1'`. -/
def swapped : MonoidMap (Multiplicative ℕ) Line :=
  sizeMap (fun n => if n = 1 then otherOne else number n) rfl
    (fun n hn => ite_eq_right (by omega)) fun n => by
      split_ifs with h
      · exact h.symm
      · rfl

/-- The two agree at all numbers except `1`. -/
theorem agree_iff (x : Multiplicative ℕ) : same.val x = swapped.val x ↔ toAdd x ≠ 1 := by
  change number (toAdd x) = (if toAdd x = 1 then otherOne else number (toAdd x)) ↔ _
  split_ifs with h
  · exact ⟨fun e => e.elim, fun e => (e h).elim⟩
  · exact ⟨fun _ => h, fun _ => rfl⟩

/-- The numbers `0, 2, 3, 4, …` with addition. -/
def withoutOne : Submonoid (Multiplicative ℕ) where
  carrier := {x | toAdd x ≠ 1}
  one_mem' := Nat.zero_ne_one
  mul_mem' {x y} hx hy := by
    change toAdd x + toAdd y ≠ 1
    change toAdd x ≠ 1 at hx
    change toAdd y ≠ 1 at hy
    omega

/-- The inclusion of a submonoid among monoids. -/
def inclusion {M : Type} [Monoid M] (S : Submonoid M) : Mon.mk S ⟶ Mon.mk M :=
  (⟨Subtype.val, fun _ _ => rfl, rfl⟩ : MonoidMap S M)

/-- cat.equaliser-examples.monoids for a submonoid that is given in another way. -/
theorem submonoidEqualiser {M N : Type} [Monoid M] [Monoid N] (S : Submonoid M)
    (f g : MonoidMap M N) (agree : ∀ x, x ∈ S ↔ f.val x = g.val x) :
    Equaliser (C := Mon.{0}) (Y := Mon.mk N) (inclusion S) f g where
  fork := MonoidMap.ext fun x : S => (agree x.1).1 x.2
  mediate T k h := by
    obtain ⟨u, hu, _⟩ := (EqualiserExamples.monEqualiser (A := Mon.mk M) (B := Mon.mk N)
      f g).mediate T k h
    have values (t : T.carrier) : (u.val t).1 = k.val t :=
      congrFun (congrArg MonoidMap.val hu) t
    have product (s t : T.carrier) : (u.val (s * t)).1 = (u.val s).1 * (u.val t).1 :=
      congrArg Subtype.val (u.product s t)
    have unit : (u.val 1).1 = 1 := congrArg Subtype.val u.unit
    let v : MonoidMap T.carrier S :=
      ⟨fun t => ⟨(u.val t).1, (agree _).2 (u.val t).2⟩, fun s t => Subtype.ext (product s t),
        Subtype.ext unit⟩
    refine ⟨v, MonoidMap.ext values, fun w hw => MonoidMap.ext fun t => Subtype.ext ?_⟩
    exact (congrFun (congrArg MonoidMap.val hw) t).trans (values t).symm

/-- (d). -/
theorem gap : Equaliser (C := Mon.{0}) (Y := Mon.mk Line) (inclusion withoutOne) same swapped :=
  submonoidEqualiser withoutOne same swapped fun x => (agree_iff x).symm

/-- x.cat.match.equations.solution, parts (a) to (e). -/
theorem equations :
    -- (a) `A₃` in `S₃` is the equaliser of the sign and the trivial homomorphism.
    Equaliser (GrpCat.ofHom (alternatingGroup (Fin 3)).subtype)
      (GrpCat.ofHom (Equiv.Perm.sign : S3 →* ℤˣ)) (GrpCat.ofHom (1 : S3 →* ℤˣ)) ∧
    -- (b) `{e, (1 2)}` in `S₃` is the equaliser of `λ` and `μ`.
    ((∀ y, y ∈ two ↔ y = 1 ∨ y = Equiv.swap 0 1) ∧
      (∀ y : S3, (∀ i : Fin 3, lam3 y i.castSucc = (y i).castSucc) ∧ lam3 y 3 = 3) ∧
      (∀ y : S3, mu3 y = Equiv.swap 2 3 * lam3 y * Equiv.swap 2 3) ∧
      Equaliser (GrpCat.ofHom two.subtype) (GrpCat.ofHom lam3) (GrpCat.ofHom mu3)) ∧
    -- (c) The natural numbers in the integers, among monoids: no equaliser.
    ((∀ x, natInt.val x = ofAdd ((toAdd x : ℕ) : ℤ)) ∧
      ¬ ∃ (Y : Mon.{0}) (f g : Mon.mk (Multiplicative ℤ) ⟶ Y), Equaliser natInt f g) ∧
    -- (d) The numbers without `1` in all numbers, among monoids, with the number line `N`.
    ((∀ x, x ∈ withoutOne ↔ toAdd x ≠ 1) ∧
      (∀ n : ℕ, same.val (ofAdd n) = number n) ∧
      (∀ n : ℕ, swapped.val (ofAdd n) = if n = 1 then otherOne else number n) ∧
      Equaliser (C := Mon.{0}) (Y := Mon.mk Line) (inclusion withoutOne) same swapped) ∧
    -- (e) The integers in the fractions, among commutative rings: no equaliser.
    ¬ ∃ (Y : CommRingCat.{0}) (f g : CommRingCat.of ℚ ⟶ Y), Equaliser intRat f g :=
  ⟨alternating, ⟨mem_two, lam3_values, fun _ => rfl, transposition⟩, ⟨fun _ => rfl, naturals⟩,
    ⟨fun _ => Iff.rfl, fun _ => rfl, fun _ => rfl, gap⟩, integers⟩

end Arche.Lessons.Next.N6Match.Equations
