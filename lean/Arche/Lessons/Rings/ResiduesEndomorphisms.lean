import Arche.Lessons.Rings.Residues
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Tactic.Ring

set_option autoImplicit false
noncomputable section
namespace Arche.Residues

/-- x.ring.residues.endomorphisms.solution, step 1. The additive quotient ℚ/ℤ. -/
abbrev Circle := ℚ ⧸ (Int.castAddHom ℚ).range

/-- x.ring.residues.endomorphisms.solution, step 1. The class [q]. -/
def point (q : ℚ) : Circle := QuotientAddGroup.mk q

/-- x.ring.residues.endomorphisms.solution, step 1. The additive map underlying bracket notation. -/
private def bracket : ℚ →+ Circle := QuotientAddGroup.mk' _

/-- x.ring.residues.endomorphisms.solution, step 1. Positive denominators are nonzero. -/
private theorem nz (n : Modulus) : (n.val : ℚ) ≠ 0 :=
  Nat.cast_ne_zero.mpr n.property.ne'

/-- x.ring.residues.endomorphisms.solution, step 1. Equality is divisibility of the numerator difference. -/
theorem pointEq (n : Modulus) (a b : ℤ) :
    point (a / n.val) = point (b / n.val) ↔ (a : ZMod n.val) = b := by
  rw [eq_comm, eq_comm (a := (a : ZMod n.val)), ZMod.intCast_eq_intCast_iff_dvd_sub]
  unfold point
  rw [QuotientAddGroup.eq, add_comm, ← sub_eq_add_neg, ← sub_div]
  change (∃ t : ℤ, (t : ℚ) = _) ↔ _
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    rw [eq_div_iff (nz n), mul_comm] at ht
    exact_mod_cast ht.symm
  · rintro ⟨t, ht⟩
    refine ⟨t, (eq_div_iff (nz n)).2 ?_⟩
    rw [mul_comm]
    exact_mod_cast ht.symm

/-- x.ring.residues.endomorphisms.solution, step 1. Choose a representative and descend by pointEq. -/
private def fracValue (n : Modulus) (y : ZMod n.val) : Circle :=
  point (((ZMod.intCast_surjective y).choose : ℤ) / (n.val : ℚ))

/-- x.ring.residues.endomorphisms.solution, step 1. Independence of the chosen representative. -/
private theorem fracCast (n : Modulus) (a : ℤ) :
    fracValue n a = point (a / n.val) :=
  (pointEq n _ _).2 (ZMod.intCast_surjective (a : ZMod n.val)).choose_spec

/-- x.ring.residues.endomorphisms.solution, step 1. Addition at a fixed denominator. -/
private theorem pointSum (n : Modulus) (a b : ℤ) :
    point (((a + b : ℤ) : ℚ) / n.val) = point (a / n.val) + point (b / n.val) := by
  rw [Int.cast_add, add_div]
  exact map_add bracket _ _

/-- x.ring.residues.endomorphisms.solution, step 1. The additive map eₙ. -/
def fraction (n : Modulus) : ZMod n.val →+ Circle where
  toFun := fracValue n
  map_zero' := by simpa [point] using fracCast n 0
  map_add' := by
    intro x y
    obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
    obtain ⟨b, rfl⟩ := ZMod.intCast_surjective y
    rw [← Int.cast_add, fracCast, fracCast, fracCast, pointSum]

/-- x.ring.residues.endomorphisms.solution, step 1. Evaluation on integer representatives. -/
theorem fractionAt (n : Modulus) (a : ℤ) :
    fraction n (a : ZMod n.val) = point (a / n.val) := fracCast n a

/-- x.ring.residues.endomorphisms.solution, step 1. Injectivity. -/
theorem fractionInjective (n : Modulus) : Function.Injective (fraction n) := by
  intro x y
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
  obtain ⟨b, rfl⟩ := ZMod.intCast_surjective y
  rw [fractionAt, fractionAt, pointEq]
  exact id

/-- x.ring.residues.endomorphisms.solution, step 1. The image consists exactly of classes killed by n. -/
theorem fractionImage (n : Modulus) (z : Circle) :
    (∃ y, fraction n y = z) ↔ n.val • z = 0 := by
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨a, rfl⟩ := ZMod.intCast_surjective y
    rw [fractionAt]
    change n.val • bracket _ = 0
    rw [← map_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ (nz n)]
    exact (QuotientAddGroup.eq_zero_iff _).2 ⟨a, rfl⟩
  · obtain ⟨q, rfl⟩ := QuotientAddGroup.mk'_surjective (Int.castAddHom ℚ).range z
    change n.val • bracket q = 0 → _
    rw [← map_nsmul, nsmul_eq_mul]
    intro h
    obtain ⟨a, ha⟩ := (QuotientAddGroup.eq_zero_iff _).1 h
    change (a : ℚ) = n.val * q at ha
    refine ⟨a, ?_⟩
    rw [fractionAt, ha, mul_div_cancel_left₀ _ (nz n)]
    rfl

/-- x.ring.residues.endomorphisms.solution, step 2. Change denominator on an integer representative. -/
theorem fractionReduce (m n : Modulus) (k : ℕ) (h : n.val = m.val * k) (y : ZMod n.val) :
    fraction m (reduceAll m n ⟨k, h⟩ y) = k • fraction n y := by
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective y
  rw [map_intCast, fractionAt, fractionAt]
  change bracket _ = k • bracket _
  rw [← map_nsmul, nsmul_eq_mul, ← mul_div_assoc]
  apply congrArg bracket
  apply (div_eq_div_iff (nz m) (nz n)).2
  rw [h, Nat.cast_mul]
  ring


/-- x.ring.residues.endomorphisms.solution, step 3. The class of one. -/
private theorem fractionOne (n : Modulus) : fraction n 1 = point (1 / n.val) := by
  simpa using fractionAt n 1

/-- x.ring.residues.endomorphisms.solution, step 3. Existence and uniqueness from annihilation. -/
theorem numeratorUnique (f : AddMonoid.End Circle) (n : Modulus) :
    ∃! y : ZMod n.val, fraction n y = f (point (1 / n.val)) := by
  have killed := (fractionImage n _).1 ⟨1, fractionOne n⟩
  obtain ⟨y, hy⟩ := (fractionImage n (f (point (1 / n.val)))).2 (by
    rw [← map_nsmul, killed, map_zero])
  exact ⟨y, hy, fun z hz => fractionInjective n (hz.trans hy.symm)⟩

/-- x.ring.residues.endomorphisms.solution, step 3. Φ is compatible by changing denominators on the class and on one. -/
def numerators (f : AddMonoid.End Circle) : families reduceAll := by
  let y := fun n => (numeratorUnique f n).choose
  have spec (n : Modulus) : fraction n (y n) = f (point (1 / n.val)) :=
    (numeratorUnique f n).choose_spec.1
  refine ⟨y, ?_⟩
  intro m n d
  obtain ⟨k, hk⟩ := d
  apply fractionInjective m
  have unit := fractionReduce m n k hk 1
  rw [map_one, fractionOne, fractionOne] at unit
  rw [fractionReduce m n k hk, spec, spec, unit, map_nsmul]

/-- x.ring.residues.endomorphisms.solution, step 3. Equation (2). -/
theorem numeratorsAt (f : AddMonoid.End Circle) (n : Modulus) :
    fraction n ((numerators f).val n) = f (point (1 / n.val)) :=
  (numeratorUnique f n).choose_spec.1

/-- x.ring.residues.endomorphisms.solution, step 3. The unique bounded representative in the hint. -/
theorem numeratorBounded (f : AddMonoid.End Circle) (n : Modulus) :
    ∃! g : ℕ, g < n.val ∧ f (point (1 / n.val)) = point (g / n.val) ∧
      (g : ZMod n.val) = (numerators f).val n := by
  let : NeZero n.val := ⟨n.property.ne'⟩
  let y := (numerators f).val n
  refine ⟨y.val, ⟨ZMod.val_lt y, ?_, ZMod.natCast_zmod_val y⟩, ?_⟩
  · rw [← numeratorsAt]
    simpa [y] using fractionAt n (y.val : ℤ)
  · intro g hg
    exact (ZMod.val_natCast_of_lt hg.1).symm.trans (congrArg ZMod.val hg.2.2)

/-- x.ring.residues.endomorphisms.solution, step 4. Every class has a fraction presentation. -/
private theorem present (z : Circle) : ∃ n : Modulus, ∃ a : ℤ, point (a / n.val) = z := by
  obtain ⟨q, rfl⟩ := QuotientAddGroup.mk'_surjective (Int.castAddHom ℚ).range z
  exact ⟨⟨q.den, q.den_pos⟩, q.num, congrArg point q.num_div_den⟩

/-- x.ring.residues.endomorphisms.solution, step 4. Rewrite a fraction over a multiple of its denominator. -/
private theorem scalePoint (a : ℤ) (n N : Modulus) (k : ℕ) (h : N.val = n.val * k) :
    point (((a * k : ℤ) : ℚ) / N.val) = point (a / n.val) := by
  apply congrArg point
  apply (div_eq_div_iff (nz N) (nz n)).2
  rw [h, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
  ring

/-- x.ring.residues.endomorphisms.solution, step 4. Independence via N = nm and annihilation of the difference. -/
theorem extendWellDefined (x : families reduceAll) (a b : ℤ) (n m : Modulus)
    (h : point (a / n.val) = point (b / m.val)) :
    a • fraction n (x.val n) = b • fraction m (x.val m) := by
  let N : Modulus := ⟨n.val * m.val, Nat.mul_pos n.property m.property⟩
  have hm : N.val = m.val * n.val := Nat.mul_comm _ _
  have hn' := fractionReduce n N m.val rfl (x.val N)
  have hm' := fractionReduce m N n.val hm (x.val N)
  rw [x.property] at hn' hm'
  have eq := (scalePoint a n N m.val rfl).trans (h.trans (scalePoint b m N n.val hm).symm)
  have castEq := (pointEq N _ _).1 eq
  obtain ⟨t, ht⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ N.val).1 castEq.symm
  have killed := (fractionImage N _).1 ⟨x.val N, rfl⟩
  rw [hn', hm', ← Nat.cast_smul_eq_nsmul ℤ, ← Nat.cast_smul_eq_nsmul ℤ,
    ← mul_smul, ← mul_smul, ← sub_eq_zero, ← sub_smul, ht, mul_comm, mul_smul,
    Nat.cast_smul_eq_nsmul, killed, smul_zero]


/-- x.ring.residues.endomorphisms.solution, step 4. Evaluate (3) on a chosen presentation. -/
private def actionValue (x : families reduceAll) (z : Circle) : Circle :=
  (present z).choose_spec.choose • fraction (present z).choose (x.val (present z).choose)

/-- x.ring.residues.endomorphisms.solution, step 4. Equation (3) holds on every presentation. -/
private theorem actionAt (x : families reduceAll) (a : ℤ) (n : Modulus) :
    actionValue x (point (a / n.val)) = a • fraction n (x.val n) :=
  extendWellDefined x _ a _ n (present _).choose_spec.choose_spec

/-- x.ring.residues.endomorphisms.solution, step 4. Ψ preserves sums by passing to a common denominator. -/
def extend (x : families reduceAll) : AddMonoid.End Circle where
  toFun := actionValue x
  map_zero' := by simpa [point] using actionAt x 0 ⟨1, Nat.one_pos⟩
  map_add' := by
    intro z w
    obtain ⟨n, a, rfl⟩ := present z
    obtain ⟨m, b, rfl⟩ := present w
    let N : Modulus := ⟨n.val * m.val, Nat.mul_pos n.property m.property⟩
    rw [← scalePoint a n N m.val rfl, ← scalePoint b m N n.val (Nat.mul_comm _ _),
      ← pointSum, actionAt, actionAt, actionAt, add_smul]

/-- x.ring.residues.endomorphisms.solution, step 4. Evaluation of Ψ. -/
theorem extendAt (x : families reduceAll) (a : ℤ) (n : Modulus) :
    extend x (point (a / n.val)) = a • fraction n (x.val n) := actionAt x a n

/-- x.ring.residues.endomorphisms.solution, step 5. Evaluate at 1/n to recover x. -/
theorem numeratorsExtend (x : families reduceAll) : numerators (extend x) = x := by
  apply Subtype.ext
  funext n
  apply fractionInjective n
  rw [numeratorsAt]
  simpa using extendAt x 1 n

/-- x.ring.residues.endomorphisms.solution, step 5. An integer multiple of [1/n]. -/
private theorem pointMultiple (a : ℤ) (n : Modulus) :
    a • point (1 / n.val) = point (a / n.val) := by
  change a • bracket _ = bracket _
  rw [← map_zsmul, zsmul_eq_mul, ← mul_div_assoc, mul_one]

/-- x.ring.residues.endomorphisms.solution, step 5. Evaluate at a/n to recover f. -/
theorem extendNumerators (f : AddMonoid.End Circle) : extend (numerators f) = f := by
  apply AddMonoidHom.ext
  intro z
  obtain ⟨n, a, rfl⟩ := present z
  change extend (numerators f) (point (a / n.val)) = f (point (a / n.val))
  rw [extendAt, numeratorsAt, ← map_zsmul, pointMultiple]

/-- x.ring.residues.endomorphisms.solution, step 6. Numerators of sums. -/
theorem numeratorsAdd (f h : AddMonoid.End Circle) :
    numerators (f + h) = numerators f + numerators h := by
  apply Subtype.ext
  funext n
  apply fractionInjective n
  change fraction n _ = fraction n ((numerators f).val n + (numerators h).val n)
  rw [numeratorsAt, map_add, numeratorsAt, numeratorsAt]
  rfl

/-- x.ring.residues.endomorphisms.solution, step 6. Numerators of the identity. -/
theorem numeratorsOne : numerators 1 = 1 := by
  apply Subtype.ext
  funext n
  apply fractionInjective n
  change fraction n _ = fraction n 1
  rw [numeratorsAt, fractionOne]
  rfl

/-- x.ring.residues.endomorphisms.solution, step 6. Composition in the order f after h, on representatives a and b. -/
theorem numeratorsMul (f h : AddMonoid.End Circle) :
    numerators (f * h) = numerators f * numerators h := by
  apply Subtype.ext
  funext n
  apply fractionInjective n
  rw [numeratorsAt]
  change f (h (point (1 / n.val))) = fraction n ((numerators f).val n * (numerators h).val n)
  obtain ⟨a, ha⟩ := ZMod.intCast_surjective ((numerators f).val n)
  obtain ⟨b, hb⟩ := ZMod.intCast_surjective ((numerators h).val n)
  rw [← numeratorsAt h, ← hb, fractionAt, ← pointMultiple, map_zsmul, ← numeratorsAt f,
    ← ha, fractionAt, ← pointMultiple, ← mul_smul, mul_comm b, pointMultiple,
    ← Int.cast_mul, fractionAt]

/-- x.ring.residues.endomorphisms.solution, step 6. The explicit ring isomorphism Φ with inverse Ψ. -/
def endomorphismRing : AddMonoid.End Circle ≃+* families reduceAll where
  toFun := numerators
  invFun := extend
  left_inv := extendNumerators
  right_inv := numeratorsExtend
  map_add' := numeratorsAdd
  map_mul' := numeratorsMul

/-- x.ring.residues.endomorphisms.solution, steps 1–6. Both evaluation laws for the ring isomorphism. -/
theorem endomorphismSolution :
    ∃ Φ : AddMonoid.End Circle ≃+* families reduceAll,
      (∀ f (n : Modulus), fraction n ((Φ f).val n) = f (point (1 / n.val))) ∧
      ∀ x (a : ℤ) (n : Modulus), Φ.symm x (point (a / n.val)) = a • fraction n (x.val n) :=
  ⟨endomorphismRing, numeratorsAt, extendAt⟩

end Arche.Residues
