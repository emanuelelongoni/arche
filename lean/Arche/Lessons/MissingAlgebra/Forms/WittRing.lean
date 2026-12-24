import Mathlib.Tactic
import Arche.Lessons.MissingAlgebra.Forms.Decomposition
import Arche.Lessons.MissingAlgebra.Forms.Tensor

namespace Arche.Lessons.MissingAlgebra.Forms.WittRing
open Module Shared Tensor Decomposition Arche.Lessons.Forms.Cancellation TensorProduct
open LinearMap (BilinForm)

noncomputable section
universe u

/-- A space of finite dimension with a nondegenerate quadratic form. -/
structure Space (K : Type u) [Field K] where
  V : Type u
  [grp : AddCommGroup V]
  [mod : Module K V]
  [fin : FiniteDimensional K V]
  b : BilinForm K V
  symm : b.IsSymm
  nondeg : b.Nondegenerate

attribute [instance] Space.grp Space.mod Space.fin

variable {K : Type u} [Field K]

namespace Space
/-- Isometric spaces. -/
def Iso (X Y : Space K) : Prop := Isom X.b Y.b

/-- The orthogonal sum. -/
def sum (X Y : Space K) : Space K :=
  ⟨X.V × Y.V, orthSum X.b Y.b, symSum X.symm Y.symm,
    sum_nondegenerate X.symm Y.symm X.nondeg Y.nondeg⟩

/-- The same space with the form `-q`. -/
def neg (X : Space K) : Space K :=
  ⟨X.V, -X.b, ⟨fun x y => congrArg Neg.neg (X.symm.eq x y)⟩,
    nondegenerate_of ⟨fun x y => congrArg Neg.neg (X.symm.eq x y)⟩ fun x hx =>
      X.nondeg.1 x fun y => neg_eq_zero.mp (hx y)⟩

/-- The space `0`. -/
def zero : Space K :=
  ⟨PUnit, 0, ⟨fun _ _ => rfl⟩, nondegenerate_of ⟨fun _ _ => rfl⟩ fun _ _ => rfl⟩

instance : Subsingleton (zero (K := K)).V := inferInstanceAs (Subsingleton PUnit)

/-- The form `⟨a⟩`. -/
def one (a : K) (ha : a ≠ 0) : Space K := ⟨K, line K a, line_symm a, line_nondegenerate ha⟩

variable [two : NeZero (2 : K)]

/-- The product `V ⊗ V'`. -/
def mul (X Y : Space K) : Space K :=
  ⟨X.V ⊗[K] Y.V, tens X.b Y.b, tens_symm X.symm Y.symm,
    tens_nondegenerate two.ne X.symm Y.symm X.nondeg Y.nondeg⟩

/-- The sum of `r` hyperbolic planes. -/
def planes (K : Type u) [Field K] [two : NeZero (2 : K)] (r : ℕ) : Space K :=
  ⟨Fin r → K × K, hyp K r, hyp_symm r, hyp_nondegenerate two.ne r⟩

end Space
open Space
variable [two : NeZero (2 : K)]

/-- `V ∼ V'`: the anisotropic parts are isometric. -/
def Similar (X Y : Space K) : Prop :=
  ∃ (r s : ℕ) (P Q : Space K), Aniso P.b ∧ Aniso Q.b ∧ X.Iso ((planes K r).sum P) ∧
    Y.Iso ((planes K s).sum Q) ∧ P.Iso Q

/-- Every space has an anisotropic part, by Witt's decomposition. -/
lemma part (X : Space K) : ∃ (r : ℕ) (P : Space K), Aniso P.b ∧ X.Iso ((planes K r).sum P) := by
  obtain ⟨r, W, _, _, c, _, sc, an, i⟩ := existence two.ne _ rfl X.symm X.nondeg
  -- An anisotropic form is nondegenerate.
  have nd : c.Nondegenerate := nondegenerate_of sc fun x hx => by
    by_contra ne
    exact an x ne (hx x)
  exact ⟨r, ⟨W, c, sc, nd⟩, an, i⟩

/-- The anisotropic part and the number of planes are unique. -/
lemma part_unique {P Q : Space K} (hP : Aniso P.b) (hQ : Aniso Q.b) {r s : ℕ}
    (h : ((planes K r).sum P).Iso ((planes K s).sum Q)) : r = s ∧ P.Iso Q :=
  uniqueness two.ne P.symm Q.symm hP hQ h

omit two in
/-- `(A ⊥ B) ⊥ C ≅ (A ⊥ C) ⊥ B`. -/
lemma swap (A B C : Space K) : ((A.sum B).sum C).Iso ((A.sum C).sum B) :=
  (sum_assoc _ _ _).trans (((Isom.refl _).sum (sum_comm _ _)).trans (sum_assoc _ _ _).symm)

/-- Step 1. `V ∼ V'` if and only if `V ⊥ H^r ≅ V' ⊥ H^s` for some `r, s`. -/
theorem similar_iff (X Y : Space K) :
    Similar X Y ↔ ∃ r s, (X.sum (planes K r)).Iso (Y.sum (planes K s)) := by
  constructor
  · -- Add planes until both sides have the same number of them.
    rintro ⟨r, s, P, Q, _, _, iX, iY, i⟩
    refine ⟨s, r, ?_⟩
    have a : (X.sum (planes K s)).Iso (((planes K r).sum (planes K s)).sum P) :=
      (iX.sum (Isom.refl _)).trans (swap _ _ _)
    have b : (Y.sum (planes K r)).Iso (((planes K s).sum (planes K r)).sum Q) :=
      (iY.sum (Isom.refl _)).trans (swap _ _ _)
    exact a.trans (((sum_comm _ _).sum i).trans b.symm)
  · -- `V ⊥ H^r` has the anisotropic part of `V`.
    rintro ⟨r, s, i⟩
    obtain ⟨k, P, hP, iX⟩ := part X
    obtain ⟨l, Q, hQ, iY⟩ := part Y
    refine ⟨k, l, P, Q, hP, hQ, iX, iY, ?_⟩
    have a : (X.sum (planes K r)).Iso ((planes K (k + r)).sum P) :=
      (iX.sum (Isom.refl _)).trans ((swap _ _ _).trans ((hyp_add k r).symm.sum (Isom.refl _)))
    have b : (Y.sum (planes K s)).Iso ((planes K (l + s)).sum Q) :=
      (iY.sum (Isom.refl _)).trans ((swap _ _ _).trans ((hyp_add l s).symm.sum (Isom.refl _)))
    exact (part_unique hP hQ (a.symm.trans (i.trans b))).2

lemma similar_of_iso {X Y : Space K} (h : X.Iso Y) : Similar X Y :=
  (similar_iff X Y).mpr ⟨0, 0, h.sum (Isom.refl _)⟩

lemma Similar.symm {X Y : Space K} : Similar X Y → Similar Y X :=
  fun ⟨r, s, P, Q, hP, hQ, a, b, i⟩ => ⟨s, r, Q, P, hQ, hP, b, a, Isom.symm i⟩

lemma Similar.trans {X Y Z : Space K} : Similar X Y → Similar Y Z → Similar X Z := by
  rintro ⟨r, s, P, Q, hP, hQ, a, b, i⟩ ⟨r', s', P', Q', hP', hQ', a', b', i'⟩
  have m := (part_unique hQ hP' ((Isom.symm b).trans a')).2
  exact ⟨r, s', P, Q', hP, hQ', a, b', Isom.trans i (Isom.trans m i')⟩

/-- Step 3, the sum. -/
lemma similar_sum_left {X Y : Space K} (h : Similar X Y) (Z : Space K) :
    Similar (X.sum Z) (Y.sum Z) := by
  obtain ⟨r, s, i⟩ := (similar_iff X Y).mp h
  exact (similar_iff _ _).mpr ⟨r, s, (swap X Z _).trans
    ((Isom.sum i (Isom.refl _)).trans (swap Y _ Z))⟩

/-- The product distributes over the sum, on both sides. -/
lemma mul_sum (X Y Z : Space K) : (X.mul (Y.sum Z)).Iso ((X.mul Y).sum (X.mul Z)) :=
  tens_sum _ _ _
lemma mul_comm' (X Y : Space K) : (X.mul Y).Iso (Y.mul X) := tens_comm _ _
lemma mul_congr {X X' Y Y' : Space K} (h : X.Iso X') (h' : Y.Iso Y') :
    (X.mul Y).Iso (X'.mul Y') := tens_congr two.ne X.symm X'.symm Y.symm Y'.symm h h'

/-- Step 3, the product. -/
lemma similar_mul_left {X Y : Space K} (h : Similar X Y) (Z : Space K) :
    Similar (X.mul Z) (Y.mul Z) := by
  obtain ⟨r, s, i⟩ := (similar_iff X Y).mp h
  -- `Z ⊗ (X ⊥ H^r) ≅ Z ⊗ X ⊥ H^m`.
  have ex (A : Space K) (r : ℕ) : ∃ m, (Z.mul (A.sum (planes K r))).Iso
      ((A.mul Z).sum (planes K m)) := by
    obtain ⟨m, hm⟩ := tens_hyp two.ne Z.symm Z.nondeg r
    exact ⟨m, (mul_sum _ _ _).trans ((mul_comm' _ _).sum hm)⟩
  obtain ⟨m, hm⟩ := ex X r
  obtain ⟨n, hn⟩ := ex Y s
  exact (similar_iff _ _).mpr ⟨m, n, (Isom.symm hm).trans ((mul_congr (Isom.refl _) i).trans hn)⟩

omit two in
lemma sum_comm' (X Y : Space K) : (X.sum Y).Iso (Y.sum X) := Shared.sum_comm _ _

/-- Step 3. The operations do not depend on the spaces in the classes. -/
theorem wellDefined {X X' Y Y' : Space K} (h : Similar X X') (h' : Similar Y Y') :
    Similar (X.sum Y) (X'.sum Y') ∧ Similar (X.mul Y) (X'.mul Y') := by
  constructor
  · refine (similar_sum_left h Y).trans ((similar_of_iso (sum_comm' _ _)).trans ?_)
    exact (similar_sum_left h' X').trans (similar_of_iso (sum_comm' _ _))
  · refine (similar_mul_left h Y).trans ((similar_of_iso (mul_comm' _ _)).trans ?_)
    exact (similar_mul_left h' X').trans (similar_of_iso (mul_comm' _ _))

variable (K) in
/-- The relation of Witt equivalence. -/
def setoid : Setoid (Space K) :=
  ⟨Similar, fun _ => similar_of_iso (Isom.refl _), Similar.symm, Similar.trans⟩

variable (K) in
/-- The Witt ring as a set of classes. -/
def W := Quotient (setoid K)

/-- The class of a space. -/
def cls (X : Space K) : W K := Quotient.mk (setoid K) X

lemma cls_eq {X Y : Space K} : cls X = cls Y ↔ Similar X Y := Quotient.eq (r := setoid K)
lemma cls_iso {X Y : Space K} (h : X.Iso Y) : cls X = cls Y := cls_eq.mpr (similar_of_iso h)

lemma cls_induction {p : W K → Prop} (h : ∀ X, p (cls X)) (x : W K) : p x := Quotient.ind h x

instance : Add (W K) :=
  ⟨Quotient.map₂ (sa := setoid K) (sb := setoid K) (sc := setoid K) Space.sum
    fun _ _ h _ _ h' => (wellDefined h h').1⟩
instance : Mul (W K) :=
  ⟨Quotient.map₂ (sa := setoid K) (sb := setoid K) (sc := setoid K) Space.mul
    fun _ _ h _ _ h' => (wellDefined h h').2⟩
instance : Zero (W K) := ⟨cls Space.zero⟩
instance : One (W K) := ⟨cls (Space.one 1 one_ne_zero)⟩

lemma cls_add (X Y : Space K) : cls X + cls Y = cls (X.sum Y) := rfl
lemma cls_mul (X Y : Space K) : cls X * cls Y = cls (X.mul Y) := rfl

/-- Hyperbolic spaces have the class `0`. -/
lemma cls_planes (r : ℕ) : cls (planes K r) = 0 :=
  cls_eq.mpr ((similar_iff _ _).mpr ⟨0, r, by
    refine Isom.trans (sum_comm _ _) (Isom.trans ?_ (sum_zero _ _))
    exact Isom.symm (sum_zero (U := Fin 0 → K × K) _ _)⟩)

/-- Step 4. `(V, q) ⊥ (V, -q)` is hyperbolic, so it has the class `0`. -/
lemma cls_neg (X : Space K) : cls X.neg + cls X = 0 := by
  rw [cls_add, ← cls_planes (finrank K X.V)]
  exact cls_iso ((sum_comm _ _).trans (sum_neg two.ne X.symm X.nondeg))

lemma zero_add' (x : W K) : 0 + x = x := by
  induction x using cls_induction with
  | h X => exact cls_iso (Isom.symm (sum_zero (Space.zero (K := K)).b X.b))

lemma add_comm' (x y : W K) : x + y = y + x := by
  induction x using cls_induction with
  | h X => induction y using cls_induction with
    | h Y => exact cls_iso (sum_comm _ _)

lemma add_assoc' (x y z : W K) : x + y + z = x + (y + z) := by
  induction x using cls_induction with
  | h X => induction y using cls_induction with
    | h Y => induction z using cls_induction with
      | h Z => exact cls_iso (sum_assoc _ _ _)

/-- The negative: classes with `-q`. It is well defined, since negatives are unique. -/
instance : Neg (W K) :=
  ⟨Quotient.map (sa := setoid K) (sb := setoid K) Space.neg fun X Y h => cls_eq.mp (by
    have e : cls X = cls Y := cls_eq.mpr h
    calc cls X.neg = cls X.neg + (cls Y.neg + cls Y) := by rw [cls_neg, add_comm', zero_add']
      _ = cls Y.neg + (cls X.neg + cls X) := by
        rw [e, ← add_assoc', add_comm' (cls X.neg), add_assoc']
      _ = cls Y.neg := by rw [cls_neg, add_comm', zero_add'])⟩

/-- Step 4. The Witt ring is a commutative ring with identity. -/
instance ring : CommRing (W K) where
  add_assoc := add_assoc'
  zero_add := zero_add'
  add_zero x := (add_comm' x 0).trans (zero_add' x)
  add_comm := add_comm'
  neg_add_cancel x := cls_induction (p := fun x => -x + x = 0) cls_neg x
  mul_assoc x y z := by
    induction x using cls_induction with
    | h X => induction y using cls_induction with
      | h Y => induction z using cls_induction with
        | h Z => exact cls_iso (tens_assoc _ _ _)
  mul_comm x y := by
    induction x using cls_induction with
    | h X => induction y using cls_induction with
      | h Y => exact cls_iso (tens_comm _ _)
  one_mul x := cls_induction (p := fun x => 1 * x = x) (fun X => cls_iso (one_tens X.b)) x
  mul_one x := cls_induction (p := fun x => x * 1 = x)
    (fun X => cls_iso ((tens_comm _ _).trans (one_tens X.b))) x
  left_distrib x y z := by
    induction x using cls_induction with
    | h X => induction y using cls_induction with
      | h Y => induction z using cls_induction with
        | h Z => exact cls_iso (tens_sum _ _ _)
  right_distrib x y z := by
    induction x using cls_induction with
    | h X => induction y using cls_induction with
      | h Y => induction z using cls_induction with
        | h Z =>
          refine cls_iso ((tens_comm _ _).trans ((tens_sum _ _ _).trans ?_))
          exact (tens_comm _ _).sum (tens_comm _ _)
  zero_mul x := by
    induction x using cls_induction with
    | h X =>
      obtain ⟨m, hm⟩ := tens_hyp two.ne X.symm X.nondeg 0
      have e : cls ((planes K 0).mul X) = cls (planes K m) := cls_iso ((tens_comm _ _).trans hm)
      rwa [← cls_mul, cls_planes, cls_planes] at e
  mul_zero x := by
    induction x using cls_induction with
    | h X =>
      obtain ⟨m, hm⟩ := tens_hyp two.ne X.symm X.nondeg 0
      have e : cls (X.mul (planes K 0)) = cls (planes K m) := cls_iso hm
      rwa [← cls_mul, cls_planes, cls_planes] at e
  nsmul := nsmulRec
  zsmul := zsmulRec

omit two in
lemma Space.Iso.finrank {X Y : Space K} (h : X.Iso Y) : finrank K X.V = finrank K Y.V :=
  LinearEquiv.finrank_eq h.choose

/-- Step 5. Isometry is the same as equal dimension and equal class. -/
theorem iso_iff (X Y : Space K) :
    X.Iso Y ↔ finrank K X.V = finrank K Y.V ∧ cls X = cls Y := by
  refine ⟨fun h => ⟨h.finrank, cls_iso h⟩, fun ⟨dim, h⟩ => ?_⟩
  obtain ⟨r, s, P, Q, _, _, a, b, i⟩ := cls_eq.mp h
  have da := a.finrank
  have db := b.finrank
  have di := i.finrank
  have count (r : ℕ) (P : Space K) :
      finrank K ((planes K r).sum P).V = r * 2 + finrank K P.V := by
    change finrank K ((Fin r → K × K) × P.V) = _
    rw [Module.finrank_prod, Module.finrank_pi_fintype]
    simp
  rw [count] at da db
  obtain rfl : r = s := by omega
  exact Isom.trans a (((Isom.refl _).sum i).trans (Isom.symm b))

omit two in
/-- lin.witt.ring-laws.proof. The operations on the classes are well defined, the classes form a
commutative ring with identity for them, with the zero element, the identity and the negatives that
the definition names, and two forms are isometric exactly if they have the same dimension and the
same class. -/
theorem ringLaws (K : Type u) [Field K] (h : (1 + 1 : K) ≠ 0) :
    haveI : NeZero (2 : K) := ⟨one_add_one_eq_two (R := K) ▸ h⟩
    (∀ X X' Y Y' : Space K, Similar X X' → Similar Y Y' →
      Similar (X.sum Y) (X'.sum Y') ∧ Similar (X.mul Y) (X'.mul Y')) ∧
    (∃ R : CommRing (W K), (∀ X Y : Space K, R.add (cls X) (cls Y) = cls (X.sum Y)) ∧
      (∀ X Y : Space K, R.mul (cls X) (cls Y) = cls (X.mul Y)) ∧
      R.zero = cls Space.zero ∧ R.zero = cls (planes K 1) ∧
      R.one = cls (Space.one 1 one_ne_zero) ∧ ∀ X : Space K, R.neg (cls X) = cls X.neg) ∧
    ∀ X Y : Space K, X.Iso Y ↔ finrank K X.V = finrank K Y.V ∧ cls X = cls Y := by
  have : NeZero (2 : K) := ⟨one_add_one_eq_two (R := K) ▸ h⟩
  exact ⟨fun _ _ _ _ => wellDefined, ⟨ring, fun _ _ => rfl, fun _ _ => rfl, rfl,
    (cls_planes 1).symm, rfl, fun _ => rfl⟩, iso_iff⟩

end
end Arche.Lessons.MissingAlgebra.Forms.WittRing
