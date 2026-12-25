import Mathlib

set_option autoImplicit false

namespace Arche.Drills.Items.HowLittle

/-!
Certificates for the drills of
`library/drills/dev.grp.foundations.one-sided-axioms.how-little.yaml`.

A set with an operation is a type `S` with a function `op : S → S → S`, and `op x y` is the product
`xy`. Nothing is assumed about `op` except what a theorem says.
-/

/-- Brackets do not matter. -/
def Assoc {S : Type*} (op : S → S → S) : Prop := ∀ x y z, op (op x y) z = op x (op y z)

/-- `S` is a group under `op`: `op` is associative, there is an identity on both sides, and every
element has an inverse on both sides. -/
def IsGroup {S : Type*} (op : S → S → S) : Prop :=
  Assoc op ∧ ∃ e, (∀ x, op e x = x ∧ op x e = x) ∧ ∀ a, ∃ b, op a b = e ∧ op b a = e

/-- The subset `T` is a group under `op`: `op` does not lead out of `T`, it is associative on `T`, and
`T` has an identity and contains an inverse of each of its elements. -/
def IsGroupOn {α : Type*} (T : Set α) (op : α → α → α) : Prop :=
  (∀ x ∈ T, ∀ y ∈ T, op x y ∈ T) ∧
  (∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, op (op x y) z = op x (op y z)) ∧
  ∃ e ∈ T, (∀ x ∈ T, op e x = x ∧ op x e = x) ∧ ∀ x ∈ T, ∃ y ∈ T, op x y = e ∧ op y x = e

/-- The set `{p, q}` with two elements. -/
inductive Two
  | p
  | q
  deriving DecidableEq, Fintype

/-- The operation `xy = y` on `{p, q}`. -/
def second (_ y : Two) : Two := y

/-! ### Lists that suffice -/

/-- An identity from the right and inverses from the right suffice. -/
theorem isGroup_of_right {S : Type*} {op : S → S → S} (h : Assoc op) {e : S}
    (he : ∀ x, op x e = x) (hi : ∀ a, ∃ b, op a b = e) : IsGroup op := by
  have key : ∀ a b, op a b = e → op b a = e := by
    intro a b hab
    obtain ⟨c, hc⟩ := hi b
    calc op b a = op (op b a) e := (he _).symm
      _ = op (op b a) (op b c) := by rw [hc]
      _ = op b (op (op a b) c) := by rw [h, h a b c]
      _ = op (op b e) c := by rw [hab, h]
      _ = e := by rw [he, hc]
  refine ⟨h, e, fun x => ⟨?_, he x⟩, fun a => ?_⟩
  · obtain ⟨b, hb⟩ := hi x
    rw [← hb, h, key x b hb, he]
  · obtain ⟨b, hb⟩ := hi a
    exact ⟨b, hb, key a b hb⟩

/-- If the set is not empty and all equations `ax = b` and `ya = b` have solutions, it is a group. -/
theorem isGroup_of_division {S : Type*} [Nonempty S] {op : S → S → S} (h : Assoc op)
    (hr : ∀ a b, ∃ x, op a x = b) (hl : ∀ a b, ∃ y, op y a = b) : IsGroup op := by
  obtain ⟨a⟩ := ‹Nonempty S›
  obtain ⟨e, he⟩ := hr a a
  refine isGroup_of_right h (e := e) (fun b => ?_) (fun b => hr b e)
  obtain ⟨y, rfl⟩ := hl a b
  rw [h, he]

/-- A finite set that is not empty, with an associative operation in which one can cancel on both
sides, is a group. -/
theorem isGroup_of_finite {S : Type*} [Finite S] [Nonempty S] {op : S → S → S} (h : Assoc op)
    (hl : ∀ a x y, op a x = op a y → x = y) (hr : ∀ a x y, op x a = op y a → x = y) :
    IsGroup op :=
  isGroup_of_division h
    (fun a => Finite.surjective_of_injective (f := fun x => op a x) fun x y => hl a x y)
    (fun a => Finite.surjective_of_injective (f := fun x => op x a) fun x y => hr a x y)

/-- The same for a finite subset that is not empty and contains all products of two of its
elements. -/
theorem isGroupOn_of_finite {α : Type*} {op : α → α → α} {T : Set α} (hf : T.Finite)
    (hn : T.Nonempty) (hc : ∀ x ∈ T, ∀ y ∈ T, op x y ∈ T)
    (h : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, op (op x y) z = op x (op y z))
    (hl : ∀ a ∈ T, ∀ x ∈ T, ∀ y ∈ T, op a x = op a y → x = y)
    (hr : ∀ a ∈ T, ∀ x ∈ T, ∀ y ∈ T, op x a = op y a → x = y) : IsGroupOn T op := by
  have : Finite T := hf.to_subtype
  have : Nonempty T := hn.to_subtype
  obtain ⟨-, e, he, hi⟩ := isGroup_of_finite (S := T)
    (op := fun x y => ⟨op x y, hc x x.2 y y.2⟩)
    (fun x y z => Subtype.ext (h x x.2 y y.2 z z.2))
    (fun a x y hxy => Subtype.ext (hl a a.2 x x.2 y y.2 (congrArg Subtype.val hxy)))
    (fun a x y hxy => Subtype.ext (hr a a.2 x x.2 y y.2 (congrArg Subtype.val hxy)))
  refine ⟨hc, h, e, e.2, fun x hx => ?_, fun x hx => ?_⟩
  · exact ⟨congrArg Subtype.val (he ⟨x, hx⟩).1, congrArg Subtype.val (he ⟨x, hx⟩).2⟩
  · obtain ⟨y, h1, h2⟩ := hi ⟨x, hx⟩
    exact ⟨y, y.2, congrArg Subtype.val h1, congrArg Subtype.val h2⟩

/-- `{p, q}` with `xy = y` is not a group. -/
theorem second_not_group : ¬ IsGroup second := by
  rintro ⟨-, e, he, -⟩
  exact absurd ((he Two.p).2.symm.trans (he Two.q).2) (by decide)

/-! ### The drills -/

/-- Drill `only-the-first-counts`. Let `xy = x` on `{p, q}`. The operation is associative; no `l` has
`lx = x` for all `x`; there is an `r` with `xr = x` for all `x` and with a `b` for each `a` such that
`ba = r`; from `xa = ya` follows `x = y`; and from `ax = ay` does not follow `x = y`. Then the facts of
the explanation: both bracketings of `xyz` are `x`, every `r` serves with `b = r`, `lx = x` fails
whenever `x ≠ l`, and `pp = pq` although `p ≠ q`. -/
theorem only_the_first_counts (op : Two → Two → Two) (hop : ∀ x y, op x y = x) :
    Assoc op ∧
    (¬ ∃ l, ∀ x, op l x = x) ∧
    (∃ r, (∀ x, op x r = x) ∧ ∀ a, ∃ b, op b a = r) ∧
    (∀ a x y, op x a = op y a → x = y) ∧
    (¬ ∀ a x y, op a x = op a y → x = y) ∧
    (∀ x y z, op (op x y) z = x ∧ op x (op y z) = x) ∧
    (∀ r, (∀ x, op x r = x) ∧ ∀ a, op r a = r) ∧
    (∀ l x, x ≠ l → op l x ≠ x) ∧
    (op Two.p Two.p = op Two.p Two.q ∧ Two.p ≠ Two.q) := by
  obtain rfl : op = fun x _ => x := funext fun x => funext fun y => hop x y
  unfold Assoc
  decide

/-- Drill `enough-for-a-group`. For every set with an associative operation, the first list (identity
and inverses from the right) and the fourth (identity on both sides, inverses from the right) give a
group. The second and the third do not: `{p, q}` with `xy = y` is not empty, is associative and is not
a group, but there every element can be taken for `e`, with `b = e`, and `aba = a` holds with
`b = a`. -/
theorem enough_for_a_group :
    (∀ (S : Type*) (op : S → S → S), Nonempty S → Assoc op →
      ((∃ e, (∀ x, op x e = x) ∧ ∀ a, ∃ b, op a b = e) → IsGroup op) ∧
      ((∃ e, (∀ x, op e x = x ∧ op x e = x) ∧ ∀ a, ∃ b, op a b = e) → IsGroup op)) ∧
    (Nonempty Two ∧ Assoc second ∧ ¬ IsGroup second ∧
      (∃ e, (∀ x, second e x = x) ∧ ∀ a, ∃ b, second a b = e) ∧
      (∀ a, ∃ b, second (second a b) a = a) ∧
      (∀ e, (∀ x, second e x = x) ∧ ∀ a, second a e = e) ∧
      (∀ a, second (second a a) a = a)) := by
  refine ⟨fun S op _ h => ⟨?_, ?_⟩, ⟨Two.p⟩, fun _ _ _ => rfl, second_not_group, by decide,
    by decide, by decide, by decide⟩
  · rintro ⟨e, he, hi⟩
    exact isGroup_of_right h he hi
  · rintro ⟨e, he, hi⟩
    exact isGroup_of_right h (fun x => (he x).2) hi

/-- Drill `an-identity-and-one-equation`. Yes: for every set with an associative operation, an `e`
with `xe = x` for all `x`, and solutions of all equations `ax = b`, every element has an inverse from
the right for this `e`, and the set is a group. If `e` is only an identity from the left this fails:
see `{p, q}` with `xy = y`. -/
theorem an_identity_and_one_equation :
    (∀ (S : Type*) (op : S → S → S) (e : S), Assoc op → (∀ x, op x e = x) →
      (∀ a b, ∃ x, op a x = b) → (∀ a, ∃ x, op a x = e) ∧ IsGroup op) ∧
    (Assoc second ∧ (∃ e, ∀ x, second e x = x) ∧ (∀ a b, ∃ x, second a x = b) ∧
      ¬ IsGroup second) :=
  ⟨fun _ _ e h he hd => ⟨fun a => hd a e, isGroup_of_right h he fun a => hd a e⟩,
    fun _ _ _ => rfl, by decide, by decide, second_not_group⟩

/-- Drill `cancel-and-conclude`. The first, third and fourth lines are correct for every set with an
operation (the fourth for associative ones on a set that is not empty). The second line does not
follow: the positive integers with addition satisfy all that is assumed, no map `x ↦ a + x` or
`x ↦ x + a` takes a value twice, but `1` is not a value of `x ↦ x + 1` or of `x ↦ 1 + x`; and they are
not a group, so the claim is false too. For a map from a finite set to itself, to take no value twice
and to reach everything are the same. -/
theorem cancel_and_conclude :
    (∀ (S : Type*) (op : S → S → S),
      ((∀ a x y, op a x = op a y → x = y) → (∀ a x y, op x a = op y a → x = y) →
        ∀ a, Function.Injective (fun x => op a x) ∧ Function.Injective (fun x => op x a)) ∧
      ((∀ a, Function.Surjective (fun x => op a x) ∧ Function.Surjective (fun x => op x a)) →
        ∀ a b, (∃ x, op a x = b) ∧ ∃ y, op y a = b) ∧
      (Nonempty S → Assoc op → (∀ a b, (∃ x, op a x = b) ∧ ∃ y, op y a = b) → IsGroup op)) ∧
    (Nonempty ℕ+ ∧ Assoc (fun x y : ℕ+ => x + y) ∧
      (∀ a x y : ℕ+, a + x = a + y → x = y) ∧ (∀ a x y : ℕ+, x + a = y + a → x = y) ∧
      (∀ a : ℕ+, Function.Injective (fun x => a + x) ∧ Function.Injective (fun x => x + a)) ∧
      (∀ x : ℕ+, x + 1 ≠ 1 ∧ 1 + x ≠ 1) ∧
      ¬ IsGroup (fun x y : ℕ+ => x + y)) ∧
    (∀ (S : Type*) [Finite S] (f : S → S), Function.Injective f ↔ Function.Surjective f) := by
  have no : ∀ x : ℕ+, x + 1 ≠ 1 ∧ 1 + x ≠ 1 := by
    intro x
    have hx := x.pos
    constructor <;> intro h <;> have := congrArg PNat.val h <;>
      simp only [PNat.add_coe, PNat.one_coe] at this <;> omega
  refine ⟨fun S op => ⟨fun hl hr a => ⟨fun x y => hl a x y, fun x y => hr a x y⟩,
    fun h a b => ⟨(h a).1 b, (h a).2 b⟩, fun _ h hd => isGroup_of_division h
      (fun a b => (hd a b).1) (fun a b => (hd a b).2)⟩,
    ⟨⟨1⟩, fun x y z => add_assoc x y z, fun a x y => add_left_cancel,
      fun a x y => add_right_cancel, fun a => ⟨add_right_injective a, add_left_injective a⟩,
      no, ?_⟩, fun S _ f => Finite.injective_iff_surjective⟩
  rintro ⟨-, e, he, -⟩
  exact (no e).1 (he 1).1

/-- The shift `x ↦ x + n` of the integers. -/
def shift (n : ℤ) : Equiv.Perm ℤ := Equiv.addRight n

/-- The shifts `x ↦ x + n` with `n ≥ 1`. -/
def shiftsRight : Set (Equiv.Perm ℤ) := {f | ∃ n : ℤ, 1 ≤ n ∧ f = shift n}

/-- Drill `closed-and-perhaps-finite`. Each finite set of non-zero rational numbers, and each finite
set of permutations of the integers, that is not empty and contains all products of two of its
elements is a group. The positive integers with multiplication are not a group, and `2x = 1` has no
solution among them. A set of permutations of the integers that is not empty and contains all products
of two of its elements need not be a group: the shifts `x ↦ x + n` with `n ≥ 1` are such a set, the
identity is not among them, and they are not a group. The last part is the general fact of the
explanation, with the associativity that it needs. The product `f * g` of permutations is
`x ↦ f (g x)`; the statement is about all sets, so the other reading gives nothing new. -/
theorem closed_and_perhaps_finite :
    (∀ T : Set ℚ, T.Finite → T.Nonempty → (∀ x ∈ T, x ≠ 0) → (∀ x ∈ T, ∀ y ∈ T, x * y ∈ T) →
      IsGroupOn T (· * ·)) ∧
    (¬ IsGroupOn {n : ℤ | 0 < n} (· * ·) ∧ ¬ ∃ x : ℤ, 0 < x ∧ 2 * x = 1) ∧
    (∀ T : Set (Equiv.Perm ℤ), T.Finite → T.Nonempty → (∀ f ∈ T, ∀ g ∈ T, f * g ∈ T) →
      IsGroupOn T (· * ·)) ∧
    (¬ ∀ T : Set (Equiv.Perm ℤ), T.Nonempty → (∀ f ∈ T, ∀ g ∈ T, f * g ∈ T) →
      IsGroupOn T (· * ·)) ∧
    ((∀ n x : ℤ, shift n x = x + n) ∧ shiftsRight.Nonempty ∧
      (∀ f ∈ shiftsRight, ∀ g ∈ shiftsRight, f * g ∈ shiftsRight) ∧
      Equiv.refl ℤ ∉ shiftsRight ∧ ¬ IsGroupOn shiftsRight (· * ·)) ∧
    (∀ (α : Type*) (op : α → α → α) (T : Set α), T.Finite → T.Nonempty →
      (∀ x ∈ T, ∀ y ∈ T, op x y ∈ T) →
      (∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, op (op x y) z = op x (op y z)) →
      (∀ a ∈ T, ∀ x ∈ T, ∀ y ∈ T, op a x = op a y → x = y) →
      (∀ a ∈ T, ∀ x ∈ T, ∀ y ∈ T, op x a = op y a → x = y) → IsGroupOn T op) := by
  have sv : ∀ n x : ℤ, shift n x = x + n := fun _ _ => rfl
  have ne : shiftsRight.Nonempty := ⟨shift 1, 1, le_refl _, rfl⟩
  have cl : ∀ f ∈ shiftsRight, ∀ g ∈ shiftsRight, f * g ∈ shiftsRight := by
    rintro f ⟨m, hm, rfl⟩ g ⟨n, hn, rfl⟩
    refine ⟨n + m, by omega, Equiv.ext fun x => ?_⟩
    rw [Equiv.Perm.mul_apply, sv, sv, sv, add_assoc]
  have no : ¬ IsGroupOn shiftsRight (· * ·) := by
    rintro ⟨-, -, e, ⟨n, hn, rfl⟩, he, -⟩
    have h : (shift n * shift n) 0 = shift n 0 :=
      congrArg (fun f : Equiv.Perm ℤ => f 0) (he (shift n) ⟨n, hn, rfl⟩).1
    rw [Equiv.Perm.mul_apply, sv, sv] at h
    omega
  refine ⟨fun T hf hn h0 hc => isGroupOn_of_finite hf hn hc
      (fun x _ y _ z _ => mul_assoc x y z)
      (fun a ha x _ y _ h => mul_left_cancel₀ (h0 a ha) h)
      (fun a ha x _ y _ h => mul_right_cancel₀ (h0 a ha) h),
    ⟨?_, ?_⟩,
    fun T hf hn hc => isGroupOn_of_finite hf hn hc
      (fun x _ y _ z _ => mul_assoc x y z)
      (fun a _ x _ y _ h => mul_left_cancel h) (fun a _ x _ y _ h => mul_right_cancel h),
    fun h => no (h _ ne cl), ⟨sv, ne, cl, ?_, no⟩,
    fun α op T hf hn hc h hl hr => isGroupOn_of_finite hf hn hc h hl hr⟩
  · rintro ⟨-, -, e, -, he, hi⟩
    have h1 : e * 1 = 1 := (he 1 (by decide : (0 : ℤ) < 1)).1
    obtain ⟨y, -, hy, -⟩ := hi 2 (by decide : (0 : ℤ) < 2)
    have hy' : 2 * y = e := hy
    omega
  · rintro ⟨x, -, hx⟩
    omega
  · rintro ⟨n, hn, h⟩
    have h0 : (0 : ℤ) = 0 + n := congrArg (fun f : Equiv.Perm ℤ => f 0) h
    omega

end Arche.Drills.Items.HowLittle
