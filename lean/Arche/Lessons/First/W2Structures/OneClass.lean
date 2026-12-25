import Arche.Lessons.First.W2Structures.Basic
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Data.Set.Card

/-! # One class determines a congruence if there is a group underneath, and not in a lattice

Rings, modules and lattices are made into algebras of the signature with the symbols that
`alg.universal.variety` has in mind, and congruences are those of
`Arche.Lessons.UniversalAlgebra.Free`. -/

namespace Arche.Lessons.First.W2Structures.OneClass
open Arche.Lessons.UniversalAlgebra.Free Arche.Lessons.First.W2Structures.Basic
universe s u v

/-! ## Algebras whose operations include those of a group -/
section
variable {σ : Signature.{s}}

/-- Among the operations of `A` are the product, the inverse and the neutral element of the group
`A`. There may be arbitrary further operations. -/
structure GroupOps (A : Alg.{s,u} σ) [Group A] : Prop where
  mul : ∃ (c : σ.Sym) (h : σ.places c = 2), ∀ a : Fin (σ.places c) → A,
    A.op c a = a (Fin.cast h.symm 0) * a (Fin.cast h.symm 1)
  inv : ∃ (c : σ.Sym) (h : σ.places c = 1), ∀ a : Fin (σ.places c) → A,
    A.op c a = (a (Fin.cast h.symm 0))⁻¹
  one : ∃ c : σ.Sym, σ.places c = 0 ∧ ∀ a : Fin (σ.places c) → A, A.op c a = 1

variable {A : Alg.{s,u} σ} [Group A]

/-- A congruence respects the product. -/
lemma rel_mul (hA : GroupOps A) (α : Cong A) {a a' b b' : A} (h : α.rel a a') (k : α.rel b b') :
    α.rel (a * b) (a' * b') := by
  obtain ⟨c, hc, hop⟩ := hA.mul
  have := α.respects c (fun i => ![a, b] (Fin.cast hc i)) (fun i => ![a', b'] (Fin.cast hc i)) (by
    intro i
    generalize Fin.cast hc i = j
    fin_cases j
    · exact h
    · exact k)
  rw [hop, hop] at this
  exact this

/-- Step 1. -/
lemma rel_iff (hA : GroupOps A) (α : Cong A) (a b : A) : α.rel a b ↔ α.rel (a⁻¹ * b) 1 := by
  constructor
  · intro h
    have := rel_mul hA α (α.equiv.refl a⁻¹) h
    rw [inv_mul_cancel] at this
    exact α.equiv.symm this
  · intro h
    have := rel_mul hA α (α.equiv.refl a) h
    rw [mul_inv_cancel_left, mul_one] at this
    exact α.equiv.symm this

/-- Part (a): the class `N` of the neutral element gives all classes. -/
lemma group_case (hA : GroupOps A) (α : Cong A) :
    (∀ a b, α.rel a b ↔ a⁻¹ * b ∈ {n | α.rel n 1}) ∧
    (∀ a, {b | α.rel a b} = {b | ∃ n ∈ {n | α.rel n 1}, b = a * n}) ∧
    (∀ β : Cong A, {n | β.rel n 1} = {n | α.rel n 1} → β = α) ∧
    ∀ a, Set.BijOn (fun n => a * n) {n | α.rel n 1} {b | α.rel a b} := by
  have cls (a b : A) : α.rel a b ↔ ∃ n ∈ {n | α.rel n 1}, b = a * n := by
    constructor
    · exact fun h => ⟨a⁻¹ * b, (rel_iff hA α a b).mp h, (mul_inv_cancel_left a b).symm⟩
    · rintro ⟨n, hn, rfl⟩
      rw [rel_iff hA, inv_mul_cancel_left]
      exact hn
  refine ⟨rel_iff hA α, fun a => Set.ext (cls a), fun β h => cong_ext fun a b => ?_, fun a => ?_⟩
  · rw [rel_iff hA, rel_iff hA α]
    exact Set.ext_iff.mp h (a⁻¹ * b)
  · refine ⟨fun n hn => (cls a _).mpr ⟨n, hn, rfl⟩, fun n _ m _ e => ?_, fun b hb => ?_⟩
    · have := congrArg (a⁻¹ * ·) e
      simpa using this
    · obtain ⟨n, hn, rfl⟩ := (cls a b).mp hb
      exact ⟨n, hn, rfl⟩
end

/-! ## Rings -/

/-- The symbols of rings with `1`. -/
inductive RingSym | zero | one | neg | add | mul

/-- The signature of rings with `1`. -/
def ringSig : Signature where
  Sym := RingSym
  places
    | .zero => 0
    | .one => 0
    | .neg => 1
    | .add => 2
    | .mul => 2

/-- A ring as an algebra. -/
def ringAlg (R : Type u) [Ring R] : Alg.{0,u} ringSig where
  carrier := R
  op
    | .zero, _ => (0 : R)
    | .one, _ => (1 : R)
    | .neg, a => -(show R from a (0 : Fin 1))
    | .add, a => (show R from a (0 : Fin 2)) + (show R from a (1 : Fin 2))
    | .mul, a => (show R from a (0 : Fin 2)) * (show R from a (1 : Fin 2))

/-- Two-sided ideals, written out. -/
structure IsIdeal {R : Type u} [Ring R] (I : Set R) : Prop where
  zero : (0 : R) ∈ I
  add : ∀ x ∈ I, ∀ y ∈ I, x + y ∈ I
  neg : ∀ x ∈ I, -x ∈ I
  left : ∀ r, ∀ x ∈ I, r * x ∈ I
  right : ∀ r, ∀ x ∈ I, x * r ∈ I

/-- `b - a ∈ I` is an equivalence relation if `I` contains `0`, sums and negatives. -/
def subSetoid {M : Type u} [AddCommGroup M] (I : Set M) (h0 : (0 : M) ∈ I)
    (ha : ∀ x ∈ I, ∀ y ∈ I, x + y ∈ I) (hn : ∀ x ∈ I, -x ∈ I) : Setoid M where
  r a b := b - a ∈ I
  iseqv := ⟨fun a => by rwa [sub_self], fun {a b} h => by simpa using hn _ h,
    fun {a b c} h k => by simpa using ha _ k _ h⟩

section
variable {R : Type u} [Ring R]

lemma ring_class_isIdeal (α : Cong (ringAlg R)) : IsIdeal {x : R | α.rel x (0 : R)} := by
  have add {a a' b b' : R} (h : α.rel a a') (k : α.rel b b') : α.rel (a + b : R) (a' + b' : R) :=
    α.respects RingSym.add ![a, b] ![a', b'] (Fin.forall_fin_two.mpr ⟨h, k⟩)
  have mul {a a' b b' : R} (h : α.rel a a') (k : α.rel b b') : α.rel (a * b : R) (a' * b' : R) :=
    α.respects RingSym.mul ![a, b] ![a', b'] (Fin.forall_fin_two.mpr ⟨h, k⟩)
  have neg {a a' : R} (h : α.rel a a') : α.rel (-a : R) (-a' : R) :=
    α.respects RingSym.neg ![a] ![a'] (Fin.forall_fin_one.mpr h)
  refine ⟨α.equiv.refl _, fun x hx y hy => ?_, fun x hx => ?_, fun r x hx => ?_, fun r x hx => ?_⟩
  · simpa using add hx hy
  · simpa using neg hx
  · simpa using mul (α.equiv.refl r) hx
  · simpa using mul hx (α.equiv.refl r)

/-- The relation `b - a ∈ I` on a ring. -/
def idealSetoid {I : Set R} (hI : IsIdeal I) : Setoid (ringAlg R) :=
  (subSetoid I hI.zero hI.add hI.neg : Setoid R)

/-- Step 2, from an ideal to a congruence, by the test in one place at a time. -/
lemma ring_ideal_onePlace {I : Set R} (hI : IsIdeal I) :
    OnePlace (ringAlg R) (idealSetoid hI) := by
  rintro (_ | _ | _ | _ | _) i d (a : R) (b : R) (h : b - a ∈ I)
  · exact i.elim0
  · exact i.elim0
  · obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    change -b - -a ∈ I
    have e : -b - -a = -(b - a) := by abel
    rw [e]
    exact hI.neg _ h
  · let e : Fin 2 → R := d
    revert i
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · change (b + e 1 : R) - (a + e 1) ∈ I
      rwa [add_sub_add_right_eq_sub]
    · change (e 0 + b : R) - (e 0 + a) ∈ I
      rwa [add_sub_add_left_eq_sub]
  · let e : Fin 2 → R := d
    revert i
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · change (b * e 1 : R) - a * e 1 ∈ I
      rw [← sub_mul]
      exact hI.right _ _ h
    · change (e 0 * b : R) - e 0 * a ∈ I
      rw [← mul_sub]
      exact hI.left _ _ h

/-- Part (b). -/
lemma ring_case (I : Set R) :
    (∃ α : Cong (ringAlg R), {x : R | α.rel x (0 : R)} = I) ↔ IsIdeal I := by
  constructor
  · rintro ⟨α, rfl⟩
    exact ring_class_isIdeal α
  · intro hI
    let r := idealSetoid hI
    refine ⟨⟨r, r.iseqv, respects_iff_onePlace.mpr (ring_ideal_onePlace hI)⟩, ?_⟩
    ext x
    change (0 : R) - x ∈ I ↔ x ∈ I
    rw [zero_sub]
    exact ⟨fun h => by simpa using hI.neg _ h, hI.neg x⟩
end

/-! ## Modules -/

/-- The symbols of modules over `R`: one symbol of one place for each scalar. -/
inductive ModSym (R : Type v) | zero | neg | add | smul (r : R)

/-- The signature of modules over `R`. -/
def modSig (R : Type v) : Signature.{v} where
  Sym := ModSym R
  places
    | .zero => 0
    | .neg => 1
    | .add => 2
    | .smul _ => 1

section
variable (R : Type v) [Ring R] (M : Type u) [AddCommGroup M] [Module R M]

/-- A module as an algebra. -/
def modAlg : Alg.{v,u} (modSig R) where
  carrier := M
  op
    | .zero, _ => (0 : M)
    | .neg, a => -(show M from a (0 : Fin 1))
    | .add, a => (show M from a (0 : Fin 2)) + (show M from a (1 : Fin 2))
    | .smul r, a => r • (show M from a (0 : Fin 1))

variable {R M}

/-- Step 3, from a congruence to a submodule. -/
def classSubmodule (α : Cong (modAlg R M)) : Submodule R M where
  carrier := {x : M | α.rel x (0 : M)}
  zero_mem' := α.equiv.refl _
  add_mem' {x y} hx hy := by
    have : α.rel (x + y : M) (0 + 0 : M) :=
      α.respects ModSym.add ![x, y] ![(0 : M), (0 : M)] (Fin.forall_fin_two.mpr ⟨hx, hy⟩)
    simpa using this
  smul_mem' r x hx := by
    have : α.rel (r • x : M) (r • (0 : M) : M) :=
      α.respects (ModSym.smul r) ![x] ![(0 : M)] (Fin.forall_fin_one.mpr hx)
    simpa using this

/-- The relation `b - a ∈ N` on a module. -/
def submoduleSetoid (N : Submodule R M) : Setoid (modAlg R M) :=
  (subSetoid (N : Set M) N.zero_mem (fun _ hx _ hy => N.add_mem hx hy)
    fun _ hx => N.neg_mem hx : Setoid M)

/-- Step 3, from a submodule to a congruence, by the test in one place at a time. -/
lemma mod_onePlace (N : Submodule R M) :
    OnePlace (modAlg R M) (submoduleSetoid N) := by
  rintro (_ | _ | _ | r) i d (a : M) (b : M) (h : b - a ∈ N)
  · exact i.elim0
  · obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    change (-b : M) - -a ∈ N
    have e : (-b : M) - -a = -(b - a) := by abel
    rw [e]
    exact N.neg_mem h
  · let e : Fin 2 → M := d
    revert i
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · change (b + e 1 : M) - (a + e 1) ∈ N
      rwa [add_sub_add_right_eq_sub]
    · change (e 0 + b : M) - (e 0 + a) ∈ N
      rwa [add_sub_add_left_eq_sub]
  · obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    change (r • b : M) - r • a ∈ N
    rw [← smul_sub]
    exact N.smul_mem r h

/-- Part (c). -/
lemma module_case (I : Set M) :
    (∃ α : Cong (modAlg R M), {x : M | α.rel x (0 : M)} = I) ↔
      ∃ N : Submodule R M, (N : Set M) = I := by
  constructor
  · rintro ⟨α, rfl⟩
    exact ⟨classSubmodule α, rfl⟩
  · rintro ⟨N, rfl⟩
    let r := submoduleSetoid N
    refine ⟨⟨r, r.iseqv, respects_iff_onePlace.mpr (mod_onePlace N)⟩, ?_⟩
    ext x
    change (0 : M) - x ∈ N ↔ x ∈ N
    rw [zero_sub, N.neg_mem_iff]
end

/-- `alg.structures.one-class.proof`. (a) In an algebra whose operations include those of a group,
the class `N` of the neutral element gives all classes, and they have the size of `N`; (b) for a
ring the sets `N` are exactly the two-sided ideals; (c) for a module they are exactly the
submodules. -/
theorem one_class :
    (∀ (σ : Signature.{s}) (A : Alg.{s,u} σ) [Group A], GroupOps A → ∀ α : Cong A,
      (∀ a b, α.rel a b ↔ a⁻¹ * b ∈ {n | α.rel n 1}) ∧
      (∀ a, {b | α.rel a b} = {b | ∃ n ∈ {n | α.rel n 1}, b = a * n}) ∧
      (∀ β : Cong A, {n | β.rel n 1} = {n | α.rel n 1} → β = α) ∧
      ∀ a, Set.BijOn (fun n => a * n) {n | α.rel n 1} {b | α.rel a b}) ∧
    (∀ (R : Type u) [Ring R] (I : Set R),
      (∃ α : Cong (ringAlg R), {x : R | α.rel x (0 : R)} = I) ↔ IsIdeal I) ∧
    ∀ (R : Type v) [Ring R] (M : Type u) [AddCommGroup M] [Module R M] (I : Set M),
      (∃ α : Cong (modAlg R M), {x : M | α.rel x (0 : M)} = I) ↔
        ∃ N : Submodule R M, (N : Set M) = I :=
  ⟨fun _ _ _ hA α => group_case hA α, fun _ _ I => ring_case I, fun _ _ _ _ _ I => module_case I⟩

/-! ## A chain with three elements -/

/-- The symbols of lattices. -/
inductive LatSym | meet | join

/-- The signature of lattices. -/
def latSig : Signature := ⟨LatSym, fun _ => 2⟩

/-- A lattice as an algebra. -/
def latAlg (L : Type u) [Lattice L] : Alg.{0,u} latSig where
  carrier := L
  op
    | .meet, a => (show L from a (0 : Fin 2)) ⊓ (show L from a (1 : Fin 2))
    | .join, a => (show L from a (0 : Fin 2)) ⊔ (show L from a (1 : Fin 2))

/-- A map between chains that preserves the order respects both operations. -/
def monoHom {K L : Type} [LinearOrder K] [LinearOrder L] (f : K → L) (hf : Monotone f) :
    Hom (latAlg K) (latAlg L) where
  toFun := f
  map_op
    | .meet, _ => hf.map_min
    | .join, _ => hf.map_max

/-- Equality is a congruence. -/
def eqCong {σ : Signature.{s}} (A : Alg.{s,u} σ) : Cong A := ker (idHom A)

/-- `0 ↦ 0` and `1, 2 ↦ 1`. -/
def glue : Fin 3 → Fin 2 := ![0, 1, 1]

lemma glue_mono : Monotone glue := by unfold Monotone glue; decide

/-- The congruence with the classes `{0}` and `{1, 2}`. -/
def glueCong : Cong (latAlg (Fin 3)) := ker (monoHom glue glue_mono)

lemma glueCong_class (a : Fin 3) : {b : Fin 3 | glueCong.rel a b} = {b | glue a = glue b} := rfl

lemma class_zero : {b : Fin 3 | glueCong.rel (0 : Fin 3) b} = {0} := by
  rw [glueCong_class]; ext b; revert b; unfold glue; decide

lemma class_one : {b : Fin 3 | glueCong.rel (1 : Fin 3) b} = {1, 2} := by
  rw [glueCong_class]; ext b; revert b; unfold glue; decide

/-- `alg.structures.false-one-class.witness`. On the chain `0 < 1 < 2` equality and the congruence
with the classes `{0}` and `{1, 2}` have the same class of `0` and are different, and the second has
classes with one and with two elements. So both claims are false. -/
theorem false_one_class :
    ({b : Fin 3 | (eqCong (latAlg (Fin 3))).rel (0 : Fin 3) b} = {0} ∧
      {b : Fin 3 | glueCong.rel (0 : Fin 3) b} = {0} ∧
      {b : Fin 3 | glueCong.rel (1 : Fin 3) b} = {1, 2} ∧
      eqCong (latAlg (Fin 3)) ≠ glueCong) ∧
    (¬ ∀ (L : Type) [Lattice L] [OrderBot L] (α β : Cong (latAlg L)),
      {b : L | α.rel (⊥ : L) b} = {b : L | β.rel (⊥ : L) b} → α = β) ∧
    ¬ ∀ (L : Type) [Lattice L] [OrderBot L] [Finite L] (α : Cong (latAlg L)) (a b : L),
      {x : L | α.rel a x}.ncard = {x : L | α.rel b x}.ncard := by
  have h0 : {b : Fin 3 | (eqCong (latAlg (Fin 3))).rel (0 : Fin 3) b} = {0} := by
    ext b
    exact eq_comm (a := (0 : Fin 3)) (b := b)
  have ne : eqCong (latAlg (Fin 3)) ≠ glueCong := by
    intro e
    have h : glueCong.rel (1 : Fin 3) (2 : Fin 3) := rfl
    rw [← e] at h
    have h' : (1 : Fin 3) = 2 := h
    exact absurd h' (by decide)
  refine ⟨⟨h0, class_zero, class_one, ne⟩, fun h => ne (h (Fin 3) _ _ (h0.trans class_zero.symm)),
    fun h => ?_⟩
  have := h (Fin 3) glueCong 0 1
  rw [class_zero, class_one, Set.ncard_singleton, Set.ncard_pair (by decide)] at this
  exact absurd this (by decide)

end Arche.Lessons.First.W2Structures.OneClass
