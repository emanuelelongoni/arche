import Arche.Lessons.First.W2Laws.Preserved
import Arche.Lessons.First.W2Structures.IrreducibleGroups
import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.OrderOfElement

/-! # Which classes are described by identities

Atom: `x.alg.laws.which-classes.solution`. A class is a property of algebras of a signature. -/

namespace Arche.Lessons.First.W2Laws.WhichClasses
open Arche.Lessons.UniversalAlgebra.Free
open Arche.Lessons.First.W2Structures.Signatures
open Arche.Lessons.First.W2Structures.IrreducibleGroups (abSig abAlg AbSym)
open Preserved
universe u x

/-- The class `K` consists of the algebras in which all identities of the set `E` hold. -/
def DescribedBy {σ : Signature.{0}} {X : Type x} (E : Set (Term σ X × Term σ X))
    (K : Alg.{0,u} σ → Prop) : Prop := ∀ A, K A ↔ ∀ e ∈ E, Holds A e.1 e.2

def ClosedUnderProducts {σ : Signature.{0}} (K : Alg.{0,0} σ → Prop) : Prop :=
  ∀ (I : Type) (A : I → Alg.{0,0} σ), (∀ i, K (A i)) → K (prod A)

def ClosedUnderImages {σ : Signature.{0}} (K : Alg.{0,0} σ → Prop) : Prop :=
  ∀ (A B : Alg.{0,0} σ) (f : Hom A B), Function.Surjective f → K A → K B

/-- A class that is described by identities is closed under products and images. -/
lemma DescribedBy.closed {σ : Signature.{0}} {X : Type x} {E : Set (Term σ X × Term σ X)}
    {K : Alg.{0,0} σ → Prop} (h : DescribedBy E K) : ClosedUnderProducts K ∧ ClosedUnderImages K :=
  ⟨fun _ _ hA => (h _).mpr fun e he => holds_prod fun i => (h _).mp (hA i) e he,
    fun _ _ f hf hA => (h _).mpr fun e he => holds_image ((h _).mp hA e he) f hf⟩

/-! ## The seven classes -/

def IsA (A : Alg.{0,u} abSig) : Prop :=
  ∃ (G : Type u) (_ : AddCommGroup G), A = abAlg G ∧ ∀ x : G, 6 • x = 0
def IsB (A : Alg.{0,u} ringSig) : Prop := ∃ (F : Type u) (_ : Field F), A = ringAlg F
def IsC (A : Alg.{0,u} monoidSig) : Prop :=
  ∃ (M : Type u) (_ : Monoid M), A = monoidAlg M ∧ ∀ x y z : M, x * z = y * z → x = y
def IsD (A : Alg.{0,u} latticeSig) : Prop :=
  ∃ (L : Type u) (_ : Lattice L), A = latticeAlg L ∧ Finite L
def IsE (A : Alg.{0,u} latticeSig) : Prop :=
  ∃ (L : Type u) (_ : Lattice L), A = latticeAlg L ∧ ∀ x y : L, x ≤ y ∨ y ≤ x
def IsF (A : Alg.{0,u} ringSig) : Prop :=
  ∃ (R : Type u) (_ : Ring R), A = ringAlg R ∧ ∀ x : R, x * x = x
def IsG (A : Alg.{0,u} groupSig) : Prop :=
  ∃ (G : Type u) (_ : Group G), A = groupAlg G ∧ ∀ x : G, IsOfFinOrder x

/-! ## Step 1: two classes given by identities -/

section abelian
abbrev V := Term abSig (Fin 3)
def aX (i : Fin 3) : V := .var i
def aAdd (p q : V) : V := .app .add ![p, q]
def aNeg (p : V) : V := .app .neg ![p]
def aZero : V := .app .zero Fin.elim0

/-- The identities of an abelian group and `x + x + x + x + x + x ≈ 0`. -/
def identitiesA : Set (V × V) :=
  {(aAdd (aAdd (aX 0) (aX 1)) (aX 2), aAdd (aX 0) (aAdd (aX 1) (aX 2))),
   (aAdd (aX 0) (aX 1), aAdd (aX 1) (aX 0)), (aAdd aZero (aX 0), aX 0),
   (aAdd (aNeg (aX 0)) (aX 0), aZero),
   (aAdd (aAdd (aAdd (aAdd (aAdd (aX 0) (aX 0)) (aX 0)) (aX 0)) (aX 0)) (aX 0), aZero)}

lemma six {G : Type u} [AddCommGroup G] (x : G) : x + x + x + x + x + x = 6 • x := by abel

lemma describedA : DescribedBy identitiesA IsA.{u} := by
  intro A
  constructor
  · rintro ⟨G, _, rfl, h⟩ e he
    simp only [identitiesA, Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;> intro a
    · exact add_assoc (G := G) _ _ _
    · exact add_comm (G := G) _ _
    · exact zero_add (M := G) _
    · exact neg_add_cancel (G := G) _
    · exact (six (G := G) _).trans (h _)
  · intro h
    let G := A.carrier
    let _ : Add G := ⟨fun x y => A.op .add ![x, y]⟩
    let _ : Neg G := ⟨fun x => A.op .neg ![x]⟩
    let _ : Zero G := ⟨A.op .zero Fin.elim0⟩
    have vadd (a : Fin 3 → A) (p q : V) : value a (aAdd p q) = (value a p : G) + (value a q : G) :=
      congrArg (A.op .add) (funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩))
    have vneg (a : Fin 3 → A) (p : V) : value a (aNeg p) = -(value a p : G) :=
      congrArg (A.op .neg) (funext (Fin.forall_fin_one.mpr rfl))
    have vzero (a : Fin 3 → A) : value a aZero = (0 : G) :=
      congrArg (A.op .zero) (funext fun i : Fin 0 => i.elim0)
    simp only [identitiesA, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq, Holds, vadd, vneg, vzero] at h
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    let _ : AddCommGroup G := { AddGroup.ofLeftAxioms (fun x y z : G => h1 ![x, y, z])
      (fun x => h3 ![x, x, x]) (fun x => h4 ![x, x, x]) with
      add_comm := fun x y => h2 ![x, y, y] }
    refine ⟨G, inferInstance, ?_, fun x => (six x).symm.trans (h5 ![x, x, x])⟩
    refine congrArg (Alg.mk G) (funext fun c => funext fun a => ?_)
    match c with
    | .zero => exact congrArg (A.op .zero) (funext fun i : Fin 0 => i.elim0)
    | .neg => exact congrArg (A.op .neg) (funext (Fin.forall_fin_one.mpr rfl))
    | .add => exact congrArg (A.op .add) (funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩))
end abelian

section rings
abbrev W := Term ringSig (Fin 3)
def rX (i : Fin 3) : W := .var i
def rAdd (p q : W) : W := .app .add ![p, q]
def rNeg (p : W) : W := .app .neg ![p]
def rZero : W := .app .zero Fin.elim0
def rMul (p q : W) : W := .app .mul ![p, q]
def rOne : W := .app .one Fin.elim0

/-- The identities of a ring with `1` and `x · x ≈ x`. -/
def identitiesF : Set (W × W) :=
  {(rAdd (rAdd (rX 0) (rX 1)) (rX 2), rAdd (rX 0) (rAdd (rX 1) (rX 2))),
   (rAdd (rX 0) (rX 1), rAdd (rX 1) (rX 0)), (rAdd rZero (rX 0), rX 0),
   (rAdd (rNeg (rX 0)) (rX 0), rZero),
   (rMul (rMul (rX 0) (rX 1)) (rX 2), rMul (rX 0) (rMul (rX 1) (rX 2))),
   (rMul rOne (rX 0), rX 0), (rMul (rX 0) rOne, rX 0),
   (rMul (rX 0) (rAdd (rX 1) (rX 2)), rAdd (rMul (rX 0) (rX 1)) (rMul (rX 0) (rX 2))),
   (rMul (rAdd (rX 0) (rX 1)) (rX 2), rAdd (rMul (rX 0) (rX 2)) (rMul (rX 1) (rX 2))),
   (rMul (rX 0) (rX 0), rX 0)}

lemma describedF : DescribedBy identitiesF IsF.{u} := by
  intro A
  constructor
  · rintro ⟨R, _, rfl, h⟩ e he
    simp only [identitiesF, Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> intro a
    · exact add_assoc (G := R) _ _ _
    · exact add_comm (G := R) _ _
    · exact zero_add (M := R) _
    · exact neg_add_cancel (G := R) _
    · exact mul_assoc (G := R) _ _ _
    · exact one_mul (M := R) _
    · exact mul_one (M := R) _
    · exact mul_add (R := R) _ _ _
    · exact add_mul (R := R) _ _ _
    · exact h _
  · intro h
    let R := A.carrier
    let _ : Add R := ⟨fun x y => A.op .add ![x, y]⟩
    let _ : Neg R := ⟨fun x => A.op .neg ![x]⟩
    let _ : Zero R := ⟨A.op .zero Fin.elim0⟩
    let _ : Mul R := ⟨fun x y => A.op .mul ![x, y]⟩
    let _ : One R := ⟨A.op .one Fin.elim0⟩
    have vadd (a : Fin 3 → A) (p q : W) : value a (rAdd p q) = (value a p : R) + (value a q : R) :=
      congrArg (A.op .add) (funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩))
    have vmul (a : Fin 3 → A) (p q : W) : value a (rMul p q) = (value a p : R) * (value a q : R) :=
      congrArg (A.op .mul) (funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩))
    have vneg (a : Fin 3 → A) (p : W) : value a (rNeg p) = -(value a p : R) :=
      congrArg (A.op .neg) (funext (Fin.forall_fin_one.mpr rfl))
    have vzero (a : Fin 3 → A) : value a rZero = (0 : R) :=
      congrArg (A.op .zero) (funext fun i : Fin 0 => i.elim0)
    have vone (a : Fin 3 → A) : value a rOne = (1 : R) :=
      congrArg (A.op .one) (funext fun i : Fin 0 => i.elim0)
    simp only [identitiesF, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq, Holds, vadd, vneg, vzero, vmul, vone] at h
    obtain ⟨h1, _, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
    let _ : Ring R := Ring.ofMinimalAxioms (fun x y z : R => h1 ![x, y, z])
      (fun x => h3 ![x, x, x]) (fun x => h4 ![x, x, x]) (fun x y z => h5 ![x, y, z])
      (fun x => h6 ![x, x, x]) (fun x => h7 ![x, x, x]) (fun x y z => h8 ![x, y, z])
      (fun x y z => h9 ![x, y, z])
    refine ⟨R, inferInstance, ?_, fun x => h10 ![x, x, x]⟩
    refine congrArg (Alg.mk R) (funext fun c => funext fun a => ?_)
    match c with
    | .zero => exact congrArg (A.op .zero) (funext fun i : Fin 0 => i.elim0)
    | .one => exact congrArg (A.op .one) (funext fun i : Fin 0 => i.elim0)
    | .neg => exact congrArg (A.op .neg) (funext (Fin.forall_fin_one.mpr rfl))
    | .add => exact congrArg (A.op .add) (funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩))
    | .mul => exact congrArg (A.op .mul) (funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩))
end rings

/-! ## Step 2: classes that lose a product -/

/-- (b) `(1, 0) · (0, 1) = 0` in `ℤ/2 × ℤ/2`, and neither factor is `0`. -/
lemma productB : ¬ IsB (prod fun _ : Fin 2 => ringAlg (ZMod 2)) := by
  have field : ∀ A : Alg.{0,0} ringSig, IsB A → ∀ x y : A,
      A.op .mul ![x, y] = A.op .zero Fin.elim0 →
        x = A.op .zero Fin.elim0 ∨ y = A.op .zero Fin.elim0 := by
    rintro _ ⟨F, _, rfl⟩ x y h
    exact mul_eq_zero (M₀ := F).mp h
  intro h
  let p : Fin 2 → ZMod 2 := ![1, 0]
  let q : Fin 2 → ZMod 2 := ![0, 1]
  have pq : ∀ i, p i * q i = 0 := by decide
  rcases field _ h p q (funext pq) with e | e
  · exact one_ne_zero (α := ZMod 2) (congrFun e 0)
  · exact one_ne_zero (α := ZMod 2) (congrFun e 1)

/-- (d) The product of infinitely many copies of the lattice `0 < 1` is infinite. -/
lemma productD : ¬ IsD (prod fun _ : ℕ => latticeAlg (Fin 2)) := by
  have fin : ∀ A : Alg.{0,0} latticeSig, IsD A → Finite A := by
    rintro _ ⟨L, _, rfl, h⟩
    exact h
  intro h
  have : Finite (ℕ → Fin 2) := fin _ h
  exact not_finite (ℕ → Fin 2)

/-- (e) In `C × C` the elements `(1, 0)` and `(0, 1)` are not comparable. -/
lemma productE : ¬ IsE (prod fun _ : Fin 2 => latticeAlg (Fin 2)) := by
  have chain : ∀ A : Alg.{0,0} latticeSig, IsE A → ∀ x y : A,
      A.op .meet ![x, y] = x ∨ A.op .meet ![x, y] = y := by
    rintro _ ⟨L, _, rfl, h⟩ x y
    exact (h x y).imp (inf_eq_left (α := L)).mpr (inf_eq_right (α := L)).mpr
  intro h
  let p : Fin 2 → Fin 2 := ![1, 0]
  let q : Fin 2 → Fin 2 := ![0, 1]
  rcases chain _ h p q with e | e
  · exact zero_ne_one (α := Fin 2) (congrFun e 0)
  · exact zero_ne_one (α := Fin 2) (congrFun e 1)

/-- The `k`-th power of `x`, in the symbols of groups. -/
def power (A : Alg.{0,u} groupSig) (x : A) : ℕ → A
  | 0 => A.op .one Fin.elim0
  | k + 1 => A.op .mul ![power A x k, x]

lemma power_group {G : Type u} [Group G] (x : G) (k : ℕ) : power (groupAlg G) x k = x ^ k := by
  induction k with
  | zero => exact (pow_zero x).symm
  | succ k ih =>
    exact (congrArg (fun y : G => y * x) ih).trans (pow_succ x k).symm

/-- The powers in a product are formed in each component. -/
lemma power_prod {I : Type} (A : I → Alg.{0,u} groupSig) (x : prod A) (k : ℕ) (i : I) :
    (power (prod A) x k : prod A) i = power (A i) (x i) k := by
  induction k with
  | zero => exact congrArg ((A i).op .one) (funext fun j : Fin 0 => j.elim0)
  | succ k ih =>
    exact congrArg ((A i).op .mul) (funext (Fin.forall_fin_two.mpr ⟨ih, rfl⟩))

/-- (g) In `∏_{n ≥ 1} ℤ/n` the element with all components `1` has infinite order: its `k`-th
multiple is not `0` in the component `n = k + 1`. The index `n : ℕ` stands for `n + 1`. -/
lemma productG : ¬ IsG (prod fun n : ℕ => groupAlg (Multiplicative (ZMod (n + 1)))) := by
  have torsion : ∀ A : Alg.{0,0} groupSig, IsG A → ∀ x : A,
      ∃ k, 0 < k ∧ power A x k = A.op .one Fin.elim0 := by
    rintro _ ⟨G, _, rfl, h⟩ x
    obtain ⟨k, hk, e⟩ := isOfFinOrder_iff_pow_eq_one.mp (h x)
    exact ⟨k, hk, (power_group (G := G) x k).trans e⟩
  intro h
  obtain ⟨k, hk, e⟩ := torsion _ h fun n => Multiplicative.ofAdd (1 : ZMod (n + 1))
  have e' := (power_prod _ _ k k).symm.trans (congrFun e k)
  have e1 : (Multiplicative.ofAdd (1 : ZMod (k + 1))) ^ k = 1 := (power_group _ k).symm.trans e'
  have e2 : (k : ZMod (k + 1)) = 0 := by
    rw [← ofAdd_nsmul, ofAdd_eq_one, nsmul_eq_mul, mul_one] at e1
    exact e1
  have := Nat.le_of_dvd hk ((ZMod.natCast_eq_zero_iff k (k + 1)).mp e2)
  omega

/-! ## Step 3: a class that loses an image -/

/-- `(ℕ, +, 0)` belongs to the class (c). -/
lemma naturalsC : IsC natAlg := by
  refine ⟨Multiplicative ℕ, inferInstance, ?_, fun x y z h => mul_right_cancel h⟩
  exact congrArg (Alg.mk ℕ) (funext fun c => funext fun a => by cases c <;> rfl)

/-- The map onto `{0, 1}` is `n ↦ min(n, 1)`. -/
lemma sign_eq_min (n : ℕ) : (sign n).1 = min n 1 := by
  unfold sign
  split <;> simp <;> omega

/-- `max(0, 1) = max(1, 1)` and `0 ≠ 1`. -/
lemma imageC : ¬ IsC maxAlg := by
  have cancel : ∀ A : Alg.{0,0} monoidSig, IsC A → ∀ x y z : A,
      A.op .mul ![x, z] = A.op .mul ![y, z] → x = y := by
    rintro _ ⟨M, _, rfl, h⟩ x y z e
    exact h x y z e
  intro h
  exact zero_ne_one (α := Fin 2) (cancel _ h (0 : Fin 2) (1 : Fin 2) (1 : Fin 2) rfl)

/-! ## The answer -/

/-- No set of identities, over any set of variables, describes the class. -/
def NotDescribed {σ : Signature.{0}} (K : Alg.{0,0} σ → Prop) : Prop :=
  ∀ (X : Type x) (E : Set (Term σ X × Term σ X)), ¬ DescribedBy E K

lemma not_products {σ : Signature.{0}} {K : Alg.{0,0} σ → Prop} {I : Type} {A : I → Alg.{0,0} σ}
    (hA : ∀ i, K (A i)) (h : ¬ K (prod A)) : ¬ ClosedUnderProducts K ∧ NotDescribed.{x} K :=
  ⟨fun c => h (c I A hA), fun _ _ d => h (d.closed.1 I A hA)⟩

/-- `x.alg.laws.which-classes.solution`. The classes (a) and (f) are described by the identities
listed; (b), (d), (e), (g) are not closed under products and (c) is not closed under images, so no
set of identities describes them. -/
theorem which_classes :
    (DescribedBy identitiesA IsA.{u} ∧ DescribedBy identitiesF IsF.{u}) ∧
    (¬ ClosedUnderProducts IsB ∧ NotDescribed.{x} IsB) ∧
    (¬ ClosedUnderProducts IsD ∧ NotDescribed.{x} IsD) ∧
    (¬ ClosedUnderProducts IsE ∧ NotDescribed.{x} IsE) ∧
    (¬ ClosedUnderProducts IsG ∧ NotDescribed.{x} IsG) ∧
    (¬ ClosedUnderImages IsC ∧ NotDescribed.{x} IsC) := by
  have hC : ¬ ClosedUnderImages IsC := fun c =>
    imageC (c _ _ signHom signHom_surjective naturalsC)
  refine ⟨⟨describedA, describedF⟩, not_products (fun _ => ⟨ZMod 2, inferInstance, rfl⟩) productB,
    not_products (fun _ => ⟨Fin 2, inferInstance, rfl, inferInstance⟩) productD,
    not_products (fun _ => ⟨Fin 2, inferInstance, rfl, fun x y => le_total x y⟩) productE,
    not_products (fun n => ⟨Multiplicative (ZMod (n + 1)), inferInstance, rfl,
      fun x => isOfFinOrder_of_finite x⟩) productG,
    hC, fun _ _ d => hC d.closed.2⟩

end Arche.Lessons.First.W2Laws.WhichClasses
