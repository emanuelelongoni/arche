import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.Algebra.Group.WithOne.Basic
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Fintype.Powerset
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Order.Hom.Lattice
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-! # Words, multiplicities, finite sets, and a table of free algebras

Free monoids, free commutative monoids and free semilattices (`alg.laws.normal-forms`) and the other
lines of the table `alg.laws.eg-free`. A free algebra is a member of the class for which every map
from `X` to a member of the class extends to exactly one homomorphism. -/

namespace Arche.Lessons.First.W2Laws.NormalForms
universe u v

variable {X : Type u}

/-! ## Step 1: words -/

section words
variable {M : Type v} [Monoid M]

/-- `f(x₁ ⋯ x_k) = a(x₁) ⋯ a(x_k)`. A product of several factors needs no brackets, so the products
for two words written one after the other are multiplied. -/
def onWords (a : X → M) : FreeMonoid X →* M where
  toFun w := (w.toList.map a).prod
  map_one' := rfl
  map_mul' v w := by rw [FreeMonoid.toList_mul, List.map_append, List.prod_append]

/-- A word is the product of its letters, so the values are forced. -/
lemma words_unique (a : X → M) (g : FreeMonoid X →* M) (hg : ∀ x, g (.of x) = a x)
    (w : FreeMonoid X) : g w = (w.toList.map a).prod := by
  have letters : w = (w.toList.map FreeMonoid.of).prod := by
    induction w using FreeMonoid.inductionOn' with
    | one => rfl
    | of_mul x w ih =>
      rw [FreeMonoid.toList_of_mul, List.map_cons, List.prod_cons, ← ih]
  conv_lhs => rw [letters]
  rw [map_list_prod, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun x _ => hg x)

theorem words (a : X → M) : ∃ f : FreeMonoid X →* M, (∀ x, f (.of x) = a x) ∧
    (∀ w, f w = (w.toList.map a).prod) ∧
    ∀ g : FreeMonoid X →* M, (∀ x, g (.of x) = a x) → g = f :=
  ⟨onWords a, fun _ => List.prod_singleton, fun _ => rfl,
    fun g hg => MonoidHom.ext fun w => words_unique a g hg w⟩
end words

/-! ## Step 2: multiplicities -/

section multiplicities
variable {M : Type v} [CommMonoid M]

/-- `f(m) = ∏ a(x)^{m(x)}`, a product over the finitely many `x` with `m(x) ≠ 0`. -/
def onFunctions (a : X → M) : Multiplicative (X →₀ ℕ) →* M where
  toFun m := m.toAdd.prod fun x k => a x ^ k
  map_one' := Finsupp.prod_zero_index
  map_mul' m m' := by
    classical
    exact Finsupp.prod_add_index' (fun x => pow_zero (a x)) fun x => pow_add (a x)

/-- `m` is a sum with `m(x)` summands for each generator `x`, so the values are forced. -/
lemma functions_unique (a : X → M) (g : Multiplicative (X →₀ ℕ) →* M)
    (hg : ∀ x, g (.ofAdd (Finsupp.single x 1)) = a x) (m : X →₀ ℕ) :
    g (.ofAdd m) = m.prod fun x k => a x ^ k := by
  have summands : m = ∑ x ∈ m.support, m x • Finsupp.single x 1 := by
    conv_lhs => rw [← Finsupp.sum_single m]
    exact Finset.sum_congr rfl fun x _ => by rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  conv_lhs => rw [summands]
  rw [ofAdd_sum, map_prod]
  exact Finset.prod_congr rfl fun x _ => by rw [ofAdd_nsmul, map_pow, hg]

theorem functions (a : X → M) : ∃ f : Multiplicative (X →₀ ℕ) →* M,
    (∀ x, f (.ofAdd (Finsupp.single x 1)) = a x) ∧
    (∀ m : X →₀ ℕ, f (.ofAdd m) = m.prod fun x k => a x ^ k) ∧
    ∀ g : Multiplicative (X →₀ ℕ) →* M, (∀ x, g (.ofAdd (Finsupp.single x 1)) = a x) → g = f :=
  ⟨onFunctions a, fun x => by simp [onFunctions], fun _ => rfl,
    fun g hg => MonoidHom.ext fun m => functions_unique a g hg m.toAdd⟩
end multiplicities

/-! ## Step 3: finite sets -/

/-- The nonempty finite subsets of `X`. -/
@[ext] structure Sets (X : Type u) where
  set : Finset X
  nonempty : set.Nonempty

namespace Sets
open Classical in
/-- The operation is the union. -/
noncomputable instance : CommSemigroup (Sets X) where
  mul S T := ⟨S.1 ∪ T.1, S.2.mono Finset.subset_union_left⟩
  mul_assoc _ _ _ := Sets.ext (Finset.union_assoc _ _ _)
  mul_comm _ _ := Sets.ext (Finset.union_comm _ _)

/-- `x` goes to `{x}`. -/
def of (x : X) : Sets X := ⟨{x}, Finset.singleton_nonempty x⟩

lemma mul_val [DecidableEq X] (S T : Sets X) : (S * T).1 = S.1 ∪ T.1 := by
  obtain rfl : ‹DecidableEq X› = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  rfl

lemma idem (S : Sets X) : S * S = S := by
  classical
  exact Sets.ext (Finset.union_self S.1)
end Sets

section finiteSets
variable {M : Type v} [CommSemigroup M]

/-- The product over a finite set, formed in `M` with a new neutral element so that the empty
product makes sense. -/
def total (a : X → M) (S : Finset X) : WithOne M := ∏ x ∈ S, (a x : WithOne M)

/-- For a nonempty set the product lies in `M`. -/
lemma total_mem (a : X → M) {S : Finset X} (h : S.Nonempty) : ∃ m : M, (m : WithOne M) = total a S := by
  classical
  induction h using Finset.Nonempty.cons_induction with
  | singleton x => exact ⟨a x, by simp [total]⟩
  | cons x S hx _ ih =>
    obtain ⟨m, hm⟩ := ih
    exact ⟨a x * m, by rw [total, Finset.prod_cons, WithOne.coe_mul, hm]; rfl⟩

open Classical in
/-- `f(S ∪ S') = f(S) f(S')`: the factors for `x ∈ S ∩ S'` occur twice, can be put next to each
other, and `a(x) a(x) = a(x)`. -/
lemma total_union (idem : ∀ m : M, m * m = m) (a : X → M) (S T : Finset X) :
    total a (S ∪ T) = total a S * total a T := by
  have twice : total a (S ∩ T) * total a (S ∩ T) = total a (S ∩ T) := by
    unfold total
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun x _ => by rw [← WithOne.coe_mul, idem]
  have hS : total a S = total a (S \ T) * total a (S ∩ T) := by
    unfold total
    rw [mul_comm, Finset.prod_inter_mul_prod_sdiff]
  have hT : total a T = total a (T \ S) * total a (S ∩ T) := by
    unfold total
    rw [mul_comm, Finset.inter_comm, Finset.prod_inter_mul_prod_sdiff]
  have hU : total a (S ∪ T) = total a (S \ T) * total a T := by
    unfold total
    rw [← Finset.sdiff_union_self_eq_union, Finset.prod_union Finset.sdiff_disjoint]
  rw [hU, hS, hT, mul_mul_mul_comm, twice, mul_assoc]

/-- `f(S) = ∏_{x ∈ S} a(x)`. -/
noncomputable def onSets (idem : ∀ m : M, m * m = m) (a : X → M) : Sets X →ₙ* M where
  toFun S := (total_mem a S.2).choose
  map_mul' S T := by
    classical
    apply WithOne.coe_injective
    rw [WithOne.coe_mul, (total_mem a S.2).choose_spec, (total_mem a T.2).choose_spec,
      (total_mem a (S * T).2).choose_spec, ← total_union idem, Sets.mul_val]

/-- `S` is the union of the sets `{x}` for `x ∈ S`, so the values are forced. -/
lemma sets_unique (a : X → M) (g : Sets X →ₙ* M) (hg : ∀ x, g (.of x) = a x) (S : Finset X)
    (h : S.Nonempty) : (g ⟨S, h⟩ : WithOne M) = total a S := by
  classical
  induction h using Finset.Nonempty.cons_induction with
  | singleton x => rw [total, Finset.prod_singleton, ← hg]; rfl
  | cons x S hx hS ih =>
    have union : (⟨Finset.cons x S hx, Finset.cons_nonempty hx⟩ : Sets X) = Sets.of x * ⟨S, hS⟩ :=
      Sets.ext ((Finset.cons_eq_insert x S hx).trans (Sets.mul_val (.of x) ⟨S, hS⟩).symm)
    rw [union, map_mul, hg, WithOne.coe_mul, ih, total, total, Finset.prod_cons]

theorem finiteSets (idem : ∀ m : M, m * m = m) (a : X → M) : ∃ f : Sets X →ₙ* M,
    (∀ x, f (.of x) = a x) ∧ (∀ S : Sets X, (f S : WithOne M) = ∏ x ∈ S.1, (a x : WithOne M)) ∧
    ∀ g : Sets X →ₙ* M, (∀ x, g (.of x) = a x) → g = f := by
  have formula (S : Sets X) : (onSets idem a S : WithOne M) = total a S.1 :=
    (total_mem a S.2).choose_spec
  refine ⟨onSets idem a, fun x => WithOne.coe_injective ?_, formula, fun g hg => ?_⟩
  · rw [formula]; exact Finset.prod_singleton _ _
  · exact MulHom.ext fun S => WithOne.coe_injective ((sets_unique a g hg S.1 S.2).trans (formula S).symm)
end finiteSets

/-- A set with `n` elements has `2 ^ n - 1` nonempty subsets. -/
lemma sets_card [Fintype X] : Nat.card (Sets X) = 2 ^ Fintype.card X - 1 := by
  classical
  have e : Nat.card (Sets X) = (Finset.univ.erase (∅ : Finset X)).card :=
    (Nat.card_congr ⟨fun S => ⟨S.1, S.2⟩, fun S => ⟨S.1, S.2⟩, fun _ => rfl, fun _ => rfl⟩).trans
      (Nat.subtype_card (p := Finset.Nonempty) _ fun S => by
        rw [Finset.mem_erase, Finset.ne_empty_iff_nonempty]; simp)
  rw [e, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_finset]

/-- `alg.laws.normal-forms.proof`. (a) The words with concatenation are a free monoid, (b) the
functions `X → ℕ` that are almost everywhere `0` are a free commutative monoid, (c) the nonempty
finite subsets with the union are a free semilattice, with the homomorphisms named in the proof. -/
theorem normal_forms (X : Type u) :
    ((∀ v w : FreeMonoid X, (v * w).toList = v.toList ++ w.toList) ∧
      (1 : FreeMonoid X).toList = [] ∧ (∀ x : X, (FreeMonoid.of x).toList = [x]) ∧
      ∀ (M : Type v) [Monoid M] (a : X → M), ∃ f : FreeMonoid X →* M, (∀ x, f (.of x) = a x) ∧
        (∀ w, f w = (w.toList.map a).prod) ∧
        ∀ g : FreeMonoid X →* M, (∀ x, g (.of x) = a x) → g = f) ∧
    (∀ (M : Type v) [CommMonoid M] (a : X → M), ∃ f : Multiplicative (X →₀ ℕ) →* M,
      (∀ x, f (.ofAdd (Finsupp.single x 1)) = a x) ∧
      (∀ m : X →₀ ℕ, f (.ofAdd m) = m.prod fun x k => a x ^ k) ∧
      ∀ g : Multiplicative (X →₀ ℕ) →* M,
        (∀ x, g (.ofAdd (Finsupp.single x 1)) = a x) → g = f) ∧
    ((∀ S T : Sets X, ((S * T).1 : Set X) = (S.1 : Set X) ∪ T.1) ∧ (∀ S : Sets X, S * S = S) ∧
      (∀ (M : Type v) [CommSemigroup M], (∀ m : M, m * m = m) → ∀ a : X → M,
        ∃ f : Sets X →ₙ* M, (∀ x, f (.of x) = a x) ∧
          (∀ S : Sets X, (f S : WithOne M) = ∏ x ∈ S.1, (a x : WithOne M)) ∧
          ∀ g : Sets X →ₙ* M, (∀ x, g (.of x) = a x) → g = f) ∧
      ∀ [Fintype X], Nat.card (Sets X) = 2 ^ Fintype.card X - 1) := by
  classical
  exact ⟨⟨FreeMonoid.toList_mul, rfl, fun _ => rfl, fun _ _ => words⟩, fun _ _ => functions,
    fun S T => by rw [Sets.mul_val, Finset.coe_union], Sets.idem, fun _ _ => finiteSets, sets_card⟩

/-! ## The table of free algebras -/

/-- One operation with one place: on `X × ℕ` it is `(x, k) ↦ (x, k + 1)`. -/
lemma unary {A : Type v} (s : A → A) (a : X → A) :
    ∃! f : X × ℕ → A, (∀ x k, f (x, k + 1) = s (f (x, k))) ∧ ∀ x, f (x, 0) = a x := by
  refine ⟨fun p => s^[p.2] (a p.1), ⟨fun x k => Function.iterate_succ_apply' s k _, fun _ => rfl⟩, ?_⟩
  rintro g ⟨h, h0⟩
  funext ⟨x, k⟩
  induction k with
  | zero => exact h0 x
  | succ k ih => rw [h, ih]; exact (Function.iterate_succ_apply' s k _).symm

/-- On one element: `ℕ` with the successor. -/
lemma unary_one {A : Type v} (s : A → A) (a : A) :
    ∃! f : ℕ → A, (∀ k, f (k + 1) = s (f k)) ∧ f 0 = a := by
  refine ⟨fun k => s^[k] a, ⟨fun k => Function.iterate_succ_apply' s k _, rfl⟩, ?_⟩
  rintro g ⟨h, h0⟩
  funext k
  induction k with
  | zero => exact h0
  | succ k ih => rw [h, ih]; exact (Function.iterate_succ_apply' s k _).symm

/-- Monoids on one element: `ℕ` with `+`, `n ↦ a ^ n`. -/
lemma monoid_one {M : Type v} [Monoid M] (a : M) :
    ∃! f : Multiplicative ℕ →* M, f (.ofAdd 1) = a :=
  ⟨⟨⟨fun n => a ^ n.toAdd, pow_zero a⟩, fun _ _ => pow_add a _ _⟩, pow_one a,
    fun g hg => MonoidHom.ext fun n => by
      change g (.ofAdd n.toAdd) = a ^ n.toAdd
      rw [← hg, ← map_pow, ← ofAdd_nsmul, smul_eq_mul, mul_one]⟩

/-- Commutative monoids on two elements: `ℕ²`, `(m, n) ↦ a ^ m * b ^ n`. -/
lemma commMonoid_two {M : Type v} [CommMonoid M] (a b : M) :
    ∃! f : Multiplicative (ℕ × ℕ) →* M, f (.ofAdd (1, 0)) = a ∧ f (.ofAdd (0, 1)) = b := by
  refine ⟨⟨⟨fun p => a ^ p.toAdd.1 * b ^ p.toAdd.2, by simp⟩, fun p q => ?_⟩, by simp, ?_⟩
  · change a ^ (p.toAdd.1 + q.toAdd.1) * b ^ (p.toAdd.2 + q.toAdd.2) = _
    rw [pow_add, pow_add, mul_mul_mul_comm]
  · rintro g ⟨rfl, rfl⟩
    refine MonoidHom.ext fun q => ?_
    obtain ⟨p, rfl⟩ := Multiplicative.ofAdd.surjective q
    change g (.ofAdd p) = g _ ^ p.1 * g _ ^ p.2
    rw [← map_pow g, ← map_pow g, ← map_mul g, ← ofAdd_nsmul, ← ofAdd_nsmul, ← ofAdd_add]
    exact congrArg g (Multiplicative.toAdd.injective (by simp))

/-- Groups on one element: `ℤ`. -/
lemma group_one {G : Type v} [Group G] (a : G) :
    ∃! f : Multiplicative ℤ →* G, f (.ofAdd 1) = a :=
  ⟨⟨⟨fun n => a ^ n.toAdd, zpow_zero a⟩, fun _ _ => zpow_add a _ _⟩, zpow_one a,
    fun g hg => MonoidHom.ext fun n => by
      change g (.ofAdd n.toAdd) = a ^ n.toAdd
      rw [← hg, ← map_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one]⟩

/-- Abelian groups: the functions `X → ℤ` that are almost everywhere `0`. -/
lemma abelian {G : Type v} [AddCommGroup G] (a : X → G) :
    ∃! f : (X →₀ ℤ) →+ G, ∀ x, f (Finsupp.single x 1) = a x := by
  classical
  refine ⟨⟨⟨fun m => m.sum fun x k => k • a x, Finsupp.sum_zero_index⟩, fun m m' =>
    Finsupp.sum_add_index' (h := fun x (k : ℤ) => k • a x) (fun x => zero_smul ℤ (a x)) fun x k l => add_smul k l (a x)⟩,
    fun x => (Finsupp.sum_single_index (h := fun x (k : ℤ) => k • a x) (zero_smul ℤ (a x))).trans (one_smul ℤ _), ?_⟩
  intro g hg
  refine AddMonoidHom.ext fun m => ?_
  change g m = m.sum fun x k => k • a x
  conv_lhs => rw [← Finsupp.sum_single m]
  rw [Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  change g _ = m x • a x
  rw [← hg, ← map_zsmul, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- Abelian groups on two elements: `ℤ²`. -/
lemma abelian_two {G : Type v} [AddCommGroup G] (a b : G) :
    ∃! f : ℤ × ℤ →+ G, f (1, 0) = a ∧ f (0, 1) = b := by
  refine ⟨⟨⟨fun p => p.1 • a + p.2 • b, by simp⟩, fun p q => ?_⟩, by simp, ?_⟩
  · change (p.1 + q.1) • a + (p.2 + q.2) • b = _
    rw [add_smul, add_smul, add_add_add_comm]
  · rintro g ⟨rfl, rfl⟩
    ext p
    change g p = p.1 • g _ + p.2 • g _
    rw [← map_zsmul, ← map_zsmul, ← map_add]
    exact congrArg g (by simp)

/-- Commutative rings with `1`: the polynomials with integer coefficients. -/
lemma rings {R : Type v} [CommRing R] (a : X → R) :
    ∃! f : MvPolynomial X ℤ →+* R, ∀ x, f (.X x) = a x :=
  ⟨MvPolynomial.eval₂Hom (Int.castRingHom R) a, MvPolynomial.eval₂Hom_X' _ _, fun g hg =>
    MvPolynomial.ringHom_ext (fun n => by simp) fun x => by rw [hg, MvPolynomial.eval₂Hom_X']⟩

lemma rings_one {R : Type v} [CommRing R] (a : R) :
    ∃! f : Polynomial ℤ →+* R, f .X = a :=
  ⟨Polynomial.eval₂RingHom (Int.castRingHom R) a, Polynomial.eval₂_X _ _, fun g hg =>
    Polynomial.ringHom_ext (fun n => by simp) (hg.trans (Polynomial.eval₂_X _ _).symm)⟩

/-- Semilattices on one element: one element. -/
lemma sets_one (S : Sets Unit) : S = .of () := by
  obtain ⟨S, y, hy⟩ := S
  exact Sets.ext (Finset.eq_singleton_iff_unique_mem.mpr ⟨hy, fun _ _ => rfl⟩)

/-- Semilattices on two elements: `x`, `y` and `xy`. -/
lemma sets_two : (∀ S : Sets Bool, S = .of true ∨ S = .of false ∨ S = .of true * .of false) ∧
    Nat.card (Sets Bool) = 3 := by
  refine ⟨fun S => ?_, by rw [sets_card, Fintype.card_bool]; rfl⟩
  have h : ∀ T : Finset Bool, T.Nonempty → T = {true} ∨ T = {false} ∨ T = {true} ∪ {false} := by
    decide
  rcases h S.1 S.2 with e | e | e
  · exact .inl (Sets.ext e)
  · exact .inr (.inl (Sets.ext e))
  · exact .inr (.inr (Sets.ext (e.trans (Sets.mul_val (.of true) (.of false)).symm)))

/-! ## Lattices -/

/-- The lattice `L` with four elements, as pairs of truth values: `x = (1, 0)`, `y = (0, 1)`. -/
abbrev L := Bool × Bool
def lx : L := (true, false)
def ly : L := (false, true)

/-- `x ↦ a`, `y ↦ b`, `x ∧ y ↦ a ∧ b`, `x ∨ y ↦ a ∨ b`. -/
def onL {A : Type v} [Lattice A] (a b : A) : L → A
  | (true, false) => a
  | (false, true) => b
  | (false, false) => a ⊓ b
  | (true, true) => a ⊔ b

/-- One checks the pairs, with idempotence and absorption. -/
def onLHom {A : Type v} [Lattice A] (a b : A) : LatticeHom L A where
  toFun := onL a b
  map_sup' := by
    have h : a ⊓ b ≤ a ⊔ b := inf_le_left.trans le_sup_left
    rintro ⟨_ | _, _ | _⟩ ⟨_ | _, _ | _⟩ <;> simp [onL, sup_comm b a, h]
  map_inf' := by
    have h : a ⊓ b ≤ a ⊔ b := inf_le_left.trans le_sup_left
    rintro ⟨_ | _, _ | _⟩ ⟨_ | _, _ | _⟩ <;> simp [onL, inf_comm b a, h]

/-- `L` is free on `x, y`. -/
lemma lattice_two {A : Type v} [Lattice A] (a b : A) : ∃! f : LatticeHom L A, f lx = a ∧ f ly = b := by
  refine ⟨onLHom a b, ⟨rfl, rfl⟩, ?_⟩
  rintro g ⟨rfl, rfl⟩
  ext ⟨_ | _, _ | _⟩
  · exact map_inf g lx ly
  · rfl
  · rfl
  · exact map_sup g lx ly

/-- The four elements are `x`, `y`, `x ∧ y`, `x ∨ y`; `x` and `y` are not comparable. -/
lemma L_elements : (∀ z : L, z = lx ∨ z = ly ∨ z = lx ⊓ ly ∨ z = lx ⊔ ly) ∧ Nat.card L = 4 ∧
    ¬ lx ≤ ly ∧ ¬ ly ≤ lx :=
  ⟨by decide, by simp [Nat.card_eq_fintype_card], by decide, by decide⟩

lemma lattice_one {A : Type v} [Lattice A] (a : A) : ∃! f : LatticeHom PUnit.{1} A, f ⟨⟩ = a :=
  ⟨⟨⟨fun _ => a, fun _ _ => (sup_idem a).symm⟩, fun _ _ => (inf_idem a).symm⟩, rfl,
    fun _ hg => LatticeHom.ext fun _ => hg⟩

/-! ## Laws make free algebras smaller -/

/-- The homomorphism from words to functions with `x ↦ x` counts the letters. -/
noncomputable def count : FreeMonoid X →* Multiplicative (X →₀ ℕ) := onWords fun x => .ofAdd (Finsupp.single x 1)

/-- Two words go to the same function exactly if they differ in the order of the letters. -/
lemma count_eq (v w : FreeMonoid X) : count v = count w ↔ v.toList.Perm w.toList := by
  classical
  have h (w : FreeMonoid X) : count w = .ofAdd (Multiset.toFinsupp (w.toList : Multiset X)) := by
    induction w using FreeMonoid.inductionOn' with
    | one => simp
    | of_mul x w ih =>
      rw [map_mul, ih, FreeMonoid.toList_of_mul, ← Multiset.cons_coe, ← Multiset.singleton_add,
        map_add, ofAdd_add, Multiset.toFinsupp_singleton]
      exact congrArg (· * _) List.prod_singleton
  rw [h, h, Multiplicative.ofAdd.injective.eq_iff, Multiset.toFinsupp.injective.eq_iff,
    Multiset.coe_eq_coe]

/-- The words `xxy`, `xyx`, `yxx` are different and become one function with the values `2, 1`;
the set belonging to it is `{x, y}`. -/
lemma smaller [DecidableEq X] {x y : X} (h : x ≠ y) :
    let a := FreeMonoid.of x; let b := FreeMonoid.of y
    let m : X →₀ ℕ := Finsupp.single x 2 + Finsupp.single y 1
    a * b ≠ b * a ∧ count (a * b) = count (b * a) ∧
    (a * a * b ≠ a * b * a ∧ a * b * a ≠ b * a * a ∧ a * a * b ≠ b * a * a) ∧
    (count (a * a * b) = .ofAdd m ∧ count (a * b * a) = .ofAdd m ∧ count (b * a * a) = .ofAdd m) ∧
    m x = 2 ∧ m y = 1 ∧ m.support = {x, y} := by
  intro a b m
  have ne {v w : FreeMonoid X} (e : v.toList ≠ w.toList) : v ≠ w := fun k => e (congrArg _ k)
  have h1 : count (a * a * b) = .ofAdd m := by
    have two : Finsupp.single x 2 = Finsupp.single x 1 + Finsupp.single x 1 :=
      Finsupp.single_add x 1 1
    have c (z : X) : count (.of z) = .ofAdd (Finsupp.single z 1) := List.prod_singleton
    rw [map_mul, map_mul, c, c, ← ofAdd_add, ← ofAdd_add, ← two]
  refine ⟨ne ?_, by rw [map_mul, map_mul, mul_comm], ⟨ne ?_, ne ?_, ne ?_⟩,
    ⟨h1, ?_, ?_⟩, by simp [m, h.symm], by simp [m, h], ?_⟩
  · simp [a, b, FreeMonoid.toList_mul, h]
  · simp [a, b, FreeMonoid.toList_mul, h.symm]
  · simp [a, b, FreeMonoid.toList_mul, h]
  · simp [a, b, FreeMonoid.toList_mul, h]
  · rw [← h1]; simp only [map_mul]; exact mul_right_comm _ _ _
  · rw [← h1]; simp only [map_mul]; rw [mul_assoc, mul_comm]
  · ext z
    by_cases hx : x = z <;> by_cases hy : y = z <;> simp [m, hx, hy, eq_comm]

/-- `alg.laws.eg-free`: the lines of the table in their order, and what commutativity and `xx = x`
do to words. The lines for monoids, commutative monoids and semilattices on an arbitrary set are
`normal_forms`; where only one element is treated separately, two elements are the case of a set
`X` with two elements. -/
theorem eg_free (X : Type u) :
    -- sets
    (∀ (A : Type v) (a : X → A), ∃! f : X → A, ∀ x, f x = a x) ∧
    -- one operation with one place: any set, and one element (two elements: `X = Bool`)
    ((∀ (A : Type v) (s : A → A) (a : X → A),
        ∃! f : X × ℕ → A, (∀ x k, f (x, k + 1) = s (f (x, k))) ∧ ∀ x, f (x, 0) = a x) ∧
      ∀ (A : Type v) (s : A → A) (a : A), ∃! f : ℕ → A, (∀ k, f (k + 1) = s (f k)) ∧ f 0 = a) ∧
    -- monoids on one element; commutative monoids on one and two elements
    ((∀ (M : Type v) [Monoid M] (a : M), ∃! f : Multiplicative ℕ →* M, f (.ofAdd 1) = a) ∧
      ∀ (M : Type v) [CommMonoid M] (a b : M),
        ∃! f : Multiplicative (ℕ × ℕ) →* M, f (.ofAdd (1, 0)) = a ∧ f (.ofAdd (0, 1)) = b) ∧
    -- groups: the elements are the reduced words
    ((∀ (G : Type v) [Group G] (a : X → G), ∃! f : FreeGroup X →* G, ∀ x, f (.of x) = a x) ∧
      (∀ [DecidableEq X], Function.Injective (FreeGroup.toWord (α := X)) ∧
        Set.range (FreeGroup.toWord (α := X)) = {w | FreeGroup.IsReduced w}) ∧
      ∀ (G : Type v) [Group G] (a : G), ∃! f : Multiplicative ℤ →* G, f (.ofAdd 1) = a) ∧
    -- abelian groups
    ((∀ (G : Type v) [AddCommGroup G] (a : X → G),
        ∃! f : (X →₀ ℤ) →+ G, ∀ x, f (Finsupp.single x 1) = a x) ∧
      ∀ (G : Type v) [AddCommGroup G] (a b : G),
        ∃! f : ℤ × ℤ →+ G, f (1, 0) = a ∧ f (0, 1) = b) ∧
    -- commutative rings with 1
    ((∀ (R : Type v) [CommRing R] (a : X → R),
        ∃! f : MvPolynomial X ℤ →+* R, ∀ x, f (.X x) = a x) ∧
      ∀ (R : Type v) [CommRing R] (a : R), ∃! f : Polynomial ℤ →+* R, f .X = a) ∧
    -- semilattices on one and two elements
    ((∀ S : Sets Unit, S = .of ()) ∧
      (∀ S : Sets Bool, S = .of true ∨ S = .of false ∨ S = .of true * .of false) ∧
      Nat.card (Sets Bool) = 3) ∧
    -- lattices on one and two elements
    ((∀ (A : Type v) [Lattice A] (a : A), ∃! f : LatticeHom PUnit.{1} A, f ⟨⟩ = a) ∧
      (∀ (A : Type v) [Lattice A] (a b : A), ∃! f : LatticeHom L A, f lx = a ∧ f ly = b) ∧
      (∀ z : L, z = lx ∨ z = ly ∨ z = lx ⊓ ly ∨ z = lx ⊔ ly) ∧ Nat.card L = 4 ∧
      ¬ lx ≤ ly ∧ ¬ ly ≤ lx) ∧
    -- laws make free algebras smaller
    (∀ v w : FreeMonoid X, count v = count w ↔ v.toList.Perm w.toList) ∧
    ∀ [DecidableEq X] (x y : X), x ≠ y →
      let a := FreeMonoid.of x; let b := FreeMonoid.of y
      let m : X →₀ ℕ := Finsupp.single x 2 + Finsupp.single y 1
      a * b ≠ b * a ∧ count (a * b) = count (b * a) ∧
      (a * a * b ≠ a * b * a ∧ a * b * a ≠ b * a * a ∧ a * a * b ≠ b * a * a) ∧
      (count (a * a * b) = .ofAdd m ∧ count (a * b * a) = .ofAdd m ∧
        count (b * a * a) = .ofAdd m) ∧
      m x = 2 ∧ m y = 1 ∧ m.support = {x, y} := by
  refine ⟨fun _ a => ⟨a, fun _ => rfl, fun _ h => funext h⟩, ⟨fun _ => unary, fun _ => unary_one⟩,
    ⟨fun _ _ => monoid_one, fun _ _ => commMonoid_two⟩, ⟨fun G _ a => ?_, ?_, fun _ _ => group_one⟩,
    ⟨fun _ _ => abelian, fun _ _ => abelian_two⟩, ⟨fun _ _ => rings, fun _ _ => rings_one⟩,
    ⟨sets_one, sets_two⟩,
    ⟨fun _ _ => lattice_one, fun _ _ => lattice_two, L_elements⟩, count_eq, fun _ _ => smaller⟩
  · exact ⟨FreeGroup.lift a, fun _ => FreeGroup.lift_apply_of, fun g hg =>
      FreeGroup.ext_hom _ _ fun x => (hg x).trans FreeGroup.lift_apply_of.symm⟩
  · intro _
    refine ⟨FreeGroup.toWord_injective, Set.ext fun w => ⟨?_, fun h => ⟨FreeGroup.mk w, ?_⟩⟩⟩
    · rintro ⟨z, rfl⟩; exact FreeGroup.isReduced_toWord
    · rw [FreeGroup.toWord_mk]; exact FreeGroup.IsReduced.reduce_eq h

end Arche.Lessons.First.W2Laws.NormalForms
