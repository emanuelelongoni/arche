import Arche.Lessons.Category.Thin
import Arche.Lessons.Modules.FreeCoordinates

/-!
Categories whose arrows are composed by a rule of their own (issue 487): partial functions, relations
and matrices. `K.comp f g` is the prose `g ∘ f`. Mathlib's `PFun`, `RelCat` and the associativity of
its matrix product are not used.
-/

set_option autoImplicit false

namespace Arche.Lessons.Category.ComposedArrows

open Arche.Lessons.Category.Thin

universe u

section PartialFunctions

/-- cat.examples.partial-functions. A function defined on a subset of `A`. -/
structure Partial (A B : Type u) : Type u where
  dom : Set A
  val : ∀ x, x ∈ dom → B

variable {A B C D : Type u}

/-- Equality of partial functions: the same domain and the same values. -/
theorem Partial.eq {f g : Partial A B} (hd : ∀ x, x ∈ f.dom ↔ x ∈ g.dom)
    (hv : ∀ x (h : x ∈ f.dom) (k : x ∈ g.dom), f.val x h = g.val x k) : f = g := by
  obtain ⟨F, f⟩ := f
  obtain ⟨G, g⟩ := g
  obtain rfl : F = G := Set.ext hd
  obtain rfl : f = g := funext fun x => funext fun h => hv x h h
  rfl

/-- The composite `g ∘ f`, defined where both steps can be carried out. -/
def Partial.after (g : Partial B C) (f : Partial A B) : Partial A C where
  dom := {x | ∃ h : x ∈ f.dom, f.val x h ∈ g.dom}
  val x h := g.val (f.val x h.1) h.2

/-- The identity function, defined on all of `A`. -/
def Partial.one (A : Type u) : Partial A A := ⟨Set.univ, fun x _ => x⟩

/-- cat.examples.partial-functions.proof step 1, condition (1). -/
def AllStages (f : Partial A B) (g : Partial B C) (h : Partial C D) (x : A) : Prop :=
  ∃ (p : x ∈ f.dom) (q : f.val x p ∈ g.dom), g.val (f.val x p) q ∈ h.dom

/-- cat.examples.partial-functions.proof step 1. Both domains are given by condition (1). -/
theorem domains (f : Partial A B) (g : Partial B C) (h : Partial C D) (x : A) :
    (x ∈ (h.after (g.after f)).dom ↔ AllStages f g h x) ∧
    (x ∈ ((h.after g).after f).dom ↔ AllStages f g h x) :=
  ⟨⟨fun ⟨⟨p, q⟩, r⟩ => ⟨p, q, r⟩, fun ⟨p, q, r⟩ => ⟨⟨p, q⟩, r⟩⟩,
    ⟨fun ⟨p, q, r⟩ => ⟨p, q, r⟩, fun ⟨p, q, r⟩ => ⟨p, q, r⟩⟩⟩

/-- cat.examples.partial-functions.proof steps 1–2. Equal domains, then equal values. -/
theorem partial_assoc (f : Partial A B) (g : Partial B C) (h : Partial C D) :
    h.after (g.after f) = (h.after g).after f := by
  refine Partial.eq (fun x => (domains f g h x).1.trans (domains f g h x).2.symm) ?_
  intro x p q
  have left : (h.after (g.after f)).val x p = h.val (g.val (f.val x p.1.1) p.1.2) p.2 := rfl
  have right : ((h.after g).after f).val x q = h.val (g.val (f.val x q.1) q.2.1) q.2.2 := rfl
  exact left.trans right.symm

/-- cat.examples.partial-functions.proof step 3. -/
theorem partial_one (f : Partial A B) :
    f.after (Partial.one A) = f ∧ (Partial.one B).after f = f := by
  constructor
  · exact Partial.eq (fun x => ⟨fun ⟨_, h⟩ => h, fun h => ⟨trivial, h⟩⟩) fun _ _ _ => rfl
  · exact Partial.eq (fun x => ⟨fun ⟨h, _⟩ => h, fun h => ⟨h, trivial⟩⟩) fun _ _ _ => rfl

/-- cat.examples.partial-functions.proof steps 1–4. -/
theorem partial_functions :
    (∀ (A B C D : Type u) (f : Partial A B) (g : Partial B C) (h : Partial C D),
      h.after (g.after f) = (h.after g).after f) ∧
    (∀ (A B : Type u) (f : Partial A B),
      f.after (Partial.one A) = f ∧ (Partial.one B).after f = f) ∧
    ∃ K : CatOn (fun A B : Type u => Partial A B), (∀ A, K.id A = Partial.one A) ∧
      ∀ A B C (f : Partial A B) (g : Partial B C), K.comp f g = g.after f :=
  ⟨fun _ _ _ _ => partial_assoc, fun _ _ => partial_one,
    ⟨{ id := Partial.one
       comp := fun f g => g.after f
       id_comp := fun f => (partial_one f).1
       comp_id := fun f => (partial_one f).2
       assoc := partial_assoc }, fun _ => rfl, fun _ _ _ _ _ => rfl⟩⟩

/-- cat.examples.partial-functions, the example: n - 1 for n ≥ 1, and n / 2 for even n. -/
theorem partial_example :
    let f : Partial ℕ ℕ := ⟨{n | 1 ≤ n}, fun n _ => n - 1⟩
    let g : Partial ℕ ℕ := ⟨{n | Even n}, fun n _ => n / 2⟩
    (∀ n, n ∈ (g.after f).dom ↔ Odd n) ∧ (∀ n h, (g.after f).val n h = (n - 1) / 2) ∧
    (∀ n, n ∈ (f.after g).dom ↔ Even n ∧ 2 ≤ n) ∧ ∀ n h, (f.after g).val n h = n / 2 - 1 := by
  refine ⟨fun n => ?_, fun _ _ => rfl, fun n => ?_, fun _ _ => rfl⟩
  · change (∃ _ : 1 ≤ n, Even (n - 1)) ↔ Odd n
    rw [exists_prop, Nat.even_iff, Nat.odd_iff]
    omega
  · change (∃ _ : Even n, 1 ≤ n / 2) ↔ Even n ∧ 2 ≤ n
    rw [exists_prop, Nat.even_iff]
    omega

end PartialFunctions

section Relations

variable {A B C D : Type u}

/-- cat.examples.relations. The composite `S ∘ R` as a set of pairs. -/
def relAfter (S : Set (B × C)) (R : Set (A × B)) : Set (A × C) :=
  {p | ∃ b, (p.1, b) ∈ R ∧ (b, p.2) ∈ S}

/-- The identity relation. -/
def diag (A : Type u) : Set (A × A) := {p | p.1 = p.2}

/-- cat.examples.relations.proof step 1. Both bracketings contain the pairs joined by a chain. -/
theorem chains (R : Set (A × B)) (S : Set (B × C)) (T : Set (C × D)) (a : A) (d : D) :
    ((a, d) ∈ relAfter T (relAfter S R) ↔ ∃ c b, (a, b) ∈ R ∧ (b, c) ∈ S ∧ (c, d) ∈ T) ∧
    ((a, d) ∈ relAfter (relAfter T S) R ↔ ∃ b c, (a, b) ∈ R ∧ (b, c) ∈ S ∧ (c, d) ∈ T) :=
  ⟨⟨fun ⟨c, ⟨b, r, s⟩, t⟩ => ⟨c, b, r, s, t⟩, fun ⟨c, b, r, s, t⟩ => ⟨c, ⟨b, r, s⟩, t⟩⟩,
    ⟨fun ⟨b, r, c, s, t⟩ => ⟨b, c, r, s, t⟩, fun ⟨b, c, r, s, t⟩ => ⟨b, r, c, s, t⟩⟩⟩

/-- cat.examples.relations.proof step 1. The two elements may be named in either order. -/
theorem rel_assoc (R : Set (A × B)) (S : Set (B × C)) (T : Set (C × D)) :
    relAfter T (relAfter S R) = relAfter (relAfter T S) R := by
  ext ⟨a, d⟩
  rw [(chains R S T a d).1, (chains R S T a d).2]
  exact ⟨fun ⟨c, b, h⟩ => ⟨b, c, h⟩, fun ⟨b, c, h⟩ => ⟨c, b, h⟩⟩

/-- cat.examples.relations.proof step 2. -/
theorem rel_one (R : Set (A × B)) : relAfter R (diag A) = R ∧ relAfter (diag B) R = R := by
  constructor
  · ext ⟨a, b⟩
    constructor
    · rintro ⟨a', h, r⟩
      obtain rfl : a = a' := h
      exact r
    · exact fun r => ⟨a, rfl, r⟩
  · ext ⟨a, b⟩
    constructor
    · rintro ⟨b', r, h⟩
      obtain rfl : b' = b := h
      exact r
    · exact fun r => ⟨b, r, rfl⟩

/-- cat.examples.relations.proof steps 1–3 and the closing remark on an empty set in the middle. -/
theorem relations :
    (∀ (A B C D : Type u) (R : Set (A × B)) (S : Set (B × C)) (T : Set (C × D)),
      relAfter T (relAfter S R) = relAfter (relAfter T S) R) ∧
    (∀ (A B : Type u) (R : Set (A × B)), relAfter R (diag A) = R ∧ relAfter (diag B) R = R) ∧
    (∃ K : CatOn (fun A B : Type u => Set (A × B)), (∀ A, K.id A = diag A) ∧
      ∀ A B C (R : Set (A × B)) (S : Set (B × C)), K.comp R S = relAfter S R) ∧
    ∀ (A B C D : Type u) (R : Set (A × B)) (S : Set (B × C)) (T : Set (C × D)),
      IsEmpty B ∨ IsEmpty C → relAfter T (relAfter S R) = ∅ := by
  refine ⟨fun _ _ _ _ => rel_assoc, fun _ _ => rel_one,
    ⟨{ id := diag
       comp := fun R S => relAfter S R
       id_comp := fun R => (rel_one R).1
       comp_id := fun R => (rel_one R).2
       assoc := rel_assoc }, fun _ => rfl, fun _ _ _ _ _ => rfl⟩, ?_⟩
  intro A B C D R S T h
  ext ⟨a, d⟩
  rw [(chains R S T a d).1]
  constructor
  · rintro ⟨c, b, _⟩
    exact h.elim (fun e => e.elim b) fun e => e.elim c
  · exact False.elim

/-- cat.examples.relations, the example. `R = {(1,p), (1,q), (2,r)}` and `S = {(p,u), (q,u), (q,v)}`. -/
theorem relation_example :
    relAfter ({(0, 0), (1, 0), (1, 1)} : Set (Fin 3 × Fin 2))
      ({(0, 0), (0, 1), (1, 2)} : Set (Fin 2 × Fin 3)) = {(0, 0), (0, 1)} := by
  ext ⟨a, c⟩
  simp only [relAfter, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  revert a c
  decide

end Relations

section Matrices

open Arche.Lessons.Modules.FreeCoordinates

variable {R : Type u} [CommRing R] {m n p q : ℕ}

/-- An `n × m` matrix. Its linear map is `T_A v = A · v`, from `R^m` to `R^n`. -/
abbrev Mat (R : Type u) (m n : ℕ) := Matrix (Fin n) (Fin m) R

/-- cat.examples.matrices.proof step 1. The map `T_A`, linear by mod.free.matrix, part 3. -/
def T (A : Mat R m n) : (Fin m → R) →ₗ[R] (Fin n → R) :=
  ((products mul_comm).2.1 A).mk'

theorem T_apply (A : Mat R m n) (v : Fin m → R) : T A v = A.mulVec v := rfl

/-- cat.examples.matrices.proof step 1. A linear map has exactly one matrix (mod.free.matrix,
part 3). -/
theorem one_matrix (L : (Fin m → R) →ₗ[R] (Fin n → R)) : ∃! A : Mat R m n, T A = L := by
  obtain ⟨A, h, u⟩ := (products mul_comm).2.2 L
  exact ⟨A, LinearMap.ext fun v => (h v).symm, fun B k => u B fun v => by rw [← k, T_apply]⟩

theorem T_injective {A B : Mat R m n} (h : ∀ v, T A v = T B v) : A = B :=
  (one_matrix (T B)).unique (LinearMap.ext h) rfl

/-- cat.examples.matrices.proof step 1. The composite `T_B ∘ T_A` is linear. -/
def composite (B : Mat R n p) (A : Mat R m n) : (Fin m → R) →ₗ[R] (Fin p → R) where
  toFun v := T B (T A v)
  map_add' v w := by rw [map_add, map_add]
  map_smul' r v := by rw [map_smul, map_smul]; rfl

/-- cat.examples.matrices. The product is the one matrix of the composite map. -/
noncomputable def prod (B : Mat R n p) (A : Mat R m n) : Mat R m p :=
  (one_matrix (composite B A)).choose

theorem T_prod (B : Mat R n p) (A : Mat R m n) (v : Fin m → R) : T (prod B A) v = T B (T A v) :=
  congrArg (fun L : (Fin m → R) →ₗ[R] (Fin p → R) => L v)
    (one_matrix (composite B A)).choose_spec.1

/-- Evaluating at a unit column gives a column of the matrix. -/
theorem T_unit (A : Mat R m n) (j : Fin m) (i : Fin n) : T A (unitColumn j) i = A i j := by
  rw [T_apply, ← matrix_product, columnMap_unit]

/-- cat.examples.matrices.proof step 2. Read the `j`-th column, then multiply it by `B`. -/
theorem entries (B : Mat R n p) (A : Mat R m n) (i : Fin p) (j : Fin m) :
    prod B A i j = ∑ k, B i k * A k j := by
  have column : T A (unitColumn j) = fun k => A k j := funext (T_unit A j)
  calc
    prod B A i j = T (prod B A) (unitColumn j) i := (T_unit _ j i).symm
    _ = T B (T A (unitColumn j)) i := by rw [T_prod]
    _ = T B (fun k => A k j) i := by rw [column]
    _ = ∑ k, B i k * A k j := rfl

/-- cat.examples.matrices.proof step 3. Equality of matrices is read off from equality of maps. -/
theorem prod_assoc (C : Mat R p q) (B : Mat R n p) (A : Mat R m n) :
    prod C (prod B A) = prod (prod C B) A := by
  apply T_injective
  intro v
  calc
    T (prod C (prod B A)) v = T C (T (prod B A) v) := T_prod _ _ _
    _ = T C (T B (T A v)) := by rw [T_prod]
    _ = T (prod C B) (T A v) := (T_prod _ _ _).symm
    _ = T (prod (prod C B) A) v := (T_prod _ _ _).symm

/-- The matrix with 1 in the places (i, i) and 0 elsewhere. -/
def I (R : Type u) [CommRing R] (n : ℕ) : Mat R n n := Matrix.of fun i j => if i = j then 1 else 0

/-- cat.examples.matrices.proof step 4. The matrix `I` gives the identity function. -/
theorem T_I (v : Fin n → R) : T (I R n) v = v := by
  funext i
  change ∑ j, (if i = j then (1 : R) else 0) * v j = v i
  rw [Finset.sum_eq_single i (fun j _ h => by rw [ite_eq_right (Ne.symm h), zero_mul])
    (fun h => (h (Finset.mem_univ i)).elim), ite_eq_left rfl, one_mul]

/-- cat.examples.matrices.proof step 4. -/
theorem prod_one (A : Mat R m n) : prod (I R n) A = A ∧ prod A (I R m) = A :=
  ⟨T_injective fun v => by rw [T_prod, T_I], T_injective fun v => by rw [T_prod, T_I]⟩

/-- cat.examples.matrices.proof steps 1–5. An arrow from `m` to `n` is an `n × m` matrix. -/
theorem matrices (R : Type u) [CommRing R] :
    (∀ (m n p : ℕ) (B : Mat R n p) (A : Mat R m n),
      (∃! D : Mat R m p, ∀ v, D.mulVec v = B.mulVec (A.mulVec v)) ∧
      (∀ v, (prod B A).mulVec v = B.mulVec (A.mulVec v)) ∧
      ∀ i j, prod B A i j = ∑ k, B i k * A k j) ∧
    (∀ (m n p q : ℕ) (C : Mat R p q) (B : Mat R n p) (A : Mat R m n),
      prod C (prod B A) = prod (prod C B) A) ∧
    (∀ (m n : ℕ) (A : Mat R m n), prod (I R n) A = A ∧ prod A (I R m) = A) ∧
    (∃ K : CatOn (Mat R), (∀ n, K.id n = I R n) ∧
      ∀ m n p (A : Mat R m n) (B : Mat R n p), K.comp A B = prod B A) ∧
    ∀ (m p : ℕ) (B : Mat R 0 p) (A : Mat R m 0), prod B A = 0 := by
  refine ⟨fun m n p B A => ⟨⟨prod B A, T_prod B A, fun D h => ?_⟩, T_prod B A, entries B A⟩,
    fun _ _ _ _ => prod_assoc, fun _ _ => prod_one,
    ⟨{ id := I R
       comp := fun A B => prod B A
       id_comp := fun A => (prod_one A).2
       comp_id := fun A => (prod_one A).1
       assoc := fun A B C => prod_assoc C B A }, fun _ => rfl, fun _ _ _ _ _ => rfl⟩, ?_⟩
  · exact T_injective fun v => (h v).trans (T_prod B A v).symm
  · intro m p B A
    ext i j
    rw [entries]
    rfl

end Matrices

end Arche.Lessons.Category.ComposedArrows
