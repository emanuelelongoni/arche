import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Order.Hom.Basic
import Arche.Lessons.Category.Polarity

/-! # Every Galois connection between power sets comes from a relation

For a relation `R` the maps `ρ` and `λ` are `cols R` and `rows R` of the file `Polarity`:
`ρ(A) = {y | ∀ a ∈ A, R a y}` and `λ(B) = {x | ∀ b ∈ B, R x b}`. -/

namespace Arche.Lessons.First.W2Closure.Relation
open Arche.Polarity

variable {X Y : Type*}

/-- A Galois connection between the power sets of `X` and `Y`. -/
def Connection (f : Set X → Set Y) (g : Set Y → Set X) : Prop :=
  ∀ A B, B ⊆ f A ↔ A ⊆ g B

/-- The relation of the statement: `x R y` if `y ∈ f({x})`. -/
def rel (f : Set X → Set Y) (x : X) (y : Y) : Prop := y ∈ f {x}

/-- The cited fact: `f` sends a union to an intersection. -/
theorem union {f : Set X → Set Y} {g : Set Y → Set X} (h : Connection f g)
    {ι : Type*} (A : ι → Set X) : f (⋃ i, A i) = ⋂ i, f (A i) := by
  ext y
  rw [← Set.singleton_subset_iff, h, Set.iUnion_subset_iff, Set.mem_iInter]
  exact forall_congr' fun i => by rw [← h, Set.singleton_subset_iff]

/-- Step 1 for `f`: a set is the union of its one-element subsets. -/
theorem left {f : Set X → Set Y} {g : Set Y → Set X} (h : Connection f g) : f = cols (rel f) := by
  funext A
  have pieces : A = ⋃ a : A, {(a : X)} := (Set.iUnion_of_singleton_coe A).symm
  calc f A = f (⋃ a : A, {(a : X)}) := congrArg f pieces
    _ = ⋂ a : A, f {(a : X)} := union h _
    _ = cols (rel f) A := by
      ext y
      simp only [Set.mem_iInter, Subtype.forall]
      rfl

/-- Step 1 for `g`. -/
theorem right {f : Set X → Set Y} {g : Set Y → Set X} (h : Connection f g) : g = rows (rel f) := by
  funext B
  ext x
  calc x ∈ g B ↔ {x} ⊆ g B := Set.singleton_subset_iff.symm
    _ ↔ B ⊆ f {x} := (h _ _).symm
    _ ↔ x ∈ rows (rel f) B := Iff.rfl

/-- Step 2. `ρ({x})` is the set of all `y` with `x R y`, so `ρ` determines `R`. -/
theorem determined {f : Set X → Set Y} {R : X → Y → Prop} (h : f = cols R) : R = rel f := by
  subst h
  funext x y
  exact propext ⟨fun hR a ha => (Set.mem_singleton_iff.1 ha) ▸ hR, fun hy => hy x rfl⟩

/-- The relation `x ∈ C` between `X` and the set of closed sets of `c`. -/
def inClosed (c : Set X → Set X) (x : X) (C : {C : Set X // c C = C}) : Prop := x ∈ C.1

/-- The cited fact: `c(A)` is the intersection of the closed sets that contain `A`. -/
theorem closure_eq {c : Set X → Set X} (h : IsClosure c) (A : Set X) :
    c A = ⋂₀ {C | c C = C ∧ A ⊆ C} := by
  apply Set.Subset.antisymm
  · rintro x hx C ⟨closed, sub⟩
    exact closed ▸ h.2.1 sub hx
  · exact fun x hx => hx (c A) ⟨h.2.2 A, h.1 A⟩

/-- Step 3. `ρ(A)` consists of the closed sets that contain `A`; `λ` sends it to their
intersection, which is `c(A)`. -/
theorem from_closure {c : Set X → Set X} (h : IsClosure c) (A : Set X) :
    rows (inClosed c) (cols (inClosed c) A) = c A := by
  have around : cols (inClosed c) A = {C | A ⊆ C.1} := rfl
  rw [around, closure_eq h]
  ext x
  exact ⟨fun hx C hC => hx ⟨C, hC.1⟩ hC.2, fun hx C hC => hx C.1 ⟨C.2, hC⟩⟩

section Lattice
variable {L : Type*} [CompleteLattice L]

/-- The relation `≤` on `L`. -/
def le (x y : L) : Prop := x ≤ y

/-- Step 4. `ρ(A)` is the set of all `y ≥ sup A`, and `λ` sends it to `{x | x ≤ sup A}`. -/
theorem below_sup (A : Set L) : rows le (cols le A) = {x | x ≤ sSup A} := by
  have upper : cols le A = {y | sSup A ≤ y} := by
    ext y
    exact sSup_le_iff.symm
  rw [upper]
  ext x
  exact ⟨fun hx => hx (sSup A) (le_refl (sSup A)), fun hx _ hy => le_trans hx hy⟩

/-- Step 4. The supremum of `{x | x ≤ u}` is `u`. -/
theorem sup_below (u : L) : sSup {x | x ≤ u} = u :=
  le_antisymm (sSup_le fun _ h => h) (le_sSup (le_refl u))

/-- Step 4. The sets `{x | x ≤ u}` are closed. -/
theorem below_closed (u : L) : rows le (cols le {x : L | x ≤ u}) = {x | x ≤ u} := by
  rw [below_sup, sup_below]

/-- Step 4. `u ≤ v` holds exactly if the one set is contained in the other. -/
theorem below_subset (u v : L) : {x | x ≤ u} ⊆ {x | x ≤ v} ↔ u ≤ v :=
  ⟨fun h => h (le_refl u), fun h _ hx => le_trans hx h⟩

/-- Step 4. The order isomorphism from `L` to the closed sets. -/
noncomputable def iso : L ≃o {A : Set L // rows le (cols le A) = A} where
  toEquiv := Equiv.ofBijective (fun u => ⟨{x | x ≤ u}, below_closed u⟩)
    ⟨fun u v h => by
      have eq : {x | x ≤ u} = {x | x ≤ v} := congrArg Subtype.val h
      exact le_antisymm ((below_subset u v).1 eq.subset) ((below_subset v u).1 eq.symm.subset),
    fun A => ⟨sSup A.1, Subtype.ext ((below_sup A.1).symm.trans A.2)⟩⟩
  map_rel_iff' := fun {u v} => below_subset u v

end Lattice

/-- `alg.closure.from-relation.proof`: (a) for a Galois connection `(f,g)` between power sets the
relation `y ∈ f({x})` is the only one with `f = ρ` and `g = λ`; (b) a closure operator `c` is `λρ`
for the relation `x ∈ C`; (c) for `≤` on a complete lattice the closed sets are the sets
`{x | x ≤ u}`, and `u ↦ {x | x ≤ u}` is an order isomorphism onto the closed sets. -/
theorem from_relation :
    (∀ (X Y : Type*) (f : Set X → Set Y) (g : Set Y → Set X), (∀ A B, B ⊆ f A ↔ A ⊆ g B) →
      (∃! R : X → Y → Prop, f = cols R ∧ g = rows R) ∧
      f = cols (fun x y => y ∈ f {x}) ∧ g = rows (fun x y => y ∈ f {x})) ∧
    (∀ (X : Type*) (c : Set X → Set X), IsClosure c →
      ∀ A, rows (fun x (C : {C // c C = C}) => x ∈ C.1)
        (cols (fun x (C : {C // c C = C}) => x ∈ C.1) A) = c A) ∧
    ∀ (L : Type*) [CompleteLattice L],
      (∀ A : Set L, rows (· ≤ ·) (cols (· ≤ ·) A) = A ↔ ∃ u : L, A = {x | x ≤ u}) ∧
      ∃ e : L ≃o {A : Set L // rows (· ≤ ·) (cols (· ≤ ·) A) = A}, ∀ u, (e u).1 = {x | x ≤ u} := by
  refine ⟨fun X Y f g h => ⟨⟨rel f, ⟨left h, right h⟩, fun R hR => determined hR.1⟩,
    left h, right h⟩, fun X c h A => from_closure h A, fun L _ => ⟨fun A => ⟨fun h => ?_, ?_⟩,
    iso, fun _ => rfl⟩⟩
  · exact ⟨sSup A, h.symm.trans (below_sup A)⟩
  · rintro ⟨u, rfl⟩
    exact below_closed u

end Arche.Lessons.First.W2Closure.Relation
