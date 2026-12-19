import Arche.Lessons.Category.FamilyProducts
import Arche.Lessons.Category.PairingSchemes
import Arche.Lessons.Category.TerminalFactors
import Mathlib.SetTheory.ZFC.Basic

/-!
Certificates for finite products and coproducts (issue 496). In Lean, `f ≫ g` is the prose `g ∘ f`.
A product of a family is `Universal.FamilyProduct`. A family `X₁, …, Xₙ` is indexed by `Fin n`.
Mathlib's finite products, its associator and its duality for limits are not used.
-/

set_option autoImplicit false

namespace Arche.Lessons.Category.FiniteProducts

open CategoryTheory Arche.PairCodes Arche.Lessons.Category.Universal IsomorphismRules ProductArrows
  TerminalObjects

universe v u w t

section General

variable {C : Type u} [Category.{v} C]

/-! ### One more factor -/

/-- The family `X` enlarged by `Y`, which has the index `none`. -/
def enlarge {J : Type w} (X : J → C) (Y : C) : Option J → C
  | some j => X j
  | none => Y

/-- The composites `pⱼ ∘ r` and the projection `s`. -/
def legs {J : Type w} {X : J → C} {Y P Q : C} (p : ∀ j, P ⟶ X j) (r : Q ⟶ P) (s : Q ⟶ Y) :
    ∀ i, Q ⟶ enlarge X Y i
  | some j => r ≫ p j
  | none => s

/-- cat.families.one-more-factor.proof. The collection of indices has any size. -/
theorem oneMoreFactor {J : Type w} {X : J → C} {Y P Q : C} {p : ∀ j, P ⟶ X j} {r : Q ⟶ P}
    {s : Q ⟶ Y} (hP : FamilyProduct p) (hQ : Product r s) : FamilyProduct (legs p r s) := by
  intro S a
  -- Step 1. Pair into P, then into Q.
  obtain ⟨z, hz, onlyP⟩ := hP S (fun j => a (some j))
  obtain ⟨v, ⟨hr, hs⟩, onlyQ⟩ := hQ S z (a none)
  refine ⟨v, ?_, fun y hy => ?_⟩
  · rintro (_ | j)
    · exact hs
    · have both : v ≫ r ≫ p j = z ≫ p j := by rw [← Category.assoc, hr]
      exact both.trans (hz j)
  · -- Step 2. The composite with r is fixed by P, and then the arrow by Q.
    have inner : y ≫ r = z := onlyP _ fun j => (Category.assoc _ _ _).trans (hy (some j))
    exact onlyQ y ⟨inner, hy none⟩

/-- cat.families.one-more-factor.proof, the case of no index. -/
theorem noOtherFactor {X : PEmpty.{w+1} → C} {Y P Q : C} {p : ∀ j, P ⟶ X j} {r : Q ⟶ P}
    {s : Q ⟶ Y} (hP : FamilyProduct p) (hQ : Product r s) :
    Terminal P ∧ FamilyProduct (I := PUnit.{w+1}) (X := fun _ => Y) (fun _ => s) := by
  refine ⟨(FamilyProducts.noIndex X p).mp hP, fun S a => ?_⟩
  obtain ⟨z, hz, only⟩ := oneMoreFactor hP hQ S (fun | some j => j.elim | none => a .unit)
  exact ⟨z, fun _ => hz none, fun y hy => only y fun | some j => j.elim | none => hy .unit⟩

/-! ### Regrouping three factors -/

/-- `P` with three arrows is a product of three objects: the family product over three indices,
written out. -/
def Triple {X₁ X₂ X₃ P : C} (p₁ : P ⟶ X₁) (p₂ : P ⟶ X₂) (p₃ : P ⟶ X₃) : Prop :=
  FamilyProduct (X := ![X₁, X₂, X₃])
    (fun i : Fin 3 => match i with | 0 => p₁ | 1 => p₂ | 2 => p₃)

theorem triple_iff {X₁ X₂ X₃ P : C} (p₁ : P ⟶ X₁) (p₂ : P ⟶ X₂) (p₃ : P ⟶ X₃) :
    Triple p₁ p₂ p₃ ↔ ∀ (S : C) (a₁ : S ⟶ X₁) (a₂ : S ⟶ X₂) (a₃ : S ⟶ X₃),
      ∃! u : S ⟶ P, u ≫ p₁ = a₁ ∧ u ≫ p₂ = a₂ ∧ u ≫ p₃ = a₃ := by
  constructor
  · intro h S a₁ a₂ a₃
    obtain ⟨u, hu, only⟩ := h S (fun i => match i with | 0 => a₁ | 1 => a₂ | 2 => a₃)
    exact ⟨u, ⟨hu 0, hu 1, hu 2⟩, fun z hz => only z fun i => match i with
      | 0 => hz.1 | 1 => hz.2.1 | 2 => hz.2.2⟩
  · intro h S a
    obtain ⟨u, hu, only⟩ := h S (a 0) (a 1) (a 2)
    exact ⟨u, fun i => match i with | 0 => hu.1 | 1 => hu.2.1 | 2 => hu.2.2,
      fun z hz => only z ⟨hz 0, hz 1, hz 2⟩⟩

/-- cat.families.one-more-factor, for two objects and a third. -/
theorem addThird {X₁ X₂ Y P Q : C} {p₁ : P ⟶ X₁} {p₂ : P ⟶ X₂} {r : Q ⟶ P} {s : Q ⟶ Y}
    (hP : Product p₁ p₂) (hQ : Product r s) (S : C) (a₁ : S ⟶ X₁) (a₂ : S ⟶ X₂) (b : S ⟶ Y) :
    ∃! u : S ⟶ Q, u ≫ r ≫ p₁ = a₁ ∧ u ≫ r ≫ p₂ = a₂ ∧ u ≫ s = b := by
  obtain ⟨u, hu, only⟩ := oneMoreFactor ((FamilyProducts.twoIndices p₁ p₂).mpr hP) hQ S
    (fun | some true => a₁ | some false => a₂ | none => b)
  exact ⟨u, ⟨hu (some true), hu (some false), hu none⟩, fun z hz => only z fun
    | some true => hz.1 | some false => hz.2.1 | none => hz.2.2⟩

/-- The definition of a product asks the same of both projections. -/
theorem mirror {X Y P : C} {p : P ⟶ X} {q : P ⟶ Y} (h : Product p q) : Product q p :=
  fun S a b => (h S b a).imp fun _ hu => ⟨hu.1.symm, fun z hz => hu.2 z hz.symm⟩

section Regroup

variable {X₁ X₂ X₃ P Q P' Q' : C} {p₁ : P ⟶ X₁} {p₂ : P ⟶ X₂} {r : Q ⟶ P} {s : Q ⟶ X₃}
  {p₂' : P' ⟶ X₂} {p₃' : P' ⟶ X₃} {r' : Q' ⟶ X₁} {s' : Q' ⟶ P'}

/-- cat.families.regroup.proof. -/
theorem regroup (hP : Product p₁ p₂) (hQ : Product r s) (hP' : Product p₂' p₃')
    (hQ' : Product r' s') :
    Triple (r ≫ p₁) (r ≫ p₂) s ∧ Triple r' (s' ≫ p₂') (s' ≫ p₃') ∧
    ∃! f : Q ≅ Q', (f.hom ≫ r' = r ≫ p₁ ∧ f.hom ≫ s' ≫ p₂' = r ≫ p₂ ∧ f.hom ≫ s' ≫ p₃' = s) ∧
      f.hom = pairing hQ' (r ≫ p₁) (pairing hP' (r ≫ p₂) s) := by
  -- Step 1. The left bracketing.
  have left : Triple (r ≫ p₁) (r ≫ p₂) s := (triple_iff _ _ _).mpr (addThird hP hQ)
  -- Step 2. The right bracketing, with X₁ as the further factor.
  have right : Triple r' (s' ≫ p₂') (s' ≫ p₃') := by
    refine (triple_iff _ _ _).mpr fun S a₁ a₂ a₃ => ?_
    obtain ⟨u, hu, only⟩ := addThird hP' (mirror hQ') S a₂ a₃ a₁
    exact ⟨u, ⟨hu.2.2, hu.1, hu.2.1⟩, fun z hz => only z ⟨hz.2.1, hz.2.2, hz.1⟩⟩
  -- Step 3. Compare two products of one family.
  obtain ⟨f, hf, only⟩ := FamilyProducts.comparison left right
  have h₁ : f.hom ≫ r' = r ≫ p₁ := hf 0
  have h₂ : f.hom ≫ s' ≫ p₂' = r ≫ p₂ := hf 1
  have h₃ : f.hom ≫ s' ≫ p₃' = s := hf 2
  -- Step 4. Read off the components.
  have inner : f.hom ≫ s' = pairing hP' (r ≫ p₂) s :=
    recognise hP' ((Category.assoc _ _ _).trans h₂) ((Category.assoc _ _ _).trans h₃)
  refine ⟨left, right, f, ⟨⟨h₁, h₂, h₃⟩, recognise hQ' h₁ inner⟩, fun g hg => only g fun i => ?_⟩
  match i with
  | 0 => exact hg.1.1
  | 1 => exact hg.1.2.1
  | 2 => exact hg.1.2.2

/-- cat.families.regroup, clause 3. The isomorphism is the only one that commutes with the three
projections. -/
theorem regroupOnly (hP : Product p₁ p₂) (hQ : Product r s) (hP' : Product p₂' p₃')
    (hQ' : Product r' s') :
    ∃! f : Q ≅ Q', f.hom ≫ r' = r ≫ p₁ ∧ f.hom ≫ s' ≫ p₂' = r ≫ p₂ ∧ f.hom ≫ s' ≫ p₃' = s := by
  obtain ⟨left, right, f, hf, _⟩ := regroup hP hQ hP' hQ'
  refine ⟨f, hf.1, fun g hg => ?_⟩
  apply (FamilyProducts.comparison left right).unique
  · exact fun i => match i with | 0 => hg.1 | 1 => hg.2.1 | 2 => hg.2.2
  · exact fun i => match i with | 0 => hf.1.1 | 1 => hf.1.2.1 | 2 => hf.1.2.2

end Regroup

/-- cat.families.regroup, the formula in sets. -/
theorem setRegroup {X₁ X₂ X₃ : Type u} (x₁ : X₁) (x₂ : X₂) (x₃ : X₃) :
    pairing (setBinary X₁ (X₂ × X₃))
      ((↾Prod.fst : ((X₁ × X₂) × X₃ : Type u) ⟶ (X₁ × X₂ : Type u)) ≫ ↾Prod.fst)
      (pairing (setBinary X₂ X₃)
        ((↾Prod.fst : ((X₁ × X₂) × X₃ : Type u) ⟶ (X₁ × X₂ : Type u)) ≫ ↾Prod.snd)
        (↾Prod.snd)) ((x₁, x₂), x₃) = (x₁, (x₂, x₃)) := by
  rw [setPairing, setPairing]
  rfl

/-! ### Two products of three factors, without the number three -/

/-- x.cat.families.three-factors.solution. The index type plays no part. -/
theorem anyFactors {J : Type w} {X : J → C} {O O' : C} {π : ∀ j, O ⟶ X j} {π' : ∀ j, O' ⟶ X j}
    (hO : FamilyProduct π) (hO' : FamilyProduct π') :
    ∃ f : O ≅ O', (∀ j, f.hom ≫ π' j = π j) ∧
      ∀ k : O ⟶ O', (∀ j, k ≫ π' j = π j) → k = f.hom := by
  -- Two arrows.
  obtain ⟨f, hf, only⟩ := hO' O π
  obtain ⟨g, hg, _⟩ := hO O' π'
  -- The round trips.
  have home : f ≫ g = 𝟙 O := (hO O π).unique
    (fun j => by rw [Category.assoc, hg, hf]) (fun j => Category.id_comp _)
  have home' : g ≫ f = 𝟙 O' := (hO' O' π').unique
    (fun j => by rw [Category.assoc, hf, hg]) (fun j => Category.id_comp _)
  -- There is not even another arrow.
  exact ⟨⟨f, g, home, home'⟩, hf, only⟩

/-- x.cat.families.three-factors.solution, for three factors. -/
theorem threeFactors {X₁ X₂ X₃ O O' : C} {π₁ : O ⟶ X₁} {π₂ : O ⟶ X₂} {π₃ : O ⟶ X₃}
    {π₁' : O' ⟶ X₁} {π₂' : O' ⟶ X₂} {π₃' : O' ⟶ X₃} (hO : Triple π₁ π₂ π₃)
    (hO' : Triple π₁' π₂' π₃') :
    ∃! f : O ≅ O', f.hom ≫ π₁' = π₁ ∧ f.hom ≫ π₂' = π₂ ∧ f.hom ≫ π₃' = π₃ := by
  obtain ⟨f, hf, only⟩ := anyFactors hO hO'
  exact ⟨f, ⟨hf 0, hf 1, hf 2⟩, fun g hg => Iso.ext (only g.hom fun i => match i with
    | 0 => hg.1 | 1 => hg.2.1 | 2 => hg.2.2)⟩

end General

/-! ### All finite products -/

section Finite

/-- cat.families.finite, the first condition. -/
def HasBinaryProducts (C : Type u) [Category.{v} C] : Prop :=
  ∀ X Y : C, ∃ (P : C) (p : P ⟶ X) (q : P ⟶ Y), Product p q

/-- cat.families.finite, the second condition. The case `n = 0` counts. -/
def HasFiniteProducts (C : Type u) [Category.{v} C] : Prop :=
  ∀ (n : ℕ) (X : Fin n → C), ∃ (P : C) (p : ∀ j, P ⟶ X j), FamilyProduct p

/-- One chosen product for each pair of objects. -/
structure Choice (C : Type u) [Category.{v} C] where
  prod : C → C → C
  fst : ∀ X Y, prod X Y ⟶ X
  snd : ∀ X Y, prod X Y ⟶ Y
  isProduct : ∀ X Y, Product (fst X Y) (snd X Y)

variable {C : Type u} [Category.{v} C]

/-- The object `(⋯((X₁ × X₂) × X₃)⋯) × Xₙ`, for `n ≥ 1`. -/
def Choice.bracket (c : Choice C) : ∀ n : ℕ, (Fin (n + 1) → C) → C
  | 0, X => X 0
  | n + 1, X => c.prod (c.bracket n fun j => X j.castSucc) (X (Fin.last (n + 1)))

/-- Its projections, composites of the given ones. -/
def Choice.proj (c : Choice C) : ∀ (n : ℕ) (X : Fin (n + 1) → C) (j : Fin (n + 1)),
    c.bracket n X ⟶ X j
  | 0, X, j => eqToHom (congrArg X (Subsingleton.elim (α := Fin 1) 0 j))
  | n + 1, X, j => Fin.lastCases (motive := fun j => c.bracket (n + 1) X ⟶ X j) (c.snd _ _)
      (fun j => c.fst _ _ ≫ c.proj n (fun j => X j.castSucc) j) j

/-- cat.families.finite-products.proof, step 1. The only projection is the identity. -/
theorem oneFactor (X : Fin 1 → C) (p : ∀ j, X 0 ⟶ X j) (h : p 0 = 𝟙 (X 0)) :
    FamilyProduct p := by
  intro S a
  have only (z : S ⟶ X 0) : z ≫ p 0 = z := by rw [h, Category.comp_id]
  refine ⟨a 0, fun j => ?_, fun z hz => (only z).symm.trans (hz 0)⟩
  obtain rfl : j = 0 := Subsingleton.elim _ _
  exact only (a 0)

/-- cat.families.finite-products.proof, step 2. Induction, one factor at a time. -/
theorem bracketProduct (c : Choice C) :
    ∀ (n : ℕ) (X : Fin (n + 1) → C), FamilyProduct (c.proj n X) := by
  intro n
  induction n with
  | zero => exact fun X => oneFactor X (c.proj 0 X) rfl
  | succ n ih =>
    intro X S a
    have step := oneMoreFactor (ih fun j => X j.castSucc)
      (c.isProduct (c.bracket n fun j => X j.castSucc) (X (Fin.last (n + 1))))
    obtain ⟨z, hz, only⟩ := step S (fun | some j => a j.castSucc | none => a (Fin.last (n + 1)))
    have last : c.proj (n + 1) X (Fin.last (n + 1)) = c.snd _ _ := by
      simp only [Choice.proj]
      exact Fin.lastCases_last ..
    have old (j : Fin (n + 1)) : c.proj (n + 1) X j.castSucc =
        c.fst _ _ ≫ c.proj n (fun j => X j.castSucc) j := by
      simp only [Choice.proj]
      exact Fin.lastCases_castSucc ..
    refine ⟨z, fun j => ?_, fun y hy => only y ?_⟩
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · rw [last]
        exact hz none
      · rw [old]
        exact hz (some j)
    · rintro (_ | j)
      · exact (congrArg (y ≫ ·) last).symm.trans (hy (Fin.last (n + 1)))
      · exact (congrArg (y ≫ ·) (old j)).symm.trans (hy j.castSucc)

/-- cat.products.empty-terminal, for the family indexed by `Fin 0`. -/
theorem noFactor (X : Fin 0 → C) {P : C} (p : ∀ j, P ⟶ X j) : FamilyProduct p ↔ Terminal P := by
  constructor
  · intro h S
    obtain ⟨f, _, only⟩ := h S (fun j => j.elim0)
    exact ⟨f, fun g => only g fun j => j.elim0⟩
  · intro h S a
    obtain ⟨f, only⟩ := h S
    exact ⟨f, fun j => j.elim0, fun g _ => only g⟩

/-- cat.families.finite-products.proof, all clauses. -/
theorem finiteProducts :
    (∀ X : C, FamilyProduct (I := PUnit.{w+1}) (X := fun _ => X) (fun _ => 𝟙 X)) ∧
    (∀ c : Choice C, (∀ (n : ℕ) (X : Fin (n + 1) → C), FamilyProduct (c.proj n X)) ∧
      ∀ X : Fin 3 → C, c.bracket 2 X = c.prod (c.prod (X 0) (X 1)) (X 2)) ∧
    (HasBinaryProducts C → ∀ (n : ℕ), 1 ≤ n → ∀ X : Fin n → C,
      ∃ (P : C) (p : ∀ j, P ⟶ X j), FamilyProduct p) ∧
    (HasFiniteProducts C ↔ (∃ T : C, Terminal T) ∧ HasBinaryProducts C) := by
  -- Step 2, when only existence is given.
  have some : HasBinaryProducts C → ∀ (n : ℕ), 1 ≤ n → ∀ X : Fin n → C,
      ∃ (P : C) (p : ∀ j, P ⟶ X j), FamilyProduct p := by
    intro h n hn X
    choose prod fst snd isProduct using h
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact ⟨_, _, bracketProduct ⟨prod, fst, snd, isProduct⟩ m X⟩
  refine ⟨FamilyProducts.oneIndex, fun c => ⟨bracketProduct c, fun _ => rfl⟩, some, fun h => ?_,
    fun ⟨⟨T, hT⟩, h⟩ n X => ?_⟩
  · -- Step 3. The cases n = 0 and n = 2.
    constructor
    · obtain ⟨P, p, hp⟩ := h 0 Fin.elim0
      exact ⟨P, (noFactor _ p).mp hp⟩
    · intro X Y
      obtain ⟨P, p, hp⟩ := h 2 ![X, Y]
      refine ⟨P, p 0, p 1, fun S a b => ?_⟩
      obtain ⟨z, hz, only⟩ := hp S (fun j => match j with | 0 => a | 1 => b)
      exact ⟨z, ⟨hz 0, hz 1⟩, fun y hy => only y fun j => match j with | 0 => hy.1 | 1 => hy.2⟩
  · -- Step 4. The terminal object for n = 0, and step 2 for n ≥ 1.
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨T, fun j => j.elim0, (noFactor X _).mpr hT⟩
    · exact some h n hn X

end Finite

/-! ### Orders -/

/-- A product of two elements of a preorder is a greatest lower bound. -/
theorem order_product {P : Type u} [Preorder P] {x y m : P} (p : m ⟶ x) (q : m ⟶ y) :
    Product p q ↔ ∀ s, s ≤ x → s ≤ y → s ≤ m :=
  ⟨fun h s hx hy => leOfHom (h s (homOfLE hx) (homOfLE hy)).choose,
    fun h s a b => ⟨homOfLE (h s (leOfHom a) (leOfHom b)),
      ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩, fun _ _ => Subsingleton.elim _ _⟩⟩

/-- A coproduct of two elements of a preorder is a least upper bound. -/
theorem order_coproduct {P : Type u} [Preorder P] {x y m : P} (i : x ⟶ m) (j : y ⟶ m) :
    Coproduct i j ↔ ∀ s, x ≤ s → y ≤ s → m ≤ s :=
  ⟨fun h s hx hy => leOfHom (h s (homOfLE hx) (homOfLE hy)).choose,
    fun h s a b => ⟨homOfLE (h s (leOfHom a) (leOfHom b)),
      ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩, fun _ _ => Subsingleton.elim _ _⟩⟩

/-- cat.families.finite, the example. The smaller number is a product, and there is no terminal
object, so not all finite products exist. -/
theorem naturalNumbers :
    (∀ m n : ℕ, Product (homOfLE (min_le_left m n)) (homOfLE (min_le_right m n))) ∧
    HasBinaryProducts ℕ ∧ (¬ ∃ T : ℕ, Terminal T) ∧ ¬ HasFiniteProducts ℕ := by
  have smaller (m n : ℕ) :
      Product (homOfLE (min_le_left m n)) (homOfLE (min_le_right m n)) :=
    (order_product _ _).mpr fun _ => le_min
  have top : ¬ ∃ T : ℕ, Terminal T := fun ⟨T, h⟩ => familiarOrders.2.1 T h
  exact ⟨smaller, fun m n => ⟨_, _, _, smaller m n⟩, top, 
    fun h => top (finiteProducts.{0, 0, 0}.2.2.2.mp h).1⟩

/-! ### Coproducts, by duality -/

section Dual

variable {C : Type u} [Category.{v} C]

def HasBinaryCoproducts (C : Type u) [Category.{v} C] : Prop :=
  ∀ X Y : C, ∃ (P : C) (i : X ⟶ P) (j : Y ⟶ P), Coproduct i j

def HasFiniteCoproducts (C : Type u) [Category.{v} C] : Prop :=
  ∀ (n : ℕ) (X : Fin n → C), ∃ (P : C) (i : ∀ j, X j ⟶ P), FamilyCoproduct i

/-- cat.families.finite-coproducts.proof-by-duality, step 1, the first line of the table. -/
theorem dictionary {J : Type w} {X : J → C} {P : C} (i : ∀ j, X j ⟶ P) :
    FamilyCoproduct i ↔
      FamilyProduct (C := Cᵒᵖ) (X := fun j => .op (X j)) (fun j => (i j).op) := by
  constructor
  · rintro h ⟨S⟩ a
    obtain ⟨z, hz, only⟩ := h S (fun j => (a j).unop)
    exact ⟨z.op, fun j => Quiver.Hom.unop_inj (hz j),
      fun y hy => Quiver.Hom.unop_inj (only y.unop fun j => Quiver.Hom.op_inj (hy j))⟩
  · intro h S a
    obtain ⟨z, hz, only⟩ := h (.op S) (fun j => (a j).op)
    exact ⟨z.unop, fun j => Quiver.Hom.op_inj (hz j),
      fun y hy => Quiver.Hom.op_inj (only y.op fun j => Quiver.Hom.unop_inj (hy j))⟩

/-- cat.families.coproduct. Two indices, no index, the opposite category, and the example. -/
theorem coproductCases :
    (∀ {J : Type w} {X : J → C} {P : C} (i : ∀ j, X j ⟶ P), FamilyCoproduct i ↔
      FamilyProduct (C := Cᵒᵖ) (X := fun j => .op (X j)) (fun j => (i j).op)) ∧
    (∀ {A B P : C} (i₁ : A ⟶ P) (i₂ : B ⟶ P), FamilyCoproduct (I := Bool)
      (X := fun j => cond j A B) (fun j => match j with | true => i₁ | false => i₂) ↔
        Coproduct i₁ i₂) ∧
    (∀ {I : C} (X : PEmpty.{w+1} → C) (i : ∀ j, X j ⟶ I), FamilyCoproduct i ↔ Initial I) ∧
    (∀ m n : ℕ, Coproduct (homOfLE (le_max_left m n)) (homOfLE (le_max_right m n))) ∧
    Initial (0 : ℕ) := by
  refine ⟨dictionary, fun {A B P} i₁ i₂ => ⟨fun h S a b => ?_, fun h S a => ?_⟩,
    fun {I} X i => ⟨fun h S => ?_, fun h S a => ?_⟩,
    fun m n => (order_coproduct _ _).mpr fun _ => max_le, (familiarOrders.1 0).mpr rfl⟩
  · obtain ⟨z, hz, only⟩ := h S (fun j => match j with | true => a | false => b)
    exact ⟨z, ⟨hz true, hz false⟩, fun y hy => only y fun j => match j with
      | true => hy.1 | false => hy.2⟩
  · obtain ⟨z, hz, only⟩ := h S (a true) (a false)
    exact ⟨z, fun j => match j with | true => hz.1 | false => hz.2,
      fun y hy => only y ⟨hy true, hy false⟩⟩
  · obtain ⟨f, _, only⟩ := h S (fun j => j.elim)
    exact ⟨f, fun g => only g fun j => j.elim⟩
  · obtain ⟨f, only⟩ := h S
    exact ⟨f, fun j => j.elim, fun g _ => only g⟩

/-- `P` with three arrows is a coproduct of three objects. -/
def CoTriple {X₁ X₂ X₃ P : C} (i₁ : X₁ ⟶ P) (i₂ : X₂ ⟶ P) (i₃ : X₃ ⟶ P) : Prop :=
  ∀ (S : C) (a₁ : X₁ ⟶ S) (a₂ : X₂ ⟶ S) (a₃ : X₃ ⟶ S),
    ∃! u : P ⟶ S, i₁ ≫ u = a₁ ∧ i₂ ≫ u = a₂ ∧ i₃ ≫ u = a₃

theorem tripleDictionary {X₁ X₂ X₃ P : C} (i₁ : X₁ ⟶ P) (i₂ : X₂ ⟶ P) (i₃ : X₃ ⟶ P)
    (h : Triple i₁.op i₂.op i₃.op) : CoTriple i₁ i₂ i₃ := by
  intro S a₁ a₂ a₃
  obtain ⟨z, ⟨h₁, h₂, h₃⟩, only⟩ := (triple_iff _ _ _).mp h (.op S) a₁.op a₂.op a₃.op
  exact ⟨z.unop, ⟨Quiver.Hom.op_inj h₁, Quiver.Hom.op_inj h₂, Quiver.Hom.op_inj h₃⟩,
    fun y hy => Quiver.Hom.op_inj (only y.op ⟨Quiver.Hom.unop_inj hy.1,
      Quiver.Hom.unop_inj hy.2.1, Quiver.Hom.unop_inj hy.2.2⟩)⟩

/-- cat.families.finite-coproducts.proof-by-duality, step 2. The comparison in `Cᵒᵖ` goes from `Q`
to `P`. -/
theorem coproductUnique {J : Type w} {X : J → C} {P Q : C} {i : ∀ j, X j ⟶ P} {k : ∀ j, X j ⟶ Q}
    (hP : FamilyCoproduct i) (hQ : FamilyCoproduct k) :
    ∃! f : P ≅ Q, ∀ j, i j ≫ f.hom = k j := by
  obtain ⟨f, hf, only⟩ :=
    FamilyProducts.comparison ((dictionary k).mp hQ) ((dictionary i).mp hP)
  refine ⟨f.unop, fun j => Quiver.Hom.op_inj (hf j), fun g hg => ?_⟩
  have same : g.op = f := only g.op fun j => Quiver.Hom.unop_inj (hg j)
  rw [← same]
  rfl

/-- cat.families.finite-coproducts.proof-by-duality, step 3. -/
theorem coproductRegroup {X₁ X₂ X₃ P Q P' Q' : C} {i₁ : X₁ ⟶ P} {i₂ : X₂ ⟶ P} {r : P ⟶ Q}
    {s : X₃ ⟶ Q} {i₂' : X₂ ⟶ P'} {i₃' : X₃ ⟶ P'} {r' : X₁ ⟶ Q'} {s' : P' ⟶ Q'}
    (hP : Coproduct i₁ i₂) (hQ : Coproduct r s) (hP' : Coproduct i₂' i₃') (hQ' : Coproduct r' s') :
    CoTriple (i₁ ≫ r) (i₂ ≫ r) s ∧ CoTriple r' (i₂' ≫ s') (i₃' ≫ s') ∧
    ∃! f : Q ≅ Q', (i₁ ≫ r) ≫ f.hom = r' ∧ (i₂ ≫ r) ≫ f.hom = i₂' ≫ s' ∧
      s ≫ f.hom = i₃' ≫ s' := by
  have op {X Y P : C} {i : X ⟶ P} {j : Y ⟶ P} := (FormalDuality.coproductIsCoProduct i j).mp
  obtain ⟨left, right, _⟩ := regroup (op hP) (op hQ) (op hP') (op hQ')
  have one : CoTriple (i₁ ≫ r) (i₂ ≫ r) s := tripleDictionary _ _ _ left
  have two : CoTriple r' (i₂' ≫ s') (i₃' ≫ s') := tripleDictionary _ _ _ right
  refine ⟨one, two, ?_⟩
  -- The isomorphism comes from step 2.
  obtain ⟨f, hf, only⟩ := coproductUnique (J := Fin 3) (X := ![X₁, X₂, X₃])
    (i := fun i => match i with | 0 => i₁ ≫ r | 1 => i₂ ≫ r | 2 => s)
    (k := fun i => match i with | 0 => r' | 1 => i₂' ≫ s' | 2 => i₃' ≫ s')
    (fun S a => by
      obtain ⟨z, hz, only⟩ := one S (a 0) (a 1) (a 2)
      exact ⟨z, fun i => match i with | 0 => hz.1 | 1 => hz.2.1 | 2 => hz.2.2,
        fun y hy => only y ⟨hy 0, hy 1, hy 2⟩⟩)
    (fun S a => by
      obtain ⟨z, hz, only⟩ := two S (a 0) (a 1) (a 2)
      exact ⟨z, fun i => match i with | 0 => hz.1 | 1 => hz.2.1 | 2 => hz.2.2,
        fun y hy => only y ⟨hy 0, hy 1, hy 2⟩⟩)
  exact ⟨f, ⟨hf 0, hf 1, hf 2⟩, fun g hg => only g fun i => match i with
    | 0 => hg.1 | 1 => hg.2.1 | 2 => hg.2.2⟩

/-- All finite coproducts of `C` are all finite products of `Cᵒᵖ`. -/
theorem finiteDictionary : HasFiniteCoproducts C ↔ HasFiniteProducts Cᵒᵖ := by
  constructor
  · intro h n X
    obtain ⟨P, i, hi⟩ := h n (fun j => (X j).unop)
    exact ⟨.op P, fun j => (i j).op, (dictionary i).mp hi⟩
  · intro h n X
    obtain ⟨P, p, hp⟩ := h n (fun j => .op (X j))
    exact ⟨P.unop, fun j => (p j).unop, (dictionary fun j => (p j).unop).mpr hp⟩

theorem binaryDictionary : HasBinaryCoproducts C ↔ HasBinaryProducts Cᵒᵖ := by
  constructor
  · intro h X Y
    obtain ⟨P, i, j, hP⟩ := h X.unop Y.unop
    exact ⟨.op P, i.op, j.op, (FormalDuality.coproductIsCoProduct i j).mp hP⟩
  · intro h X Y
    obtain ⟨P, p, q, hP⟩ := h (.op X) (.op Y)
    exact ⟨P.unop, p.unop, q.unop, (FormalDuality.coproductIsCoProduct p.unop q.unop).mpr hP⟩

/-- The second line of the table. -/
theorem endDictionary : (∃ I : C, Initial I) ↔ ∃ T : Cᵒᵖ, Terminal T :=
  ⟨fun ⟨I, h⟩ => ⟨.op I, (FormalDuality.endNotions I).1.mp h⟩,
    fun ⟨T, h⟩ => ⟨T.unop, (FormalDuality.endNotions T.unop).1.mpr h⟩⟩

/-- cat.families.finite-coproducts.proof-by-duality, all clauses. -/
theorem finiteCoproducts :
    (∀ {J : Type w} {X : J → C} {P Q : C} {i : ∀ j, X j ⟶ P} {k : ∀ j, X j ⟶ Q},
      FamilyCoproduct i → FamilyCoproduct k → ∃! f : P ≅ Q, ∀ j, i j ≫ f.hom = k j) ∧
    (∀ {X₁ X₂ X₃ P Q P' Q' : C} {i₁ : X₁ ⟶ P} {i₂ : X₂ ⟶ P} {r : P ⟶ Q} {s : X₃ ⟶ Q}
      {i₂' : X₂ ⟶ P'} {i₃' : X₃ ⟶ P'} {r' : X₁ ⟶ Q'} {s' : P' ⟶ Q'},
      Coproduct i₁ i₂ → Coproduct r s → Coproduct i₂' i₃' → Coproduct r' s' →
      CoTriple (i₁ ≫ r) (i₂ ≫ r) s ∧ CoTriple r' (i₂' ≫ s') (i₃' ≫ s') ∧
      ∃! f : Q ≅ Q', (i₁ ≫ r) ≫ f.hom = r' ∧ (i₂ ≫ r) ≫ f.hom = i₂' ≫ s' ∧
        s ≫ f.hom = i₃' ≫ s') ∧
    (∀ X : C, FamilyCoproduct (I := PUnit.{w+1}) (X := fun _ => X) (fun _ => 𝟙 X)) ∧
    (HasFiniteCoproducts C ↔ (∃ I : C, Initial I) ∧ HasBinaryCoproducts C) := by
  refine ⟨coproductUnique, coproductRegroup, fun X => ?_, ?_⟩
  · -- Step 4. The identity of X is the identity of X in the opposite category.
    exact (dictionary _).mpr (finiteProducts.1 (Opposite.op X))
  · rw [finiteDictionary, endDictionary, binaryDictionary]
    exact finiteProducts.{v, u, w}.2.2.2

end Dual

/-- x.cat.families.dualize.solution. Parts (a) and (b) are `finiteCoproducts`, read off from the
opposite category. Part (c) is the order of the natural numbers. -/
theorem dualizeSolution :
    (∀ m n s : ℕ, max m n ≤ s ↔ m ≤ s ∧ n ≤ s) ∧
    (∀ m n : ℕ, Coproduct (homOfLE (le_max_left m n)) (homOfLE (le_max_right m n))) ∧
    Initial (0 : ℕ) ∧ HasFiniteCoproducts ℕ ∧ (¬ ∃ T : ℕ, Terminal T) ∧ ¬ HasFiniteProducts ℕ ∧
    HasFiniteProducts ℕᵒᵖ := by
  have larger (m n : ℕ) :
      Coproduct (homOfLE (le_max_left m n)) (homOfLE (le_max_right m n)) :=
    (order_coproduct _ _).mpr fun _ => max_le
  have zero : Initial (0 : ℕ) := (familiarOrders.1 0).mpr rfl
  have all : HasFiniteCoproducts ℕ :=
    finiteCoproducts.{0, 0, 0}.2.2.2.mpr ⟨⟨0, zero⟩, fun m n => ⟨_, _, _, larger m n⟩⟩
  exact ⟨fun _ _ _ => max_le_iff, larger, zero, all, naturalNumbers.2.2.1, naturalNumbers.2.2.2,
    finiteDictionary.mp all⟩

/-! ### When the bracketings are equal -/

/-- x.cat.families.strict-bracketing.solution, part (a). `m x y` is a greatest lower bound. -/
theorem strictInOrders {P : Type u} [PartialOrder P] (m : P → P → P) (left : ∀ x y, m x y ≤ x)
    (right : ∀ x y, m x y ≤ y) (greatest : ∀ x y s, s ≤ x → s ≤ y → s ≤ m x y) (x y z : P) :
    (∀ a b, Product (homOfLE (left a b)) (homOfLE (right a b))) ∧
    ∃ same : m (m x y) z = m x (m y z),
      ∀ f : m (m x y) z ≅ m x (m y z), f.hom = eqToHom same := by
  have product (a b : P) : Product (homOfLE (left a b)) (homOfLE (right a b)) :=
    (order_product _ _).mpr (greatest a b)
  -- The bracketings are isomorphic, and isomorphic objects are equal.
  obtain ⟨f, _, _⟩ :=
    regroupOnly (product x y) (product (m x y) z) (product y z) (product x (m y z))
  have same : m (m x y) z = m x (m y z) := le_antisymm (leOfHom f.hom) (leOfHom f.inv)
  exact ⟨product, same, fun g => Subsingleton.elim _ _⟩

/-- x.cat.families.strict-bracketing.solution, part (b), with sets of set theory. -/
theorem notStrictInSets (a : ZFSet.{u}) (noPair : ∀ x y, a ≠ ZFSet.pair x y) :
    ZFSet.prod (ZFSet.prod {a} {a}) {a} ≠ ZFSet.prod {a} (ZFSet.prod {a} {a}) := by
  intro same
  have self : a ∈ ({a} : ZFSet) := ZFSet.mem_singleton.mpr rfl
  -- The member of the left set lies in the right one.
  have member : ZFSet.pair (ZFSet.pair a a) a ∈ ZFSet.prod {a} (ZFSet.prod {a} {a}) := by
    rw [← same]
    exact ZFSet.pair_mem_prod.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨self, self⟩, self⟩
  -- So its first entry is a.
  have entry : ZFSet.pair a a = a := ZFSet.mem_singleton.mp (ZFSet.pair_mem_prod.mp member).1
  exact noPair a a entry.symm

/-- The empty set is not an ordered pair, so part (b) has an instance. -/
theorem emptyNoPair (x y : ZFSet.{u}) : (∅ : ZFSet.{u}) ≠ ZFSet.pair x y := by
  intro h
  have : ({x} : ZFSet.{u}) ∈ ZFSet.pair x y := ZFSet.mem_pair.mpr (.inl rfl)
  rw [← h] at this
  exact ZFSet.notMem_empty _ this

/-- x.cat.families.strict-bracketing.solution, part (c), the collapse. If the isomorphism of
`regroup` is the identity of `X`, then parallel arrows into `X` are equal. -/
theorem collapse {C : Type u} [Category.{v} C] {X : C} {p q : X ⟶ X} (h : Product p q)
    (f : X ≅ X) (hf : f.hom ≫ p = p ≫ p ∧ f.hom ≫ q ≫ p = p ≫ q ∧ f.hom ≫ q ≫ q = q)
    (identity : f.hom = 𝟙 X) {S : C} (a b : S ⟶ X) : a = b := by
  -- The formula of the theorem on regrouping.
  have formula : 𝟙 X = pairing h (p ≫ p) (pairing h (p ≫ q) q) := by
    rw [← identity]
    obtain ⟨_, _, g, hg, _⟩ := regroup h h h h
    rw [(regroupOnly h h h h).unique hf hg.1]
    exact hg.2
  -- Take components.
  have first : p = p ≫ p := by
    calc
      p = 𝟙 X ≫ p := (Category.id_comp p).symm
      _ = p ≫ p := by rw [formula, pairing_fst]
  have second : q = pairing h (p ≫ q) q := by
    calc
      q = 𝟙 X ≫ q := (Category.id_comp q).symm
      _ = pairing h (p ≫ q) q := by rw [formula, pairing_snd]
  have third : q ≫ q = q := by
    calc
      q ≫ q = pairing h (p ≫ q) q ≫ q := congrArg (· ≫ q) second
      _ = q := pairing_snd h _ _
  -- Both projections act as identities.
  have byP {S : C} (a b : S ⟶ X) : a ≫ p = a := by
    calc
      a ≫ p = (pairing h a b ≫ p) ≫ p := by rw [pairing_fst]
      _ = pairing h a b ≫ p := by rw [Category.assoc, ← first]
      _ = a := pairing_fst h a b
  have byQ {S : C} (a b : S ⟶ X) : b ≫ q = b := by
    calc
      b ≫ q = (pairing h a b ≫ q) ≫ q := by rw [pairing_snd]
      _ = pairing h a b ≫ q := by rw [Category.assoc, third]
      _ = b := pairing_snd h a b
  have pIsOne : p = 𝟙 X := (Category.id_comp p).symm.trans (byP (𝟙 X) (𝟙 X))
  have qIsOne : q = 𝟙 X := (Category.id_comp q).symm.trans (byQ (𝟙 X) (𝟙 X))
  calc
    a = pairing h a b ≫ p := (pairing_fst h a b).symm
    _ = pairing h a b ≫ q := congrArg (pairing h a b ≫ ·) (pIsOne.trans qIsOne.symm)
    _ = b := pairing_snd h a b

/-- A name for the only object. -/
inductive Single
  | nat

/-- The category with the single object ℕ and all functions as arrows. -/
abbrev OnlyNat : Type := InducedCategory (Type) (fun _ : Single => ℕ)

/-- Its object. -/
abbrev theNat : OnlyNat := Single.nat

/-- An arrow of this category from a function. -/
def arrow (f : ℕ → ℕ) : theNat ⟶ theNat := InducedCategory.homMk (↾f)

theorem arrow_surjective (g : theNat ⟶ theNat) : ∃ f : ℕ → ℕ, g = arrow f :=
  ⟨g.hom, rfl⟩

theorem arrow_injective {f g : ℕ → ℕ} (h : arrow f = arrow g) : f = g :=
  funext fun n => types_congr_hom (X := ℕ) (Y := ℕ) (f := ↾f) (g := ↾g)
    (congrArg InducedCategory.Hom.hom h) n

/-- x.cat.families.strict-bracketing.solution, part (c), the product. -/
theorem codedProduct : ∃ p q : ℕ → ℕ, (∀ m n, p (PairingSchemes.cantor m n) = m) ∧
    (∀ m n, q (PairingSchemes.cantor m n) = n) ∧ Product (arrow p) (arrow q) := by
  have each := PairingSchemes.cantorScheme.2.2.1
  -- p and q read off the two entries.
  choose d hd only using each
  have reads (m n : ℕ) : d (PairingSchemes.cantor m n) = (m, n) := (only _ (m, n) rfl).symm
  refine ⟨fun N => (d N).1, fun N => (d N).2, fun m n => congrArg Prod.fst (reads m n),
    fun m n => congrArg Prod.snd (reads m n), ?_⟩
  rintro ⟨_⟩ a b
  obtain ⟨a, rfl⟩ := arrow_surjective a
  obtain ⟨b, rfl⟩ := arrow_surjective b
  refine ⟨arrow fun s => PairingSchemes.cantor (a s) (b s), ⟨?_, ?_⟩, ?_⟩
  · exact congrArg arrow (funext fun s => congrArg Prod.fst (reads (a s) (b s)))
  · exact congrArg arrow (funext fun s => congrArg Prod.snd (reads (a s) (b s)))
  · rintro u ⟨ha, hb⟩
    obtain ⟨u, rfl⟩ := arrow_surjective u
    have ha' : (fun s => (d (u s)).1) = a := arrow_injective ha
    have hb' : (fun s => (d (u s)).2) = b := arrow_injective hb
    refine congrArg arrow (funext fun s => ?_)
    rw [← ha', ← hb']
    exact (hd (u s)).symm

/-- x.cat.families.strict-bracketing.solution, all parts. -/
theorem strictBracketing :
    (∀ {P : Type u} [PartialOrder P] (m : P → P → P) (left : ∀ x y, m x y ≤ x)
      (right : ∀ x y, m x y ≤ y), (∀ x y s, s ≤ x → s ≤ y → s ≤ m x y) → ∀ x y z : P,
      (∀ a b, Product (homOfLE (left a b)) (homOfLE (right a b))) ∧
      ∃ same : m (m x y) z = m x (m y z),
        ∀ f : m (m x y) z ≅ m x (m y z), f.hom = eqToHom same) ∧
    (∀ a : ZFSet.{u}, (∀ x y, a ≠ ZFSet.pair x y) →
      ZFSet.prod (ZFSet.prod {a} {a}) {a} ≠ ZFSet.prod {a} (ZFSet.prod {a} {a})) ∧
    (∀ {C : Type u} [Category.{v} C] {X : C} {p q : X ⟶ X}, Product p q → ∀ f : X ≅ X,
      f.hom ≫ p = p ≫ p ∧ f.hom ≫ q ≫ p = p ≫ q ∧ f.hom ≫ q ≫ q = q → f.hom = 𝟙 X →
      ∀ {S : C} (a b : S ⟶ X), a = b) ∧
    ∃ p q : theNat ⟶ theNat, Product p q ∧ ∀ f : theNat ≅ theNat,
      f.hom ≫ p = p ≫ p ∧ f.hom ≫ q ≫ p = p ≫ q ∧ f.hom ≫ q ≫ q = q → f.hom ≠ 𝟙 _ := by
  refine ⟨strictInOrders, notStrictInSets, fun h f hf identity _ a b => collapse h f hf identity a b,
    ?_⟩
  obtain ⟨p, q, _, _, h⟩ := codedProduct
  refine ⟨arrow p, arrow q, h, fun f hf identity => ?_⟩
  have equal := collapse h f hf identity (arrow fun _ => 0) (arrow fun _ => 1)
  exact absurd (congrFun (arrow_injective equal) 0) (by decide)

/-- x.cat.families.strict-bracketing.solution, the summary. If isomorphic objects are equal, the two
bracketings are the same object. -/
theorem skeletal {C : Type u} [Category.{v} C] (c : Choice C)
    (equal : ∀ X Y : C, Nonempty (X ≅ Y) → X = Y) (X Y Z : C) :
    c.prod (c.prod X Y) Z = c.prod X (c.prod Y Z) := by
  obtain ⟨f, _⟩ := regroupOnly (c.isProduct X Y) (c.isProduct _ Z) (c.isProduct Y Z)
    (c.isProduct X _)
  exact equal _ _ ⟨f⟩

/-! ### Objects up to isomorphism -/

/-- cat.families.monoid-like. The laws hold up to isomorphism, and isomorphic factors give
isomorphic products. -/
theorem monoidLike {C : Type u} [Category.{v} C] (c : Choice C) {T : C} (h : Terminal T) :
    (∀ X Y Z, Nonempty (c.prod (c.prod X Y) Z ≅ c.prod X (c.prod Y Z))) ∧
    (∀ X, Nonempty (c.prod T X ≅ X) ∧ Nonempty (X ≅ c.prod X T)) ∧
    (∀ X Y, Nonempty (c.prod X Y ≅ c.prod Y X)) ∧
    (∀ {X X' Y Y' : C} (f : X ⟶ X') (f' : X' ⟶ X) (g : Y ⟶ Y') (g' : Y' ⟶ Y),
      Inverse f f' → Inverse g g' →
      Inverse (times (c.isProduct X Y) (c.isProduct X' Y') f g)
        (times (c.isProduct X' Y') (c.isProduct X Y) f' g')) := by
  refine ⟨fun X Y Z => ?_, fun X => ?_, fun X Y => ?_, fun {X X' Y Y'} f f' g g' hf hg => ⟨?_, ?_⟩⟩
  · obtain ⟨f, _⟩ := regroupOnly (c.isProduct X Y) (c.isProduct _ Z) (c.isProduct Y Z)
      (c.isProduct X _)
    exact ⟨f⟩
  · exact (TerminalFactors.productWithTerminal h X).2.2.2 (c.isProduct T X) (c.isProduct X T)
  · obtain ⟨f, _⟩ := comparison (c.isProduct X Y) (mirror (c.isProduct Y X))
    exact ⟨f⟩
  · rw [(interchange (c.isProduct X Y)).2.1, hf.1, hg.1, (interchange (c.isProduct X Y)).1]
  · rw [(interchange (c.isProduct X' Y')).2.1, hf.2, hg.2, (interchange (c.isProduct X' Y')).1]

/-- cat.families.monoid-like, partial orders. `m x y` is a greatest lower bound and `e` is the
greatest element. -/
theorem meetMonoid {P : Type u} [PartialOrder P] (m : P → P → P) (left : ∀ x y, m x y ≤ x)
    (right : ∀ x y, m x y ≤ y) (greatest : ∀ x y s, s ≤ x → s ≤ y → s ≤ m x y) {e : P}
    (top : ∀ x, x ≤ e) :
    (∀ x y, Product (homOfLE (left x y)) (homOfLE (right x y))) ∧ HasFiniteProducts P ∧
      (∀ x y z, m (m x y) z = m x (m y z)) ∧ ∀ x, m e x = x ∧ x = m x e := by
  have product (x y : P) : Product (homOfLE (left x y)) (homOfLE (right x y)) :=
    (order_product _ _).mpr (greatest x y)
  have last : Terminal e := (terminal_iff e).mpr top
  obtain ⟨assoc, unit, _, _⟩ := monoidLike ⟨m, _, _, product⟩ last
  -- Isomorphic objects of a partial order are equal.
  have equal {x y : P} : Nonempty (x ≅ y) → x = y :=
    fun ⟨i⟩ => le_antisymm (leOfHom i.hom) (leOfHom i.inv)
  exact ⟨product, finiteProducts.{u, u, 0}.2.2.2.mpr ⟨⟨e, last⟩, fun x y => ⟨_, _, _, product x y⟩⟩,
    fun x y z => equal (assoc x y z), fun x => ⟨equal (unit x).1, equal (unit x).2⟩⟩

/-- cat.families.monoid-like, classes of isomorphic objects. They form a commutative monoid. -/
theorem classMonoid {C : Type u} [Category.{v} C] (c : Choice C) {T : C} (h : Terminal T) :
    ∃ M : CommMonoid (Quotient (isIsomorphicSetoid C)),
      (∀ X Y : C, M.mul (Quotient.mk _ X) (Quotient.mk _ Y) = Quotient.mk _ (c.prod X Y)) ∧
      M.one = Quotient.mk _ T := by
  obtain ⟨assoc, unit, swap, inverse⟩ := monoidLike c h
  -- The product of two classes does not depend on the representatives.
  let mul : Quotient (isIsomorphicSetoid C) → Quotient (isIsomorphicSetoid C) →
      Quotient (isIsomorphicSetoid C) :=
    Quotient.map₂ c.prod (by
      rintro X X' ⟨f⟩ Y Y' ⟨g⟩
      have i := inverse f.hom f.inv g.hom g.inv ⟨f.hom_inv_id, f.inv_hom_id⟩
        ⟨g.hom_inv_id, g.inv_hom_id⟩
      exact ⟨⟨_, _, i.1, i.2⟩⟩)
  -- The isomorphisms become equations between classes.
  have one_mul (x) : mul (Quotient.mk _ T) x = x := by
    induction x using Quotient.ind with | _ X => exact Quotient.sound (unit X).1
  have mul_one (x) : mul x (Quotient.mk _ T) = x := by
    induction x using Quotient.ind with
    | _ X => exact Quotient.sound ((unit X).2.map Iso.symm)
  have mul_assoc (x y z) : mul (mul x y) z = mul x (mul y z) := by
    induction x using Quotient.ind with | _ X =>
    induction y using Quotient.ind with | _ Y =>
    induction z using Quotient.ind with | _ Z => exact Quotient.sound (assoc X Y Z)
  have mul_comm (x y) : mul x y = mul y x := by
    induction x using Quotient.ind with | _ X =>
    induction y using Quotient.ind with | _ Y => exact Quotient.sound (swap X Y)
  exact ⟨{ mul, one := Quotient.mk _ T, one_mul, mul_one, mul_assoc, mul_comm },
    fun _ _ => rfl, rfl⟩

/-- cat.families.monoid-like, finite sets. The classes are the natural numbers, by the number of
members, and products of sets are products of numbers. -/
theorem finiteCount :
    (∀ (X Y : Type u) [Finite X] [Finite Y], Nonempty (X ≅ Y) ↔ Nat.card X = Nat.card Y) ∧
    (∀ n : ℕ, ∃ X : Type u, Finite X ∧ Nat.card X = n) ∧
    (∀ {X Y P : Type u} [Finite X] [Finite Y] {p : P ⟶ X} {q : P ⟶ Y}, Product p q →
      Finite P ∧ Nat.card P = Nat.card X * Nat.card Y) ∧
    ∀ T : Type u, Terminal T → Nat.card T = 1 := by
  refine ⟨fun X Y _ _ => ⟨fun ⟨i⟩ => Nat.card_congr i.toEquiv,
      fun h => (Finite.card_eq.mp h).map Equiv.toIso⟩,
    fun n => ⟨ULift (Fin n), inferInstance, by simp⟩, fun {X Y P} _ _ {p q} h => ?_, fun T h => ?_⟩
  · -- Any product is a copy of the set of pairs.
    obtain ⟨i, _⟩ := PairCodes.comparison h (setBinary X Y)
    exact ⟨Finite.of_equiv _ i.toEquiv.symm, (Nat.card_congr i.toEquiv).trans (Nat.card_prod X Y)⟩
  · obtain ⟨t, _, only⟩ := (terminalSet T).mp h
    exact Nat.card_eq_one_iff_exists.mpr ⟨t, fun x => only x trivial⟩

end Arche.Lessons.Category.FiniteProducts
