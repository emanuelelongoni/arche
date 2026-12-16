import Arche.Lessons.TowerReturn
import Mathlib.CategoryTheory.Category.GaloisConnection
import Mathlib.CategoryTheory.Monad.Basic

/-! M027. A rectangle of ticks, in inclusion order on both sides until the change of order. -/
namespace Arche.Polarity
open Arche.TowerReturn CategoryTheory

variable {X Y : Type*} (R : X → Y → Prop) (A A' : Set X) (B : Set Y)

def cols (A : Set X) : Set Y := {b | ∀ a ∈ A, R a b}
def rows (B : Set Y) : Set X := {a | ∀ b ∈ B, R a b}

theorem rectangle : B ⊆ cols R A ↔ A ⊆ rows R B :=
  ⟨fun h _ ha _ hb => h hb _ ha, fun h _ hb _ ha => h ha _ hb⟩

/-- Apply the existing order argument in each direction. -/
theorem bounds : A ⊆ rows R (cols R A) ∧ B ⊆ cols R (rows R B) :=
  ⟨extensive _ _ (rectangle R) A,
    extensive _ _ (fun b a => (rectangle R a b).symm) B⟩

theorem reversing : Antitone (cols R) ∧ Antitone (rows R) :=
  ⟨TowerReturn.reverse _ _ (rectangle R), TowerReturn.reverse _ _ (fun b a => (rectangle R a b).symm)⟩

theorem halfway : cols R (rows R (cols R A)) = cols R A ∧
    rows R (cols R (rows R B)) = rows R B :=
  triples _ _ (rectangle R) A B

def IsClosure {Z : Type*} (c : Set Z → Set Z) :=
  (∀ S, S ⊆ c S) ∧ Monotone c ∧ (∀ S, c (c S) = c S)

theorem closures : IsClosure (rows R ∘ cols R) ∧ IsClosure (cols R ∘ rows R) :=
  ⟨roundTrip (cols R) (rows R) (rectangle R),
    roundTrip (rows R) (cols R) (fun b a => (rectangle R a b).symm)⟩

theorem images : (rows R (cols R A) = A ↔ ∃ C, rows R C = A) ∧
    (cols R (rows R B) = B ↔ ∃ D, cols R D = B) := by
  constructor
  · exact ⟨fun h => ⟨cols R A, h⟩, by
      rintro ⟨C, rfl⟩
      exact (halfway R (rows R C) C).2⟩
  · exact ⟨fun h => ⟨rows R B, h⟩, by
      rintro ⟨D, rfl⟩
      exact (halfway R D (cols R D)).1⟩

theorem reflectClosed (h : rows R (cols R A) = A) (h' : rows R (cols R A') = A') :
    A ⊆ A' ↔ cols R A' ⊆ cols R A := by
  refine ⟨fun le => (reversing R).1 le, fun le => ?_⟩
  have back := (reversing R).2 le
  rwa [h, h'] at back

def left (S : Set X) : (Set Y)ᵒᵈ := OrderDual.toDual (cols R S)
def right (T : (Set Y)ᵒᵈ) := rows R (OrderDual.ofDual T)

theorem increasing : Monotone (left R) ∧ Monotone (right R) :=
  ⟨fun _ _ h => (reversing R).1 h, fun _ _ h => (reversing R).2 h⟩

theorem covariant : GaloisConnection (left R) (right R) :=
  fun S T => rectangle R S (OrderDual.ofDual T)

theorem interior : (∀ T, left R (right R T) ≤ T) ∧ Monotone (left R ∘ right R) ∧
    (∀ T, left R (right R (left R (right R T))) = left R (right R T)) :=
  ⟨fun T => (closures R).2.1 (OrderDual.ofDual T),
    fun _ _ h => (closures R).2.2.1 h,
    fun T => congrArg OrderDual.toDual ((closures R).2.2.2 (OrderDual.ofDual T))⟩

/-- Use the two implications on arrows. Both inverse equations and both naturality
squares compare parallel arrows in a poset category. -/
def toAdjunction : (increasing R).1.functor ⊣ (increasing R).2.functor :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun S T =>
        { toFun := fun f => homOfLE ((covariant R S T).mp f.le)
          invFun := fun f => homOfLE ((covariant R S T).mpr f.le)
          left_inv := fun _ => Subsingleton.elim _ _
          right_inv := fun _ => Subsingleton.elim _ _ }
      homEquiv_naturality_left_symm := by intros; apply Subsingleton.elim
      homEquiv_naturality_right := by intros; apply Subsingleton.elim }

/-- The arrows arising from identities are exactly the two bounds.
Both triangles close by uniqueness of parallel arrows. -/
theorem triangles (T : (Set Y)ᵒᵈ) :
    (toAdjunction R).unit.app A = homOfLE (show A ≤ right R (left R A) from (bounds R A ∅).1) ∧
    (toAdjunction R).counit.app T =
      homOfLE (show left R (right R T) ≤ T from (bounds R ∅ (OrderDual.ofDual T)).2) ∧
    (increasing R).1.functor.map ((toAdjunction R).unit.app A) ≫
      (toAdjunction R).counit.app (left R A) = 𝟙 (left R A) ∧
    (toAdjunction R).unit.app (right R T) ≫
      (increasing R).2.functor.map ((toAdjunction R).counit.app T) = 𝟙 (right R T) :=
  ⟨rfl, rfl, Subsingleton.elim _ _, Subsingleton.elim _ _⟩

/-- Both unit paths are arrows from U to GF(V) in the row poset. -/
theorem unitNaturality {U V : Set X} (f : U ⟶ V) :
    f ≫ (toAdjunction R).unit.app V =
      (toAdjunction R).unit.app U ≫
        ((increasing R).1.functor ⋙ (increasing R).2.functor).map f :=
  Subsingleton.elim _ _

/-- For these poset categories the unit and multiplication laws are
again equalities of parallel arrows. -/
def tripMonad : CategoryTheory.Monad (Set X) where
  toFunctor := (increasing R).1.functor ⋙ (increasing R).2.functor
  η := {
    app := (toAdjunction R).unit.app
    naturality := by
      intro U V f
      exact unitNaturality R f }
  μ := {
    app := fun S => (increasing R).2.functor.map ((toAdjunction R).counit.app (left R S))
    naturality := by intros; apply Subsingleton.elim }
  left_unit _ := Subsingleton.elim _ _
  right_unit _ := Subsingleton.elim _ _
  assoc _ := Subsingleton.elim _ _

inductive Key | master | red | blue deriving DecidableEq
inductive Door | east | west deriving DecidableEq
open Key Door

def opens : Key → Door → Prop
  | master, _ => True
  | red, d => d = east
  | blue, d => d = west

/-- Each row gives the bunch for a receipt and its new receipt. -/
def Line (D : Set Door) (K : Set Key) := rows opens D = K ∧ cols opens K = D

theorem chart :
    Line {east, west} {master} ∧ Line {east} {master, red} ∧
    Line {west} {master, blue} ∧ Line ∅ {master, red, blue} := by
  unfold Line
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  all_goals
    apply Set.ext
    intro x
    cases x <;> simp [cols, rows, opens, eq_comm]

theorem lost : cols opens {red} = {east} ∧ rows opens (cols opens {red}) = {master, red} ∧
    rows opens (cols opens {red}) ≠ {red} ∧ cols opens {master, red} = {east} ∧
    rows opens (cols opens {master, red}) = {master, red} := by
  have first : cols opens {red} = {east} := by ext d; simp [cols, opens]
  obtain ⟨keys, again⟩ := chart.2.1
  refine ⟨first, first.symm ▸ keys, ?_, again, ?_⟩
  · rw [first, keys]
    intro h
    have mem : master ∈ ({master, red} : Set Key) := by simp
    rw [h] at mem
    simp at mem
  · rw [again, keys]

theorem counterexample :
    (∀ (K : Set Key) (D : Set Door), D ⊆ cols opens K ↔ K ⊆ rows opens D) ∧
    rows opens (cols opens {red}) ≠ {red} :=
  ⟨rectangle opens, lost.2.2.1⟩

theorem receipts (D : Set Door) :
    D = {east, west} ∨ D = {east} ∨ D = {west} ∨ D = ∅ := by
  by_cases e : east ∈ D <;> by_cases w : west ∈ D
  · left; ext d; cases d <;> simp [e, w]
  · right; left; ext d; cases d <;> simp [e, w]
  · right; right; left; ext d; cases d <;> simp [e, w]
  · right; right; right; ext d; cases d <;> simp [e, w]

theorem closedLists (K : Set Key) (D : Set Door) :
    (rows opens (cols opens K) = K ↔ K = {master} ∨ K = {master, red} ∨
      K = {master, blue} ∨ K = {master, red, blue}) ∧ cols opens (rows opens D) = D := by
  obtain ⟨⟨k₁, d₁⟩, ⟨k₂, d₂⟩, ⟨k₃, d₃⟩, k₄, d₄⟩ := chart
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ?_⟩
  · rcases receipts (cols opens K) with h' | h' | h' | h' <;>
      rw [h'] at h <;> simp [← h, k₁, k₂, k₃, k₄]
  · rcases h with rfl | rfl | rfl | rfl <;> simp [d₁, d₂, d₃, d₄, k₁, k₂, k₃, k₄]
  · rcases receipts D with rfl | rfl | rfl | rfl <;> simp [d₁, d₂, d₃, d₄, k₁, k₂, k₃, k₄]

theorem books (S : Set X) :
    cols Ne S = Sᶜ ∧ rows Ne S = Sᶜ ∧ rows Ne (cols Ne S) = S ∧ cols Ne (rows Ne S) = S := by
  have out (T : Set X) : cols Ne T = Tᶜ := by
    ext x
    exact ⟨fun h hx => h x hx rfl, fun hn _ hy eq => hn (eq ▸ hy)⟩
  have back (T : Set X) : rows Ne T = Tᶜ := by
    ext x
    exact ⟨fun h hx => h x hx rfl, fun hn _ hy eq => hn (eq.symm ▸ hy)⟩
  have twice : Sᶜᶜ = S := by
    ext x
    by_cases h : x ∈ S <;> simp [h]
  exact ⟨out S, back S, by rw [out, back, twice], by rw [back, out, twice]⟩

end Arche.Polarity
