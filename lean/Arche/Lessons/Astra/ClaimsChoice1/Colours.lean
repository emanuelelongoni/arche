import Mathlib

namespace Arche.Lessons.Astra.ClaimsChoice1.Colours
universe u

/-- The Boolean records the parity of the number of edges, true for odd. -/
inductive Walk {X : Type u} (G : X → X → Prop) : X → X → Bool → Prop
  | nil (x) : Walk G x x false
  | cons {x y z b} : G x y → Walk G y z b → Walk G x z (!b)

def Paint : Prop :=
  ∀ (X : Type u) (G : X → X → Prop), (∀ x y, G x y → G y x) →
    (∀ x, ¬Walk G x x true) →
    ∃ C : X → Prop, ∀ x y, G x y → (C x ↔ ¬C y)

def Pair {X : Type u} (A : Set X) : Prop :=
  ∃ a b : X, a ≠ b ∧ ∀ x, x ∈ A ↔ x = a ∨ x = b

/-- The selector is a functional relation. For any collection of pairs
one can take X to be its union and restrict this relation to the collection. -/
def PairChoice : Prop :=
  ∀ X : Type u, ∃ R : Set X → X → Prop, ∀ A : Set X, Pair A → ∃! x, x ∈ A ∧ R A x

variable {X : Type u}

def sides (G : X → X → Prop) (x : X) (b : Bool) : Set X := {y | Walk G x y b}

def both {Y : Type u} (a b : Y) : Set Y := {x | x = a ∨ x = b}

lemma swap {G : X → X → Prop} (sym : ∀ x y, G x y → G y x)
    {x y : X} (edge : G x y) (b : Bool) : sides G x b = sides G y (!b) := by
  apply Set.ext
  intro z
  constructor
  · intro h
    exact Walk.cons (sym x y edge) (show Walk G x z b from h)
  · intro h
    have e := Walk.cons edge (show Walk G y z (!b) from h)
    cases b <;> exact e

theorem colour (choice : PairChoice.{u}) : Paint.{u} := by
  intro X G sym no
  obtain ⟨R,h⟩ := choice (Set X)
  let E := fun x => sides G x false
  let O := fun x => sides G x true
  let A := fun x => both (E x) (O x)
  have ne (x) : E x ≠ O x := by
    intro eq
    have hx : x ∈ E x := Walk.nil x
    exact no x (show x ∈ O x from eq ▸ hx)
  refine ⟨fun x => R (A x) (E x),?_⟩
  intro x y edge
  have eo : E x = O y := swap sym edge false
  have oe : O x = E y := swap sym edge true
  have eq : A x = A y := by
    unfold A
    rw [eo,oe]
    exact Set.ext fun _ => or_comm
  change R (A x) (E x) ↔ ¬ R (A y) (E y)
  rw [← eq, ← oe]
  obtain ⟨z,⟨hz,rz⟩,uniq⟩ := h (A x) ⟨E x,O x,ne x,fun _ => Iff.rfl⟩
  constructor
  · intro e o
    exact ne x ((uniq _ ⟨Or.inl rfl,e⟩).trans (uniq _ ⟨Or.inr rfl,o⟩).symm)
  intro n
  rcases hz with e|o
  · exact e ▸ rz
  exact (n (o ▸ rz)).elim

/-- Separate copies of an element are used for each pair it belongs to. -/
def graph (x y : Set X × X) : Prop :=
  x.1 = y.1 ∧ Pair x.1 ∧ x.2 ∈ x.1 ∧ y.2 ∈ x.1 ∧ x.2 ≠ y.2

lemma flip (x y : Set X × X) (e : graph x y) : graph y x := by
  obtain ⟨A,a⟩ := x
  obtain ⟨B,b⟩ := y
  obtain ⟨rfl,pa,ha,hb,n⟩ := e
  exact ⟨rfl,pa,hb,ha,n.symm⟩

lemma single {x y z : Set X × X} (e : graph x y) (d : graph x z) : y = z := by
  refine Prod.ext (e.1.symm.trans d.1) ?_
  obtain ⟨a,b,_,mem⟩ := e.2.1
  have hy := e.2.2.2.2
  have hz := d.2.2.2.2
  rcases (mem _).mp e.2.2.1 with hx|hx
  · have other {w} (hw : w ∈ x.1) (n : x.2 ≠ w) : w = b :=
      ((mem w).mp hw).elim (fun eq => (n (hx.trans eq.symm)).elim) id
    exact (other e.2.2.2.1 hy).trans (other d.2.2.2.1 hz).symm
  have other {w} (hw : w ∈ x.1) (n : x.2 ≠ w) : w = a :=
    ((mem w).mp hw).elim id (fun eq => (n (hx.trans eq.symm)).elim)
  exact (other e.2.2.2.1 hy).trans (other d.2.2.2.1 hz).symm

lemma parity {x y : Set X × X} {b : Bool} (h : Walk graph x y b) :
    if b then graph x y else x = y := by
  induction h with
  | nil => exact rfl
  | @cons x y z b e _ ih =>
    cases b
    · change y = z at ih
      subst z
      exact e
    exact single (flip x y e) ih

theorem select (em : ∀ p : Prop, p ∨ ¬p) (paint : Paint.{u}) : PairChoice.{u} := by
  intro X
  obtain ⟨C,opposite⟩ := paint (Set X × X) graph flip fun x h => by
    have h' : graph x x := parity h
    exact h'.2.2.2.2 rfl
  refine ⟨fun A x => C (A,x),?_⟩
  intro A pair
  obtain ⟨a,b,n,m⟩ := pair
  have ha := (m a).mpr (Or.inl rfl)
  have hb := (m b).mpr (Or.inr rfl)
  have ab := opposite (A,a) (A,b) ⟨rfl,⟨a,b,n,m⟩,ha,hb,n⟩
  rcases em (C (A,b)) with blue|red
  · refine ⟨b,⟨hb,blue⟩,?_⟩
    rintro x ⟨hx,cx⟩
    rcases (m x).mp hx with rfl|rfl
    · exact (ab.mp cx blue).elim
    exact rfl
  refine ⟨a,⟨ha,ab.mpr red⟩,?_⟩
  rintro x ⟨hx,cx⟩
  rcases (m x).mp hx with rfl|rfl
  · exact rfl
  exact (red cx).elim

theorem certificate (em : ∀ p : Prop, p ∨ ¬p) : Paint.{u} ↔ PairChoice.{u} :=
  ⟨select em,colour⟩

/-- info: 'Arche.Lessons.Astra.ClaimsChoice1.Colours.certificate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms certificate

end Arche.Lessons.Astra.ClaimsChoice1.Colours
