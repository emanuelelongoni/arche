import Mathlib.Basic.Countable.Basic
import Mathlib.Basic.Finite.Prod

/-! M020. In sets, FinSet and Count the arrows here are all functions
between the admitted types. Products are ordinary pairs, in the indicated order. -/

namespace Arche.Evaluation

universe u v w

section
variable {A : Type u} {B : Type v} {C : Type w}

/-- Perform the family, with the parameter first. -/
def U (g : A → B → C) (p : A × B) : C := g p.1 p.2

/-- Let each card name itself. -/
def ev : (B → C) × B → C := U id

theorem identityCard (h : B → C) (b : B) : ev (h, b) = h b := rfl

/-- Hold the name fixed, allowing the beat to vary. -/
def K (f : A × B → C) (a : A) (b : B) : C := f (a, b)

theorem chartTrip (f : A × B → C) : U (K f) = f := by
  funext p
  obtain ⟨a, b⟩ := p
  calc
    U (K f) (a, b) = ev (K f a, b) := rfl
    _ = K f a b := identityCard _ _
    _ = f (a, b) := rfl

theorem familyTrip (g : A → B → C) : K (U g) = g := by
  have card (a : A) : K (U g) a = g a := by
    funext b
    calc
      K (U g) a b = U g (a, b) := rfl
      _ = g a b := rfl
  exact funext card

theorem identityTrip (B : Type v) (C : Type w) :
    (ev : (B → C) × B → C) = U id ∧ K (ev : (B → C) × B → C) = id :=
  ⟨rfl, familyTrip id⟩

/-- Smith 72, for ordinary sets. No inhabitance or finiteness hypotheses. -/
theorem setReader (f : A × B → C) :
    ∃! g : A → B → C, ∀ a b, ev (g a, b) = f (a, b) := by
  refine ⟨K f, fun a b => congrFun (chartTrip f) (a, b), ?_⟩
  intro g agrees
  have sameChart : U g = f := funext fun p => agrees p.1 p.2
  calc
    g = K (U g) := (familyTrip g).symm
    _ = K f := congrArg K sameChart

end

theorem trips {A : Type u} {B : Type v} {C : Type w} (f : A × B → C) (g : A → B → C) :
    U (K f) = f ∧ K (U g) = g ∧ K (ev : (B → C) × B → C) = id :=
  ⟨chartTrip f, familyTrip g, (identityTrip B C).2⟩

inductive Lamp
  | amber | blue

inductive Beat
  | first | second

def rehearsal : Lamp × Beat → Bool
  | (.blue, .first) => false
  | _ => true

def guest : Beat → Bool
  | .first => true
  | .second => false

/-- A visitor's card works even though neither row supplied it. -/
theorem visitor :
    K rehearsal .blue .first = false ∧ K rehearsal .blue .second = true ∧
    rehearsal (.amber, .first) = true ∧ rehearsal (.amber, .second) = true ∧
    ev (guest, .first) = true ∧ ev (guest, .second) = false ∧
    (∀ a, K rehearsal a ≠ guest) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro a same
  have wrongSecond : true = false := by
    cases a <;> exact congrFun same Beat.second
  contradiction

def Silence (A : Type u) : Prop :=
  (∃! _ : Empty → Empty, True) ∧ (∃! _ : A × Empty → Empty, True) ∧
  (∃! _ : A → Empty → Empty, True) ∧ ¬ Nonempty (Unit → Empty)

theorem silent (A : Type u) : Silence A := by
  let card : Empty → Empty := fun b => b.elim
  have onlyCard (h : Empty → Empty) : h = card := funext fun b => b.elim
  have chart : ∃! _ : A × Empty → Empty, True :=
    ⟨fun p => p.2.elim, trivial, fun _ _ => funext fun p => p.2.elim⟩
  have family : ∃! _ : A → Empty → Empty, True :=
    ⟨fun _ => card, trivial, fun g _ => funext fun a => onlyCard (g a)⟩
  have impossible : ¬ Nonempty (Unit → Empty) := by
    rintro ⟨h⟩
    exact (h ()).elim
  exact ⟨⟨card, trivial, fun h _ => onlyCard h⟩, chart, family, impossible⟩

def FiniteTest (B : Type v) (C : Type w) : Prop :=
  Finite (B → C) ∧ Finite ((B → C) × B) ∧
  ∀ S : Type u, Finite S → Finite (S × B) ∧
    ∀ f : S × B → C, ∃! g : S → B → C, ∀ s b, ev (g s, b) = f (s, b)

theorem finiteReader (B : Type v) (C : Type w) [Finite B] [Finite C] :
    FiniteTest.{u,v,w} B C := by
  have cards : Finite (B → C) := Pi.finite
  have pairs : Finite ((B → C) × B) := inferInstance
  refine ⟨cards, pairs, ?_⟩
  intro S hS
  exact ⟨inferInstance, fun f => setReader f⟩

/-- Count admits the ordinary pairs used for codes and one-name requests. -/
theorem countPairs (D : Type u) [Countable D] :
    Countable (D × ℕ) ∧ Countable (PUnit.{u+1} × ℕ) :=
  ⟨inferInstance, inferInstance⟩

/-- Already existence at just one name would force all sequences to occur. -/
theorem noListing {D : Type u} [Countable D] (r : D × ℕ → Bool) :
    ¬ ∀ s : ℕ → Bool, ∃ c : D, ∀ n, r (c, n) = s n := by
  intro request
  -- Start the list. Do not assume the proposed code set inhabited.
  obtain ⟨dark, _⟩ := request (fun _ => false)
  have : Nonempty D := ⟨dark⟩
  obtain ⟨q, covers⟩ := exists_surjective_nat D
  -- Flip the diagonal and ask for that request.
  let d : ℕ → Bool := fun n => !(r (q n, n))
  obtain ⟨c, reads⟩ := request d
  obtain ⟨k, hk⟩ := covers c
  have atBeat : r (q k, k) = d k := by rw [hk, reads]
  have clash : d k = !(d k) := congrArg Bool.not atBeat
  cases h : d k <;> rw [h] at clash <;> contradiction

def CountObstruction : Prop :=
  Countable ℕ ∧ Countable Bool ∧
  ¬ ∃ D : Type u, Countable D ∧ ∃ r : D × ℕ → Bool,
    ∀ S : Type u, Countable S → ∀ f : S × ℕ → Bool,
      ∃! g : S → D, ∀ s n, r (g s, n) = f (s, n)

theorem countFailure : CountObstruction.{u} := by
  refine ⟨inferInstance, inferInstance, ?_⟩
  rintro ⟨D, hD, r, test⟩
  apply noListing r
  intro s
  -- Demand a whole sequence on a single row.
  obtain ⟨g, reads, _⟩ := test PUnit.{u+1} inferInstance (fun p => s p.2)
  exact ⟨g .unit, reads .unit⟩

theorem boundaries (A : Type u) (B : Type v) (C : Type w) [Finite B] [Finite C] :
    Silence A ∧ FiniteTest.{u,v,w} B C ∧ CountObstruction.{u} :=
  ⟨silent A, finiteReader B C, countFailure⟩

section
variable {Z : Type u} {X : Type v} {Y : Type w}

/-- A point-first record still selects its rule by the setting. -/
def record (g : Z → X → Y) : X × Z → Y := U g ∘ Prod.swap

theorem logbook (g : Z → X → Y) :
    (∀ x z, record g (x, z) = g z x) ∧ K (record g ∘ Prod.swap) = g := by
  have restore : record g ∘ Prod.swap = U g := by
    funext p
    obtain ⟨z, x⟩ := p
    rfl
  refine ⟨fun _ _ => rfl, ?_⟩
  rw [restore, familyTrip]

end

end Arche.Evaluation
