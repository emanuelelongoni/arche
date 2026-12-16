import Arche.Lessons.Category.Cues
import Arche.Lessons.Category.Evaluation
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryProducts
import Mathlib.CategoryTheory.Limits.Shapes.Terminal

/-! M023. The Set machine and Smith §26.4 with a single exponential. -/
namespace Arche.Recursion

universe u v

inductive Stop | ivy | oak | ash
open Stop

def next : Stop → Stop | ivy => oak | oak => ash | ash => ivy

theorem dial :
    next ivy = oak ∧ next oak = ash ∧ next ash = ivy ∧
    (∃! f : Stop → Bool, f ivy = false ∧ ∀ x, f (next x) = id (f x)) ∧
    (¬ ∃ f : Stop → Bool, f ivy = false ∧ ∀ x, f (next x) = !(f x)) ∧
    ¬ (∀ (Y : Type) (j : Y) (k : Y → Y),
      ∃! f : Stop → Y, f ivy = j ∧ ∀ x, f (next x) = k (f x)) := by
  have spare : ∃! f : Stop → Bool, f ivy = false ∧ ∀ x, f (next x) = id (f x) := by
    refine ⟨fun _ => false, ⟨rfl, fun _ => rfl⟩, ?_⟩
    rintro f ⟨start, step⟩
    have second : f oak = false := (step ivy).trans start
    have third : f ash = false := (step oak).trans second
    funext x
    cases x
    · exact start
    · exact second
    · exact third
  have clash : ¬ ∃ f : Stop → Bool, f ivy = false ∧ ∀ x, f (next x) = !(f x) := by
    rintro ⟨f, start, step⟩
    have second : f oak = true := (step ivy).trans (congrArg Bool.not start)
    have third : f ash = false := (step oak).trans (congrArg Bool.not second)
    have back : f ivy = true := (step ash).trans (congrArg Bool.not third)
    exact Bool.false_ne_true (start.symm.trans back)
  exact ⟨rfl, rfl, rfl, spare, clash, fun all => clash (all Bool false Bool.not).exists⟩

/-- Use ordinary recursion for existence and induction for uniqueness. -/
theorem iterator {Y : Type v} (j : Y) (k : Y → Y) :
    ∃! v : ℕ → Y, v 0 = j ∧ ∀ n, v n.succ = k (v n) := by
  let v : ℕ → Y := Nat.rec j (fun _ x => k x)
  refine ⟨v, ⟨rfl, fun _ => rfl⟩, ?_⟩
  rintro b ⟨start, step⟩
  funext n
  induction n with
  | zero => exact start
  | succ n ih => exact (step n).trans (congrArg k ih)

/-- Iterate one function-valued state. Read the resulting chart with ticket first. -/
theorem rows {A : Type u} {C : Type v} (g : A → C) (h : C → C) :
    ∃! f : A × ℕ → C, (∀ a, f (a, 0) = g a) ∧
      ∀ a n, f (a, n.succ) = h (f (a, n)) := by
  let H : (A → C) → (A → C) := fun r => h ∘ r
  obtain ⟨w, ⟨start, step⟩, unique⟩ := iterator g H
  have read := (Evaluation.logbook w).1
  refine ⟨Evaluation.record w, ⟨?_, ?_⟩, ?_⟩
  · intro a
    rw [read, start]
  · intro a n
    rw [read, step, read]
    rfl
  · rintro b ⟨first, advance⟩
    let t : ℕ → A → C := fun n a => b (a, n)
    have initial : t 0 = g := funext first
    have nextRow (n : ℕ) : t n.succ = H (t n) := funext fun a => advance a n
    have forced : t = w := unique t ⟨initial, nextRow⟩
    funext p
    obtain ⟨a, n⟩ := p
    exact (congrFun (congrFun forced n) a).trans (read a n).symm

/-- Construct from id and successor before comparing to the ordinary sum. -/
theorem addition :
    (∃! f : ℕ × ℕ → ℕ, (∀ m, f (m, 0) = m) ∧
      ∀ m n, f (m, n.succ) = (f (m, n)).succ) ∧
    ∀ f : ℕ × ℕ → ℕ, (∀ m, f (m, 0) = m) →
      (∀ m n, f (m, n.succ) = (f (m, n)).succ) →
      (∀ m n, f (m, n) = m + n) ∧ f (4, 2) = 6 := by
  refine ⟨rows id Nat.succ, ?_⟩
  intro f first advance
  constructor
  · intro m n
    induction n with
    | zero => exact first m
    | succ n ih => rw [advance, ih, Nat.add_succ]
  · exact (advance 4 1).trans (congrArg Nat.succ
      ((advance 4 0).trans (congrArg Nat.succ (first 4))))

open Cues

def frame (f : Lamp × ℕ → Bool) (n : ℕ) := printout (fun a => f (a, n))

theorem stageFor (g : Lamp → Bool) (lights : printout g = (true, true, false)) :
    (∃! f : Lamp × ℕ → Bool, (∀ a, f (a, 0) = g a) ∧
      ∀ a n, f (a, n.succ) = !(f (a, n))) ∧
    ∀ f : Lamp × ℕ → Bool, (∀ a, f (a, 0) = g a) →
      (∀ a n, f (a, n.succ) = !(f (a, n))) →
      frame f 0 = (true, true, false) ∧ frame f 1 = (false, false, true) ∧
      frame f 2 = (true, true, false) ∧ frame f 3 = (false, false, true) ∧
      next (next (next ivy)) = ivy ∧
      ¬ ∃ p : Stop → Bool, p ivy = f (.centre, 0) ∧
        p (next (next (next ivy))) = f (.centre, 3) := by
  refine ⟨rows g Bool.not, ?_⟩
  intro f first advance
  have start : frame f 0 = (true, true, false) := by
    change printout (fun a => f (a, 0)) = _
    rw [show (fun a => f (a, 0)) = g from funext first]
    exact lights
  have tick (n : ℕ) : frame f n.succ =
      (!(frame f n).1, !(frame f n).2.1, !(frame f n).2.2) := by
    exact Prod.ext (advance .west n) (Prod.ext (advance .east n) (advance .centre n))
  have one : frame f 1 = (false, false, true) := by rw [tick 0, start]; rfl
  have two : frame f 2 = (true, true, false) := by rw [tick 1, one]; rfl
  have three : frame f 3 = (false, false, true) := by rw [tick 2, two]; rfl
  refine ⟨start, one, two, three, rfl, ?_⟩
  rintro ⟨p, before, after⟩
  have off : p ivy = false := before.trans (congrArg (fun r => r.2.2) start)
  have on : p ivy = true := after.trans (congrArg (fun r => r.2.2) three)
  exact Bool.false_ne_true (off.symm.trans on)

/-- The actual M022 starting row and the M023 return to the dial. -/
theorem stage :
    (∃! f : Lamp × ℕ → Bool, (∀ a, f (a, 0) = row old a) ∧
      ∀ a n, f (a, n.succ) = !(f (a, n))) ∧
    ∀ f : Lamp × ℕ → Bool, (∀ a, f (a, 0) = row old a) →
      (∀ a n, f (a, n.succ) = !(f (a, n))) →
      frame f 0 = (true, true, false) ∧ frame f 1 = (false, false, true) ∧
      frame f 2 = (true, true, false) ∧ frame f 3 = (false, false, true) ∧
      next (next (next ivy)) = ivy ∧
      ¬ ∃ p : Stop → Bool, p ivy = f (.centre, 0) ∧
        p (next (next (next ivy))) = f (.centre, 3) :=
  stageFor (row old) showAnswer.2.2.2.2.2.1

open CategoryTheory CategoryTheory.Limits

variable {D : Type u} [Category.{v} D] [HasTerminal D] {N : D}
  {z : ⊤_ D ⟶ N} {s : N ⟶ N}

/-- Initiality in the pointed endomorphism category, written out. -/
def Iterates (z : ⊤_ D ⟶ N) (s : N ⟶ N) : Prop :=
  ∀ (Y : D) (j : ⊤_ D ⟶ Y) (k : Y ⟶ Y),
    ∃! w : N ⟶ Y, z ≫ w = j ∧ s ≫ w = w ≫ k

variable [HasBinaryProducts D] {A C E X Y : D}

noncomputable def chart (ev : E ⨯ A ⟶ C) (r : X ⟶ E) : X ⨯ A ⟶ C :=
  prod.map r (𝟙 A) ≫ ev

def Reads (ev : E ⨯ A ⟶ C) : Prop :=
  ∀ (X : D) (f : X ⨯ A ⟶ C), ∃! r : X ⟶ E, chart ev r = f

omit [HasTerminal D] in
theorem changeInput (ev : E ⨯ A ⟶ C) (r : X ⟶ E) (q : Y ⟶ X) :
    chart ev (q ≫ r) = prod.map q (𝟙 A) ≫ chart ev r := by
  have same : prod.map q (𝟙 A) ≫ prod.map r (𝟙 A) = prod.map (q ≫ r) (𝟙 A) := by
    apply prod.hom_ext <;> simp
  unfold chart
  rw [← Category.assoc, same]

/-- Smith 128. One specified exponential suffices for g and h. -/
theorem parameter (ev : E ⨯ A ⟶ C) (exp : Reads ev) (it : Iterates z s)
    (g : A ⟶ C) (h : C ⟶ C) :
    ∃! f : A ⨯ N ⟶ C, prod.lift (𝟙 A) (terminal.from A ≫ z) ≫ f = g ∧
      prod.map (𝟙 A) s ≫ f = f ≫ h := by
  -- Move both instructions to E, then use the iterator.
  obtain ⟨j, hj, _⟩ := exp (⊤_ D) (prod.snd ≫ g)
  obtain ⟨k, hk, _⟩ := exp E (ev ≫ h)
  obtain ⟨w, ⟨start, step⟩, unique⟩ := it E j k
  have update (r : N ⟶ E) : chart ev (r ≫ k) = chart ev r ≫ h := by
    rw [changeInput, hk]
    exact (Category.assoc _ _ _).symm
  -- Read the iterator equations on 1 × A and N × A.
  have atZero : prod.map z (𝟙 A) ≫ chart ev w = prod.snd ≫ g := by
    rw [← changeInput, start, hj]
  have atStep : prod.map s (𝟙 A) ≫ chart ev w = chart ev w ≫ h := by
    rw [← changeInput, step, update]
  -- Return to A × N.
  let i := prod.lift (𝟙 A) (terminal.from A ≫ z)
  let d := prod.map (𝟙 A) s
  let swap := (prod.braiding A N).hom
  let back := (prod.braiding N A).hom
  have entrance : i ≫ swap = prod.lift (terminal.from A) (𝟙 A) ≫ prod.map z (𝟙 A) := by
    apply prod.hom_ext <;> simp [swap, i]
  have advance : d ≫ swap = swap ≫ prod.map s (𝟙 A) := braid_natural _ _
  refine ⟨swap ≫ chart ev w, ⟨?_, ?_⟩, ?_⟩
  · rw [← Category.assoc, entrance, Category.assoc, atZero]
    simp
  · rw [← Category.assoc, advance, Category.assoc, atStep, Category.assoc]
  -- Reverse both changes of inputs for a competing arrow.
  · rintro b ⟨b0, bs⟩
    have returnZero : prod.map z (𝟙 A) ≫ back = prod.snd ≫ i := by
      apply prod.hom_ext
      · simp [back, i]
      · simp [back, i, terminal.hom_ext (prod.fst : (⊤_ D) ⨯ A ⟶ ⊤_ D) (terminal.from _)]
    have returnStep : prod.map s (𝟙 A) ≫ back = back ≫ d := braid_natural _ _
    obtain ⟨t, read, _⟩ := exp N (back ≫ b)
    have first : z ≫ t = j := by
      apply (exp (⊤_ D) (prod.snd ≫ g)).unique _ hj
      rw [changeInput, read, ← Category.assoc, returnZero, Category.assoc, b0]
    have advanceRow : s ≫ t = t ≫ k := by
      apply (exp N (chart ev t ≫ h)).unique _ (update t)
      rw [changeInput, read, ← Category.assoc, returnStep, Category.assoc, bs, Category.assoc]
    have forced : t = w := unique t ⟨first, advanceRow⟩
    rw [← forced, read, ← Category.assoc, prod.symmetry, Category.id_comp]

noncomputable def num (z : ⊤_ D ⟶ N) (s : N ⟶ N) : ℕ → (⊤_ D ⟶ N)
  | 0 => z
  | n+1 => num z s n ≫ s

/-- Smith §26.4(c) checks numeral points separately from uniqueness on the product. -/
theorem numeralPoint :
    ∀ f : N ⨯ N ⟶ N, prod.lift (𝟙 N) (terminal.from N ≫ z) ≫ f = 𝟙 N →
      prod.map (𝟙 N) s ≫ f = f ≫ s →
      ∀ m n, prod.lift (num z s m) (num z s n) ≫ f = num z s (m + n) := by
  intro f first advance m n
  induction n with
  | zero =>
    have atZero : prod.lift (num z s m) z =
        num z s m ≫ prod.lift (𝟙 N) (terminal.from N ≫ z) := by
      rw [prod.comp_lift, Category.comp_id, ← Category.assoc,
        terminal.hom_ext (num z s m ≫ terminal.from N) (𝟙 _), Category.id_comp]
    rw [num, atZero, Category.assoc, first, Category.comp_id, Nat.add_zero]
  | succ n ih =>
    have atStep : prod.lift (num z s m) (num z s n.succ) =
        prod.lift (num z s m) (num z s n) ≫ prod.map (𝟙 N) s := by
      rw [prod.lift_map, Category.comp_id, num]
    rw [atStep, Category.assoc, advance, ← Category.assoc, ih, Nat.add_succ, num]

theorem numbers (ev : E ⨯ N ⟶ N) (exp : Reads ev) (it : Iterates z s) :
    (∃! f : N ⨯ N ⟶ N, prod.lift (𝟙 N) (terminal.from N ≫ z) ≫ f = 𝟙 N ∧
      prod.map (𝟙 N) s ≫ f = f ≫ s) ∧
    ∀ f : N ⨯ N ⟶ N, prod.lift (𝟙 N) (terminal.from N ≫ z) ≫ f = 𝟙 N →
      prod.map (𝟙 N) s ≫ f = f ≫ s →
      ∀ m n, prod.lift (num z s m) (num z s n) ≫ f = num z s (m + n) :=
  ⟨parameter ev exp it (𝟙 N) s, numeralPoint⟩

end Arche.Recursion
