import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Int.Defs
import Arche.Lessons.TopologyTests

/-! M013. Use precisely Smith's product rule as the condition for being an
arrow. Composition, equality and both identities are those of functions. -/

namespace Arche.RoundTrips
open scoped Topology

variable {G H : Type*} [Group G] [Group H]

def write (n : ℤ) := (n, 2 * n)
def readSlip (p : ℤ × ℤ) := p.2 - p.1

theorem writerAdds (a b : ℤ) : write (a + b) = write a + write b := by
  refine Prod.ext rfl ?_
  change 2 * (a + b) = 2 * a + 2 * b
  omega

theorem readerAdds (p q : ℤ × ℤ) : readSlip (p + q) = readSlip p + readSlip q := by
  change p.2 + q.2 - (p.1 + q.1) = p.2 - p.1 + (q.2 - q.1)
  omega

/-- Try an integer, then allow an arbitrary slip as input. -/
theorem slips : (∀ a b, write (a + b) = write a + write b) ∧
    (∀ p q, readSlip (p + q) = readSlip p + readSlip q) ∧
    write 4 = (4, 8) ∧ readSlip (4, 8) = 4 ∧ readSlip ∘ write = id ∧
    readSlip (4, 7) = 3 ∧ write 3 = (3, 6) ∧ write ∘ readSlip ≠ id := by
  have recover (n : ℤ) : readSlip (write n) = n := by
    change 2 * n - n = n
    omega
  have reading : readSlip (4, 7) = 3 := rfl
  have recording : write 3 = (3, 6) := rfl
  have fails : write ∘ readSlip ≠ id := by
    intro e
    have impossible := congrFun e (4, 7)
    change write (readSlip (4, 7)) = (4, 7) at impossible
    rw [reading, recording] at impossible
    exact (by decide : ((3, 6) : ℤ × ℤ) ≠ (4, 7)) impossible
  exact ⟨writerAdds, readerAdds, rfl, rfl, funext recover, reading, recording, fails⟩

/-- Smith, Theorem 2(1). The product rule for f is used inside g. -/
theorem composite {K : Type*} [Group K] (f : G → H) (g : H → K)
    (F : ∀ a b, f (a * b) = f a * f b) (D : ∀ a b, g (a * b) = g a * g b) :
    ∀ a b, (g ∘ f) (a * b) = (g ∘ f) a * (g ∘ f) b := by
  intro a b
  calc
    g (f (a * b)) = g (f a * f b) := congrArg g (F a b)
    _ = g (f a) * g (f b) := D _ _

/-- Part 2 is the underlying assertion about functions. -/
theorem regroup {A B C D : Type*} (f : A → B) (g : B → C) (h : C → D) :
    h ∘ (g ∘ f) = (h ∘ g) ∘ f := by
  funext a
  exact Eq.refl (h (g (f a)))

/-- Part 3. Inserting an identity works for every underlying function. -/
theorem idle {B : Type*} (f : G → B) :
    (∀ a b : G, id (a * b) = id a * id b) ∧ f ∘ id = f ∧ id ∘ f = f :=
  ⟨fun a b => Eq.refl (a * b), funext fun a => Eq.refl (f a), funext fun a => Eq.refl (f a)⟩

/-- Insert both round trips. No algebraic law beyond the product rule enters here. -/
theorem inverseRule {X Y : Type*} [Mul X] [Mul Y] (f : X → Y) (r : Y → X)
    (mul : ∀ a b, f (a * b) = f a * f b)
    (back : ∀ a, r (f a) = a) (out : ∀ x, f (r x) = x) (x y : Y) :
    r (x * y) = r x * r y := by
  calc
    r (x * y) = r (f (r x) * f (r y)) := congrArg r (congrArg₂ (· * ·) (out x).symm (out y).symm)
    _ = r (f (r x * r y)) := congrArg r (mul (r x) (r y)).symm
    _ = r x * r y := back _

/-- Smith, Theorem 4, with the function argument in each direction expanded. -/
theorem reversible (f : G → H) (mul : ∀ a b, f (a * b) = f a * f b) :
    Function.Bijective f ↔ ∃ r : H → G, (∀ x y, r (x * y) = r x * r y) ∧
      r ∘ f = id ∧ f ∘ r = id := by
  constructor
  · intro bij
    choose r out using bij.2
    have back (a) : r (f a) = a := bij.1 (out _)
    exact ⟨r, inverseRule f r mul back out, funext back, funext out⟩
  · rintro ⟨r, _, back, out⟩
    constructor
    · intro a b eq
      calc
        a = r (f a) := (congrFun back a).symm
        _ = r (f b) := congrArg r eq
        _ = b := congrFun back b
    · intro x
      exact ⟨r x, congrFun out x⟩

/-- Translation is invertible on the underlying set. Test addition at zero twice. -/
theorem shift : Function.Bijective (fun n : ℤ => n + 1) ∧
    ¬ (∀ a b : ℤ, (a + b) + 1 = (a + 1) + (b + 1)) := by
  have back (n : ℤ) : n + 1 - 1 = n := by omega
  have out (n : ℤ) : n - 1 + 1 = n := by omega
  refine ⟨⟨?_, fun n => ⟨n - 1, out n⟩⟩, ?_⟩
  · intro a b eq
    exact (back a).symm.trans ((congrArg (fun n : ℤ => n - 1) eq).trans (back b))
  · intro h
    exact (by decide : (1 : ℤ) ≠ 2) (h 0 0)

/-- D is discrete (bottom), I indiscrete (top), false labels 0 and true labels 1.
The singleton in the reverse test separates 0 from 1. -/
theorem spaces : Function.Bijective (@id Bool) ∧ Continuous[⊥, ⊤] (@id Bool) ∧
    ¬ (∃ r : Bool → Bool, Continuous[⊤, ⊥] r ∧ r ∘ id = id ∧ id ∘ r = id) := by
  have forward : Continuous[⊥, ⊤] (@id Bool) := by
    apply continuous_def.mpr
    intro V hV
    rcases (TopologicalSpace.isOpen_top_iff _).mp hV with empty | full
    · rw [empty, Set.preimage_empty]
      exact isOpen_empty
    · rw [full, Set.preimage_univ]
      exact isOpen_univ
  refine ⟨Function.bijective_id, forward, ?_⟩
  rintro ⟨r, hr, back, _⟩
  have zero : r false = false := congrFun back false
  have one : r true = true := congrFun back true
  exact Arche.TopologyTests.cannotSeparate r false true (isOpen_discrete {false})
    zero (by simp [one]) hr

def keep (p : ℤ × ℤ) := (p.1, readSlip p)
def restore (p : ℤ × ℤ) := (p.1, p.1 + p.2)

/-- A second coordinate can be recovered once the first entry is retained. -/
theorem repair : (∀ p q, keep (p + q) = keep p + keep q) ∧
    (∀ p q, restore (p + q) = restore p + restore q) ∧
    restore ∘ keep = id ∧ keep ∘ restore = id ∧
    keep (4, 7) = (4, 3) ∧ keep (3, 6) = (3, 3) ∧ keep (4, 7) ≠ keep (3, 6) := by
  have first (p q : ℤ × ℤ) : keep (p + q) = keep p + keep q :=
    Prod.ext rfl (readerAdds p q)
  have second (p q : ℤ × ℤ) : restore (p + q) = restore p + restore q := by
    refine Prod.ext rfl ?_
    change p.1 + q.1 + (p.2 + q.2) = p.1 + p.2 + (q.1 + q.2)
    omega
  have back : restore ∘ keep = id := by
    funext p
    refine Prod.ext rfl ?_
    change p.1 + (p.2 - p.1) = p.2
    omega
  have out : keep ∘ restore = id := by
    funext p
    refine Prod.ext rfl ?_
    change p.1 + p.2 - p.1 = p.2
    omega
  exact ⟨first, second, back, out, rfl, rfl, by decide⟩

end Arche.RoundTrips
