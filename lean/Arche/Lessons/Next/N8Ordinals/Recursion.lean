import Mathlib.Order.WellFounded
import Mathlib.Order.UpperLower.Basic
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Tactic

/-! Recursion along a well-ordered set, by joining all correct functions on initial parts. -/

namespace Arche.Lessons.Next.N8Ordinals.Recursion
open Set

variable {W Y : Type*} [LinearOrder W] [WellFoundedLT W]

/-- A function `h` on the initial part `A` is correct if `h(w) = G(w, h|_{W_{<w}})` for all
`w ∈ A`. -/
def Correct (G : (w : W) → (Iio w → Y) → Y) (A : Set W) (hA : IsLowerSet A) (h : A → Y) : Prop :=
  ∀ w : A, h w = G w fun v => h ⟨v, hA v.2.le w.2⟩

variable {G : (w : W) → (Iio w → Y) → Y}

/-- Step 1. Two correct functions agree wherever both are defined. -/
theorem agree {A B : Set W} {hA : IsLowerSet A} {hB : IsLowerSet B} {h : A → Y} {k : B → Y}
    (ch : Correct G A hA h) (ck : Correct G B hB k) (w : W) (a : w ∈ A) (b : w ∈ B) :
    h ⟨w, a⟩ = k ⟨w, b⟩ := by
  by_contra ne
  -- the least element at which they differ
  obtain ⟨m, ⟨ma, mb, mne⟩, least⟩ := (wellFounded_lt (α := W)).has_min
    {w | ∃ (a : w ∈ A) (b : w ∈ B), h ⟨w, a⟩ ≠ k ⟨w, b⟩} ⟨w, a, b, ne⟩
  -- before it they agree
  have before : (fun v : Iio m => h ⟨v, hA v.2.le ma⟩) = fun v : Iio m => k ⟨v, hB v.2.le mb⟩ := by
    funext v
    by_contra d
    exact least v ⟨_, _, d⟩ v.2
  -- so the rule gives both the same value
  exact mne (by rw [ch ⟨m, ma⟩, ck ⟨m, mb⟩]; exact congrArg (G m) before)

/-- Correct functions on `W_{<v} ∪ {v}`, one for each `v ∈ A`, fit together to one correct function
on `A`. -/
theorem join (A : Set W) (hA : IsLowerSet A)
    (H : ∀ v ∈ A, ∃ h : Iic v → Y, Correct G (Iic v) (IsLowerSet.Iic v) h) :
    ∃ h : A → Y, Correct G A hA h := by
  choose h c using H
  refine ⟨fun v => h v v.2 ⟨v, le_rfl⟩, fun w => ?_⟩
  refine (c w w.2 ⟨w, le_rfl⟩).trans (congrArg (G w) ?_)
  funext v
  exact agree (c w w.2) (c v (hA v.2.le w.2)) v _ _

omit [WellFoundedLT W] in
/-- Step 2, the longer beginning: a correct function on `W_{<w}` gets the value `G(w,h)` at `w`. -/
theorem extend (w : W) (h : Iio w → Y) (c : Correct G (Iio w) (IsLowerSet.Iio w) h) :
    ∃ k : Iic w → Y, Correct G (Iic w) (IsLowerSet.Iic w) k := by
  classical
  refine ⟨fun v => if l : v.1 < w then h ⟨v, l⟩ else G w h, fun v => ?_⟩
  obtain ⟨v, hv⟩ := v
  rcases (mem_Iic.mp hv).lt_or_eq with l | rfl
  · simp only [l, dite_true]
    rw [c ⟨v, l⟩]
    congr 1
    funext u
    have : u.1 < w := lt_trans u.2 l
    simp [this]
  · simp only [lt_irrefl, dite_false]
    congr 1
    funext u
    have : u.1 < v := u.2
    simp [this]

/-- Step 2. For every `w` there is a correct function on `W_{<w} ∪ {w}`. -/
theorem beginnings (w : W) :
    ∃ h : Iic w → Y, Correct G (Iic w) (IsLowerSet.Iic w) h := by
  by_contra no
  obtain ⟨m, hm, least⟩ := (wellFounded_lt (α := W)).has_min
    {w | ¬ ∃ h : Iic w → Y, Correct G (Iic w) (IsLowerSet.Iic w) h} ⟨w, no⟩
  obtain ⟨h, c⟩ := join (G := G) (Iio m) (IsLowerSet.Iio m)
    fun v hv => not_not.mp fun n => least v n hv
  exact hm (extend m h c)

/-- `logic.ordinals.recursion.proof`: for a well-ordered set `W`, a set `Y` and a rule `G` that
gives an element of `Y` for each `w` and each function `W_{<w} → Y`, there is exactly one
`f : W → Y` with `f(w) = G(w, f|_{W_{<w}})` for all `w`. -/
theorem recursion (G : (w : W) → (Iio w → Y) → Y) :
    ∃! f : W → Y, ∀ w, f w = G w fun v : Iio w => f v := by
  obtain ⟨h, c⟩ := join (G := G) univ isLowerSet_univ fun v _ => beginnings v
  refine ⟨fun w => h ⟨w, mem_univ w⟩, fun w => c ⟨w, mem_univ w⟩, fun f hf => ?_⟩
  funext w
  have cf : Correct G univ isLowerSet_univ (fun v => f v) := fun v => hf v
  exact agree cf c w (mem_univ w) (mem_univ w)

/-- The rule of the example in the statement: `0`, `1`, then the sum of the last two values. -/
def fibRule : (n : ℕ) → (Iio n → ℕ) → ℕ
  | 0, _ => 0
  | 1, _ => 1
  | n + 2, h => h ⟨n + 1, by simp⟩ + h ⟨n, by simp⟩

/-- The example in the statement: the one function that the rule gives is the Fibonacci sequence. -/
theorem fibonacci (f : ℕ → ℕ) (hf : ∀ n, f n = fibRule n fun v : Iio n => f v) : f = Nat.fib := by
  refine (recursion fibRule).unique hf fun n => ?_
  match n with
  | 0 => rfl
  | 1 => rfl
  | n + 2 => simp [fibRule, Nat.fib_add_two, add_comm]

end Arche.Lessons.Next.N8Ordinals.Recursion
