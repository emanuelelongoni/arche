import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Ring.Int.Parity
import Arche.Lessons.First.W2Closure.PolInv
import Arche.Developments.ReasonForEveryNo.Claim1
import Arche.Developments.ReasonForEveryNo.Claim3

set_option autoImplicit false

namespace Arche.Drills.Items.ReasonForEveryNo
open Arche.Lessons.UniversalAlgebra.Free
open Arche.Lessons.First.W2Laws.Clone
open Arche.Lessons.First.W2Closure.PolInv
open Arche.Developments.ReasonForEveryNo.Claim1 (only composed_preserve)
open Arche.Developments.ReasonForEveryNo.Claim3 (window)

/-!
Certificates for the drills of
`library/drills/dev.alg.closure.pol-inv.a-reason-for-every-no.yaml`.

`{0,1}` is `Fin 2`, where the sum is the sum modulo `2`. `Op A n` is the type of the operations on `A`
with `n` places, and `Preserves f ρ` says: whenever `n` rows belong to `ρ`, so does the row that one
gets by applying `f` to each column.
-/

/-! ### Apply it to the columns -/

/-- On a finite set of rows with entries in `{0,1}` one can try all choices of rows. -/
instance {n k : ℕ} (f : Op (Fin 2) n) (S : Finset (Fin k → Fin 2)) :
    Decidable (Preserves f (S : Set (Fin k → Fin 2))) :=
  decidable_of_iff (∀ r : Fin n → Fin k → Fin 2, (∀ i, r i ∈ S) → (fun j => f fun i => r i j) ∈ S)
    (by simp only [Preserves, Finset.mem_coe])

/-- The three rows `(0,0)`, `(0,1)`, `(1,0)`. -/
def three : Finset (Fin 2 → Fin 2) := {![0, 0], ![0, 1], ![1, 0]}

/-- The value that at least two of `x`, `y`, `z` have. -/
def most (x y z : Fin 2) : Fin 2 := if x = y then x else z

/-- Drill `dev.alg.closure.pol-inv.a-reason-for-every-no/never-both`. The operations 0, 3 and 4 preserve
the three rows and 1, 2 and 5 do not. Then the reasons: only the row `(1,1)` is missing, the larger
number and the sum make it from `(0,1)` and `(1,0)`, and "not" from `(0,0)`; the smaller number is `1`
only if both are, and gives one of the two rows or `(0,0)`; and if the majority of three rows gives
`(1,1)`, then one of these rows is `(1,1)`. -/
theorem never_both :
    (Preserves (fun a => min (a 0) (a 1) : Op (Fin 2) 2) (three : Set (Fin 2 → Fin 2)) ∧
      ¬ Preserves (fun a => max (a 0) (a 1) : Op (Fin 2) 2) (three : Set (Fin 2 → Fin 2)) ∧
      ¬ Preserves (fun a => 1 - a 0 : Op (Fin 2) 1) (three : Set (Fin 2 → Fin 2)) ∧
      Preserves (fun _ => 0 : Op (Fin 2) 1) (three : Set (Fin 2 → Fin 2)) ∧
      Preserves (fun a => most (a 0) (a 1) (a 2) : Op (Fin 2) 3) (three : Set (Fin 2 → Fin 2)) ∧
      ¬ Preserves (fun a => a 0 + a 1 : Op (Fin 2) 2) (three : Set (Fin 2 → Fin 2))) ∧
    (∀ (a : Fin 3 → Fin 2) (v : Fin 2),
      v = most (a 0) (a 1) (a 2) ↔ 2 ≤ (Finset.univ.filter fun i => a i = v).card) ∧
    (∀ r : Fin 2 → Fin 2, r ∉ three ↔ r = ![1, 1]) ∧
    ((fun j => max ((![0, 1] : Fin 2 → Fin 2) j) ((![1, 0] : Fin 2 → Fin 2) j)) = ![1, 1] ∧
      (fun j => (![0, 1] : Fin 2 → Fin 2) j + (![1, 0] : Fin 2 → Fin 2) j) = ![1, 1] ∧
      (fun j => 1 - (![0, 0] : Fin 2 → Fin 2) j) = ![1, 1]) ∧
    ((∀ x y : Fin 2, min x y = 1 ↔ x = 1 ∧ y = 1) ∧
      ∀ r ∈ three, ∀ s ∈ three, (fun j => min (r j) (s j)) = r ∨ (fun j => min (r j) (s j)) = s ∨
        (fun j => min (r j) (s j)) = ![0, 0]) ∧
    ∀ r : Fin 3 → Fin 2 → Fin 2, 2 ≤ (Finset.univ.filter fun i => r i 0 = 1).card →
      2 ≤ (Finset.univ.filter fun i => r i 1 = 1).card → ∃ i, r i 0 = 1 ∧ r i 1 = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- Drill `dev.alg.closure.pol-inv.a-reason-for-every-no/maps-of-three`. The numbers `12`, `10`, `6`, of
`27` maps. Then the reasons: the first property restricts only `f 0` and `f 1`, to two values each; of
the growing lists three have one value, six have two and one has three, namely `0, 1, 2`; and the third
property says that `f` is a permutation. -/
theorem maps_of_three :
    (Nat.card (Fin 3 → Fin 3) = 27 ∧
      {f : Fin 3 → Fin 3 | ∀ x, x = 0 ∨ x = 1 → f x = 0 ∨ f x = 1}.ncard = 12 ∧
      {f : Fin 3 → Fin 3 | ∀ x y, x ≤ y → f x ≤ f y}.ncard = 10 ∧
      {f : Fin 3 → Fin 3 | ∀ x y, x ≠ y → f x ≠ f y}.ncard = 6) ∧
    ((∀ f : Fin 3 → Fin 3, (∀ x, x = 0 ∨ x = 1 → f x = 0 ∨ f x = 1) ↔
        (f 0 = 0 ∨ f 0 = 1) ∧ (f 1 = 0 ∨ f 1 = 1)) ∧ 2 * 2 * 3 = 12) ∧
    (∀ m, (Finset.univ.filter fun f : Fin 3 → Fin 3 =>
        (∀ x y, x ≤ y → f x ≤ f y) ∧ (Finset.univ.image f).card = m + 1).card =
          if m = 0 then 3 else if m = 1 then 6 else if m = 2 then 1 else 0) ∧
    (∀ f : Fin 3 → Fin 3, ((∀ x y, x ≤ y → f x ≤ f y) ∧ (Finset.univ.image f).card = 3) ↔
      f = ![0, 1, 2]) ∧
    ∀ f : Fin 3 → Fin 3, (∀ x y, x ≠ y → f x ≠ f y) ↔ Function.Bijective f := by
  have count : ∀ (P : (Fin 3 → Fin 3) → Prop) [DecidablePred P],
      {f | P f}.ncard = (Finset.univ.filter P).card := fun P _ => by
    rw [← Set.ncard_coe_finset, Finset.coe_filter_univ]
  refine ⟨⟨by simp, (count _).trans (by decide), (count _).trans (by decide),
    (count _).trans (by decide)⟩, by decide, fun m => ?_, by decide, fun f => ?_⟩
  · rcases Nat.lt_or_ge m 3 with h | h
    · interval_cases m <;> decide
    · rw [Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun f _ hf => ?_)]
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      · have := (Finset.univ.image f).card_le_univ
        rw [hf.2, Fintype.card_fin] at this
        omega
  · rw [← Finite.injective_iff_bijective]
    exact ⟨fun h x y e => by_contra fun n => h x y n e, fun h x y n => h.ne n⟩

/-! ### The list that is a reason -/

/-- What is composed from one given operation `h` and the projections, with `n` places. -/
abbrev built {m : ℕ} (h : Op (Fin 2) m) (n : ℕ) : Set (Op (Fin 2) n) := termOps (only h) n

/-- The set `{0,1}` with no given operation. -/
def bare : Alg ⟨Empty, Empty.elim⟩ := ⟨Fin 2, fun c => c.elim⟩

/-- What is composed from nothing but the projections, with `n` places. -/
abbrev fromNothing (n : ℕ) : Set (Op (Fin 2) n) := termOps bare n

/-- A finite list that contains the projections and does not grow under `h` contains all that is
composed from `h`. -/
theorem built_subset {m n : ℕ} {h : Op (Fin 2) m} (S : Finset (Op (Fin 2) n))
    (hp : ∀ i, (fun a => a i) ∈ S)
    (hS : ∀ f : Fin m → Op (Fin 2) n, (∀ i, f i ∈ S) → (fun a => h fun i => f i a) ∈ S) :
    ∀ f ∈ built h n, f ∈ S := by
  rintro _ ⟨-, t, rfl⟩
  induction t with
  | var i => exact hp i
  | app c t ih => exact hS (fun i => termOp (only h) (t i)) ih

theorem proj_built {m n : ℕ} (h : Op (Fin 2) m) (i : Fin n) : (fun a => a i) ∈ built h n :=
  (isClone_termOps (only h)).proj_mem n i

theorem comp_built {m n : ℕ} {h : Op (Fin 2) m} (hn : 1 ≤ n) (f : Fin m → Op (Fin 2) n)
    (hf : ∀ i, f i ∈ built h n) : (fun a => h fun i => f i a) ∈ built h n := by
  choose _ t ht using hf
  exact ⟨hn, .app () t, by simp only [ht]; rfl⟩

/-- An operation with two places as a row, `f(0,0), f(0,1), f(1,0), f(1,1)`. -/
def row (f : Op (Fin 2) 2) : Fin 4 → Fin 2 := ![f ![0, 0], f ![0, 1], f ![1, 0], f ![1, 1]]

/-- The operations "the smaller of two" and "not". -/
def meet : Op (Fin 2) 2 := fun a => min (a 0) (a 1)
def neg : Op (Fin 2) 1 := fun a => 1 - a 0

/-- Drill `dev.alg.closure.pol-inv.a-reason-for-every-no/rows-of-the-list`. The numbers of rows are `2`,
`3`, `4`. Then the operations: `x`, `y`; `x`, `y`, `x ∧ y`; `x`, `y`, `1 - x`, `1 - y`; and different
operations have different rows. -/
theorem rows_of_the_list :
    ((row '' fromNothing 2).ncard = 2 ∧ (row '' built meet 2).ncard = 3 ∧
      (row '' built neg 2).ncard = 4) ∧
    fromNothing 2 = {fun a => a 0, fun a => a 1} ∧
    built meet 2 = {fun a => a 0, fun a => a 1, fun a => min (a 0) (a 1)} ∧
    built neg 2 = {fun a => a 0, fun a => a 1, fun a => 1 - a 0, fun a => 1 - a 1} ∧
    Function.Injective row := by
  have h1 : fromNothing 2 =
      (({fun a => a 0, fun a => a 1} : Finset (Op (Fin 2) 2)) : Set (Op (Fin 2) 2)) := by
    apply Set.Subset.antisymm
    · rintro _ ⟨-, t, rfl⟩
      cases t with
      | var i =>
        match i with
        | 0 => exact Finset.mem_coe.2 (Finset.mem_insert_self _ _)
        | 1 => exact Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      | app c => exact c.elim
    · intro f hf
      simp only [Finset.coe_insert, Finset.coe_singleton] at hf
      rcases hf with rfl | rfl
      exacts [(isClone_termOps bare).proj_mem 2 0, (isClone_termOps bare).proj_mem 2 1]
  have h2 : built meet 2 = (({fun a => a 0, fun a => a 1, fun a => min (a 0) (a 1)} :
      Finset (Op (Fin 2) 2)) : Set (Op (Fin 2) 2)) := by
    apply Set.Subset.antisymm
    · refine fun f hf => built_subset _ (by decide) (fun p hp => ?_) f hf
      have pairs : ∀ p ∈ ({fun a => a 0, fun a => a 1, fun a => min (a 0) (a 1)} :
          Finset (Op (Fin 2) 2)), ∀ q ∈ ({fun a => a 0, fun a => a 1, fun a => min (a 0) (a 1)} :
          Finset (Op (Fin 2) 2)), (fun a => min (p a) (q a)) ∈
            ({fun a => a 0, fun a => a 1, fun a => min (a 0) (a 1)} : Finset (Op (Fin 2) 2)) := by
        decide
      exact pairs _ (hp 0) _ (hp 1)
    · intro f hf
      simp only [Finset.coe_insert, Finset.coe_singleton] at hf
      rcases hf with rfl | rfl | rfl
      exacts [proj_built _ 0, proj_built _ 1,
        comp_built (h := meet) (by decide) (fun i a => a i) fun i => proj_built _ i]
  have h3 : built neg 2 = (({fun a => a 0, fun a => a 1, fun a => 1 - a 0, fun a => 1 - a 1} :
      Finset (Op (Fin 2) 2)) : Set (Op (Fin 2) 2)) := by
    apply Set.Subset.antisymm
    · refine fun f hf => built_subset _ (by decide) (fun p hp => ?_) f hf
      have each : ∀ p ∈ ({fun a => a 0, fun a => a 1, fun a => 1 - a 0, fun a => 1 - a 1} :
          Finset (Op (Fin 2) 2)), (fun a => 1 - p a) ∈
            ({fun a => a 0, fun a => a 1, fun a => 1 - a 0, fun a => 1 - a 1} :
              Finset (Op (Fin 2) 2)) := by decide
      exact each _ (hp 0)
    · intro f hf
      simp only [Finset.coe_insert, Finset.coe_singleton] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [proj_built _ 0, proj_built _ 1,
        comp_built (h := neg) (by decide) (fun _ a => a 0) fun _ => proj_built _ 0,
        comp_built (h := neg) (by decide) (fun _ a => a 1) fun _ => proj_built _ 1]
  refine ⟨⟨?_, ?_, ?_⟩, h1.trans (by push_cast; rfl), h2.trans (by push_cast; rfl),
    h3.trans (by push_cast; rfl), ?_⟩
  · rw [h1, ← Finset.coe_image, Set.ncard_coe_finset]
    decide
  · rw [h2, ← Finset.coe_image, Set.ncard_coe_finset]
    decide
  · rw [h3, ← Finset.coe_image, Set.ncard_coe_finset]
    decide
  · intro f f' h
    have h0 : f ![0, 0] = f' ![0, 0] := congrFun h 0
    have h1 : f ![0, 1] = f' ![0, 1] := congrFun h 1
    have h2 : f ![1, 0] = f' ![1, 0] := congrFun h 2
    have h3 : f ![1, 1] = f' ![1, 1] := congrFun h 3
    funext a
    have : a = ![0, 0] ∨ a = ![0, 1] ∨ a = ![1, 0] ∨ a = ![1, 1] := by revert a; decide
    rcases this with rfl | rfl | rfl | rfl <;> assumption

/-- The given operation `x + y + z` modulo `2`. -/
def g : Op (Fin 2) 3 := fun a => a 0 + a 1 + a 2

/-- The five sets of rows. -/
def zeroRow : Finset (Fin 1 → Fin 2) := {![0]}
def ordered : Finset (Fin 2 → Fin 2) := Finset.univ.filter fun r => r 0 ≤ r 1
def evenRows : Finset (Fin 3 → Fin 2) := Finset.univ.filter fun r => r 0 + r 1 + r 2 = 0
def differentRows : Finset (Fin 2 → Fin 2) := Finset.univ.filter fun r => r 0 ≠ r 1
def allRows : Finset (Fin 2 → Fin 2) := Finset.univ

/-- The set of rows shows that `x ∧ y` cannot be composed from `g`: `g` preserves it and `∧` does not. -/
def Shows {k : ℕ} (S : Finset (Fin k → Fin 2)) : Prop :=
  Preserves g (S : Set (Fin k → Fin 2)) ∧ ¬ Preserves meet (S : Set (Fin k → Fin 2))

/-- Drill `dev.alg.closure.pol-inv.a-reason-for-every-no/which-is-a-reason`. The sets 2 and 3 are
reasons, and 0, 1 and 4 are not. Then: a reason does show that `∧` is not composed from `g`; the set 0
is preserved by both, the set 4 by every operation, and the set 1 not by `g`; the rows of the
explanation; and if in three rows the two entries differ, then the two sums, as whole numbers, differ by
an odd number. -/
theorem which_is_a_reason :
    (¬ Shows zeroRow ∧ ¬ Shows ordered ∧ Shows evenRows ∧ Shows differentRows ∧ ¬ Shows allRows) ∧
    ((∀ (k : ℕ) (S : Finset (Fin k → Fin 2)), Shows S → meet ∉ built g 2) ∧ meet ∉ built g 2) ∧
    ((Preserves g (zeroRow : Set (Fin 1 → Fin 2)) ∧ Preserves meet (zeroRow : Set (Fin 1 → Fin 2))) ∧
      (∀ (n : ℕ) (f : Op (Fin 2) n), Preserves f (allRows : Set (Fin 2 → Fin 2))) ∧
      ¬ Preserves g (ordered : Set (Fin 2 → Fin 2))) ∧
    ((![1, 1, 0] ∈ evenRows ∧ ![1, 0, 1] ∈ evenRows ∧ ![1, 0, 0] ∉ evenRows ∧
        (fun j => min ((![1, 1, 0] : Fin 3 → Fin 2) j) ((![1, 0, 1] : Fin 3 → Fin 2) j)) =
          ![1, 0, 0]) ∧
      (![0, 1] ∈ differentRows ∧ ![1, 0] ∈ differentRows ∧ ![0, 0] ∉ differentRows ∧
        (fun j => min ((![0, 1] : Fin 2 → Fin 2) j) ((![1, 0] : Fin 2 → Fin 2) j)) = ![0, 0]) ∧
      (![0, 0] ∈ ordered ∧ ![0, 1] ∈ ordered ∧ ![1, 1] ∈ ordered ∧ ![1, 0] ∉ ordered ∧
        (fun j => (![0, 1] : Fin 2 → Fin 2) j + (![0, 1] : Fin 2 → Fin 2) j +
          (![1, 1] : Fin 2 → Fin 2) j) = ![1, 1] ∧
        (fun j => (![0, 0] : Fin 2 → Fin 2) j + (![0, 1] : Fin 2 → Fin 2) j +
          (![1, 1] : Fin 2 → Fin 2) j) = ![1, 0])) ∧
    ∀ r : Fin 3 → Fin 2 → Fin 2, (∀ i, r i 0 ≠ r i 1) →
      Odd (∑ i, ((r i 0 : ℕ) : ℤ) - ∑ i, ((r i 1 : ℕ) : ℤ)) := by
  have even : Preserves g (evenRows : Set (Fin 3 → Fin 2)) := fun r hr => by
    have m : ∀ r : Fin 3 → Fin 2, r ∈ (evenRows : Set (Fin 3 → Fin 2)) ↔ r 0 + r 1 + r 2 = 0 :=
      fun r => by simp [evenRows]
    simp only [m] at hr ⊢
    change (r 0 0 + r 1 0 + r 2 0) + (r 0 1 + r 1 1 + r 2 1) + (r 0 2 + r 1 2 + r 2 2) = 0
    have e : (r 0 0 + r 1 0 + r 2 0) + (r 0 1 + r 1 1 + r 2 1) + (r 0 2 + r 1 2 + r 2 2) =
        (r 0 0 + r 0 1 + r 0 2) + (r 1 0 + r 1 1 + r 1 2) + (r 2 0 + r 2 1 + r 2 2) := by abel
    rw [e, hr 0, hr 1, hr 2]
    rfl
  have s2 : Shows evenRows := ⟨even, by decide⟩
  have no : ∀ (k : ℕ) (S : Finset (Fin k → Fin 2)), Shows S → meet ∉ built g 2 :=
    fun k S hS h => hS.2 (composed_preserve (A := only g) (fun _ => hS.1) _ h)
  refine ⟨⟨fun h => h.2 (by decide), fun h => absurd h.1 (by decide), s2, ⟨by decide, by decide⟩,
    fun h => h.2 (by decide)⟩, ⟨no, no 3 _ s2⟩, ⟨⟨by decide, by decide⟩, fun n f r _ => ?_,
    by decide⟩, by decide, by decide⟩
  exact Finset.mem_coe.2 (Finset.mem_univ _)

/-! ### Through a window -/

/-- Drill `dev.alg.closure.pol-inv.a-reason-for-every-no/doubling`. The answer is no. Then the reasons,
for every map `h` in the place of `a ↦ 2a`: some map that moves only finitely many numbers agrees with
`h` on the entries of a given row, so `h` preserves the relation too. -/
theorem doubling :
    (¬ ∃ (k : ℕ) (ρ : Set (Fin k → ℕ)),
      (∀ f : ℕ → ℕ, {a | f a ≠ a}.Finite → ∀ r ∈ ρ, (fun j => f (r j)) ∈ ρ) ∧
      ¬ ∀ r ∈ ρ, (fun j => 2 * r j) ∈ ρ) ∧
    (∀ (h : ℕ → ℕ) (k : ℕ) (r : Fin k → ℕ),
      ∃ f : ℕ → ℕ, {a | f a ≠ a}.Finite ∧ ∀ j, f (r j) = h (r j)) ∧
    ∀ (h : ℕ → ℕ) (k : ℕ) (ρ : Set (Fin k → ℕ)),
      (∀ f : ℕ → ℕ, {a | f a ≠ a}.Finite → ∀ r ∈ ρ, (fun j => f (r j)) ∈ ρ) →
      ∀ r ∈ ρ, (fun j => h (r j)) ∈ ρ := by
  have key : ∀ (h : ℕ → ℕ) (k : ℕ) (ρ : Set (Fin k → ℕ)),
      (∀ f : ℕ → ℕ, {a | f a ≠ a}.Finite → ∀ r ∈ ρ, (fun j => f (r j)) ∈ ρ) →
      ∀ r ∈ ρ, (fun j => h (r j)) ∈ ρ := fun h k ρ hρ r hr => by
    obtain ⟨f, hf, e⟩ := window h r
    simpa only [e] using hρ f hf r hr
  exact ⟨fun ⟨k, ρ, h, n⟩ => n (key (2 * ·) k ρ h), fun h k r => window h r, key⟩

/-- For any finitely many numbers there is one `c` such that `h` adds `c` to each of them. -/
def LooksLikeAShift (h : ℤ → ℤ) : Prop :=
  ∀ (k : ℕ) (a : Fin k → ℤ), ∃ c, ∀ i, h (a i) = a i + c

/-- Drill `dev.alg.closure.pol-inv.a-reason-for-every-no/seen-as-a-shift`. The maps 0 and 4 look like a
shift, and 1, 2 and 3 do not. Then: exactly the shifts look like a shift, it is enough to look at the
pairs `0, a`, and for the maps 1, 2 and 3 already the numbers `0` and `1` need different `c`. -/
theorem seen_as_a_shift :
    (LooksLikeAShift (fun a => a + 5) ∧ ¬ LooksLikeAShift (fun a => -a) ∧
      ¬ LooksLikeAShift (fun a => 2 * a) ∧ ¬ LooksLikeAShift (fun _ => 0) ∧
      LooksLikeAShift (fun a => a)) ∧
    (∀ h : ℤ → ℤ, LooksLikeAShift h ↔ ∃ c, ∀ a, h a = a + c) ∧
    (∀ h : ℤ → ℤ, LooksLikeAShift h ↔ ∀ a, ∃ c, h 0 = 0 + c ∧ h a = a + c) ∧
    ((¬ ∃ c : ℤ, -0 = 0 + c ∧ -1 = 1 + c) ∧ (¬ ∃ c : ℤ, 2 * 0 = 0 + c ∧ 2 * 1 = 1 + c) ∧
      ¬ ∃ c : ℤ, 0 = 0 + c ∧ 0 = 1 + c) := by
  have pairs : ∀ h : ℤ → ℤ, LooksLikeAShift h → ∀ a, ∃ c, h 0 = 0 + c ∧ h a = a + c := fun h H a => by
    obtain ⟨c, hc⟩ := H 2 ![0, a]
    exact ⟨c, hc 0, hc 1⟩
  have shift : ∀ h : ℤ → ℤ, (∀ a, ∃ c, h 0 = 0 + c ∧ h a = a + c) → ∃ c, ∀ a, h a = a + c :=
    fun h H => ⟨h 0, fun a => by
      obtain ⟨c, h0, ha⟩ := H a
      rw [ha, h0, zero_add]⟩
  have looks : ∀ h : ℤ → ℤ, (∃ c, ∀ a, h a = a + c) → LooksLikeAShift h :=
    fun h ⟨c, hc⟩ k a => ⟨c, fun i => hc (a i)⟩
  have n1 : ¬ ∃ c : ℤ, -0 = 0 + c ∧ -1 = 1 + c := by rintro ⟨c, h0, h1⟩; omega
  have n2 : ¬ ∃ c : ℤ, 2 * 0 = 0 + c ∧ 2 * 1 = 1 + c := by rintro ⟨c, h0, h1⟩; omega
  have n3 : ¬ ∃ c : ℤ, 0 = 0 + c ∧ 0 = 1 + c := by rintro ⟨c, h0, h1⟩; omega
  exact ⟨⟨looks _ ⟨5, fun _ => rfl⟩, fun h => n1 (pairs _ h 1), fun h => n2 (pairs _ h 1),
    fun h => n3 (pairs _ h 1), looks _ ⟨0, fun a => (add_zero a).symm⟩⟩,
    fun h => ⟨fun H => shift h (pairs h H), looks h⟩,
    fun h => ⟨pairs h, fun H => looks h (shift h H)⟩, n1, n2, n3⟩

end Arche.Drills.Items.ReasonForEveryNo
