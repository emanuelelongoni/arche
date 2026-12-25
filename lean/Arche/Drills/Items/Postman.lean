import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.Postman

/-!
Certificates for the drills of `library/drills/dev.set.numbers.recursion.postman.yaml`.

A set of numbers with a first element and a next one for each element is given by a set `S` in a larger
type `X` (integers, natural or rational numbers), the first element `e`, and a map `t : X → X` that
sends `S` to `S`. Only the values of `t` on `S` matter.
-/

section Postulates

variable {X : Type*}

/-- "Nothing left over": the whole set `S` is the only subset of `S` that contains `e`, and with each
element `x` also the next one `t x`. -/
def Induction (S : Set X) (e : X) (t : X → X) : Prop :=
  ∀ A ⊆ S, e ∈ A → (∀ x ∈ A, t x ∈ A) → A = S

/-- The set `S` with the first element `e` and the next elements `t x` satisfies the three
Dedekind–Peano postulates. The first two fields say that `e` is in `S` and that `t` is a map from `S`
to `S`. -/
structure Postulates (S : Set X) (e : X) (t : X → X) : Prop where
  first_mem : e ∈ S
  next_mem : ∀ x ∈ S, t x ∈ S
  no_way_back : ∀ x ∈ S, t x ≠ e
  no_meeting : ∀ x ∈ S, ∀ y ∈ S, t x = t y → x = y
  nothing_left_over : Induction S e t

/-- Induction holds exactly if every element is reached from the first one in some number of steps. -/
theorem induction_iff_reached {S : Set X} {e : X} {t : X → X} (he : e ∈ S)
    (ht : ∀ x ∈ S, t x ∈ S) : Induction S e t ↔ ∀ x ∈ S, ∃ k : ℕ, t^[k] e = x := by
  constructor
  · intro h
    have hr : ∀ k : ℕ, t^[k] e ∈ S := by
      intro k
      induction k with
      | zero => exact he
      | succ k ih => rw [Function.iterate_succ_apply']; exact ht _ ih
    have := h (Set.range fun k : ℕ => t^[k] e) (by rintro _ ⟨k, rfl⟩; exact hr k) ⟨0, rfl⟩ (by
      rintro _ ⟨k, rfl⟩
      exact ⟨k + 1, Function.iterate_succ_apply' t k e⟩)
    intro x hx
    rw [← this] at hx
    exact hx
  · intro h A hA h0 hs
    refine hA.antisymm fun x hx => ?_
    obtain ⟨k, rfl⟩ := h x hx
    clear hx
    induction k with
    | zero => exact h0
    | succ k ih => rw [Function.iterate_succ_apply']; exact hs _ ih

/-- The three postulates hold exactly if the set differs from `0, 1, 2, …` only in the names: there is
a map `φ` that sends `0` to the first element and next elements to next ones, takes no value twice, and
has the values `S`. -/
theorem postulates_iff_names {S : Set X} {e : X} {t : X → X} :
    Postulates S e t ↔ ∃ φ : ℕ → X, φ 0 = e ∧ (∀ n, φ (n + 1) = t (φ n)) ∧
      Function.Injective φ ∧ Set.range φ = S := by
  constructor
  · intro h
    have hr : ∀ k : ℕ, t^[k] e ∈ S := by
      intro k
      induction k with
      | zero => exact h.first_mem
      | succ k ih => rw [Function.iterate_succ_apply']; exact h.next_mem _ ih
    refine ⟨fun k => t^[k] e, rfl, fun n => Function.iterate_succ_apply' t n e, ?_, ?_⟩
    · intro m
      induction m with
      | zero =>
        intro n hn
        cases n with
        | zero => rfl
        | succ n =>
          simp only [Function.iterate_succ_apply'] at hn
          exact absurd hn.symm (h.no_way_back _ (hr n))
      | succ m ih =>
        intro n hn
        cases n with
        | zero =>
          simp only [Function.iterate_succ_apply'] at hn
          exact absurd hn (h.no_way_back _ (hr m))
        | succ n =>
          simp only [Function.iterate_succ_apply'] at hn
          rw [ih (h.no_meeting _ (hr m) _ (hr n) hn)]
    · ext x
      constructor
      · rintro ⟨k, rfl⟩; exact hr k
      · exact (induction_iff_reached h.first_mem h.next_mem).1 h.nothing_left_over x
  · rintro ⟨φ, rfl, hs, hi, rfl⟩
    refine ⟨⟨0, rfl⟩, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨n, rfl⟩; exact ⟨n + 1, hs n⟩
    · rintro _ ⟨n, rfl⟩ h
      rw [← hs] at h
      exact absurd (hi h) n.succ_ne_zero
    · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ h
      rw [← hs, ← hs] at h
      rw [Nat.succ_injective (hi h)]
    · intro A hA h0 hn
      refine hA.antisymm ?_
      rintro _ ⟨n, rfl⟩
      induction n with
      | zero => exact h0
      | succ n ih => rw [hs]; exact hn _ ih

end Postulates

/-! ### Is anything left over? -/

/-- `0 → 1 → 2 → 0`. -/
def circle (x : ℤ) : ℤ := if x = 2 then 0 else x + 1

/-- `0 → 1 → 2 → 1`. -/
def laterCircle (x : ℤ) : ℤ := if x = 2 then 1 else x + 1

/-- Drill `dev.set.numbers.recursion.postman/induction-holds`. Options 0, 2 and 4 have no smaller
subset that contains the first element and with each element the next, options 1 and 3 have one. In
every such set this is the same as: every element is reached from the first one. Among all integers
exactly those that are not negative are reached from `0`, so `-1` is not; with steps of `2` no odd
number is reached, so `1` is not. -/
theorem induction_holds :
    (Induction {0, 1, 2} 0 circle ∧
      ¬ Induction (Set.univ : Set ℤ) 0 (fun n => n + 1) ∧
      Induction {0, 1, 2} 0 laterCircle ∧
      ¬ Induction (Set.univ : Set ℕ) 0 (fun n => n + 2) ∧
      Induction {x : ℕ | ∃ k : ℕ, x = 2 ^ k} 1 (fun n => 2 * n)) ∧
    ((circle 0 = 1 ∧ circle 1 = 2 ∧ circle 2 = 0) ∧
      (laterCircle 0 = 1 ∧ laterCircle 1 = 2 ∧ laterCircle 2 = 1) ∧
      ∀ x ∈ {x : ℕ | ∃ k : ℕ, x = 2 ^ k}, 2 * x ∈ {x : ℕ | ∃ k : ℕ, x = 2 ^ k}) ∧
    (∀ (X : Type*) (S : Set X) (e : X) (t : X → X), e ∈ S → (∀ x ∈ S, t x ∈ S) →
      (Induction S e t ↔ ∀ x ∈ S, ∃ k : ℕ, t^[k] e = x)) ∧
    (∀ x : ℤ, (∃ k : ℕ, (fun n : ℤ => n + 1)^[k] 0 = x) ↔ 0 ≤ x) ∧
    (∀ x : ℕ, Odd x → ¬ ∃ k : ℕ, (fun n : ℕ => n + 2)^[k] 0 = x) := by
  have hz : ∀ k : ℕ, (fun n : ℤ => n + 1)^[k] 0 = k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih]; push_cast; rfl
  have he : ∀ k : ℕ, (fun n : ℕ => n + 2)^[k] 0 = 2 * k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih]; ring
  have c : circle 0 = 1 ∧ circle 1 = 2 ∧ circle 2 = 0 := by simp [circle]
  have l : laterCircle 0 = 1 ∧ laterCircle 1 = 2 ∧ laterCircle 2 = 1 := by simp [laterCircle]
  have three : ∀ t : ℤ → ℤ, t 0 = 1 → t 1 = 2 → Induction {0, 1, 2} 0 t := by
    intro t h0 h1 A hA a0 hs
    have a1 : (1 : ℤ) ∈ A := h0 ▸ hs 0 a0
    have a2 : (2 : ℤ) ∈ A := h1 ▸ hs 1 a1
    refine hA.antisymm ?_
    rintro x (rfl | rfl | rfl) <;> assumption
  refine ⟨⟨three _ c.1 c.2.1, fun h => ?_, three _ l.1 l.2.1, fun h => ?_, ?_⟩, ⟨c, l, ?_⟩,
    fun X S e t => induction_iff_reached, fun x => ⟨?_, fun h => ⟨x.toNat, ?_⟩⟩, ?_⟩
  · have := h {x | 0 ≤ x} (Set.subset_univ _) (le_refl (0 : ℤ))
      (fun x (hx : 0 ≤ x) => show 0 ≤ x + 1 by omega)
    have h1 : (-1 : ℤ) ∈ {x : ℤ | 0 ≤ x} := this ▸ Set.mem_univ _
    exact absurd h1 (by simp)
  · have := h {x | x % 2 = 0} (Set.subset_univ _) rfl
      (fun x (hx : x % 2 = 0) => show (x + 2) % 2 = 0 by omega)
    have h1 : (1 : ℕ) ∈ {x : ℕ | x % 2 = 0} := this ▸ Set.mem_univ _
    exact absurd h1 (by simp)
  · intro A hA h0 hs
    refine hA.antisymm ?_
    rintro _ ⟨k, rfl⟩
    induction k with
    | zero => exact h0
    | succ k ih => rw [pow_succ']; exact hs _ ih
  · rintro _ ⟨k, rfl⟩; exact ⟨k + 1, (pow_succ' 2 k).symm⟩
  · rintro ⟨k, rfl⟩; rw [hz]; positivity
  · rw [hz]; exact Int.toNat_of_nonneg h
  · rintro x hx ⟨k, rfl⟩
    rw [he] at hx
    exact absurd hx (by simp)

/-- The rule `g` can be carried out on the circle `0 → 1 → 2 → 3 → 0` of four houses, beginning with the
number `0`: there is a number `r i` for each door `i`, with `r 0 = 0`, and on the next door stands what
the rule makes of the number before. `ZMod 4` are the numbers `0, 1, 2, 3` with `3 + 1 = 0`. -/
def Possible (g : ℤ → ℤ) : Prop :=
  ∃ r : ZMod 4 → ℤ, r 0 = 0 ∧ ∀ i, r (i + 1) = g (r i)

/-- Drill `dev.set.numbers.recursion.postman/orders-on-a-circle`. Rules 1, 2 and 3 can be carried out,
rules 0 and 4 cannot. A rule can be carried out exactly if after four steps it has made `0` again. The
last part gives the numbers after one, two, three and four steps for each rule. -/
theorem orders_on_a_circle :
    (¬ Possible (fun y => y + 1) ∧ Possible (fun y => 1 - y) ∧ Possible (fun y => 2 * y) ∧
      Possible (fun y => (y + 3) % 6) ∧ ¬ Possible (fun y => (y + 1) % 3)) ∧
    (∀ g : ℤ → ℤ, Possible g ↔ g (g (g (g 0))) = 0) ∧
    (let steps (g : ℤ → ℤ) := [g 0, g (g 0), g (g (g 0)), g (g (g (g 0)))];
      steps (fun y => y + 1) = [1, 2, 3, 4] ∧ steps (fun y => 1 - y) = [1, 0, 1, 0] ∧
      steps (fun y => 2 * y) = [0, 0, 0, 0] ∧ steps (fun y => (y + 3) % 6) = [3, 0, 3, 0] ∧
      steps (fun y => (y + 1) % 3) = [1, 2, 0, 1]) := by
  have h : ∀ g : ℤ → ℤ, Possible g ↔ g (g (g (g 0))) = 0 := by
    intro g
    constructor
    · rintro ⟨r, h0, hr⟩
      have h1 := hr 0
      have h2 := hr 1
      have h3 := hr 2
      have h4 := hr 3
      rw [show (0 + 1 : ZMod 4) = 1 by decide, h0] at h1
      rw [show (1 + 1 : ZMod 4) = 2 by decide, h1] at h2
      rw [show (2 + 1 : ZMod 4) = 3 by decide, h2] at h3
      rw [show (3 + 1 : ZMod 4) = 0 by decide, h3, h0] at h4
      exact h4.symm
    · intro h
      refine ⟨(![0, g 0, g (g 0), g (g (g 0))] : Fin 4 → ℤ), rfl, ?_⟩
      intro i
      change Fin 4 at i
      fin_cases i
      · rfl
      · rfl
      · rfl
      · exact h.symm
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, h, by decide⟩ <;> rw [h] <;> decide

/-! ### And so on -/

/-- Drill `dev.set.numbers.recursion.postman/carry-out`. All maps `a` and `b` with these first values
and rules have `a(3) = 16`, `b(4) = 16` and `b(10) = 100`. On the way `a` is `1, 2, 5`, and `b` is `0, 1, 4, 9`
and in all `b(n) = n²`. There are such maps. -/
theorem carry_out :
    (∀ a b : ℕ → ℕ, a 0 = 1 → (∀ n, a (n + 1) = (n + 1) * a n + 1) →
      b 0 = 0 → (∀ n, b (n + 1) = b n + 2 * n + 1) →
      (a 3 = 16 ∧ b 4 = 16 ∧ b 10 = 100) ∧ (a 1 = 2 ∧ a 2 = 5) ∧ (b 1 = 1 ∧ b 2 = 4 ∧ b 3 = 9) ∧
      ∀ n, b n = n ^ 2) ∧
    (∃ a b : ℕ → ℕ, (a 0 = 1 ∧ ∀ n, a (n + 1) = (n + 1) * a n + 1) ∧
      b 0 = 0 ∧ ∀ n, b (n + 1) = b n + 2 * n + 1) ∧
    (∀ n : ℕ, n ^ 2 + 2 * n + 1 = (n + 1) ^ 2) := by
  refine ⟨fun a b a0 ha b0 hb => ?_, ⟨fun n => Nat.rec 1 (fun n y => (n + 1) * y + 1) n,
    fun n => n ^ 2, ⟨rfl, fun _ => rfl⟩, rfl, fun n => by ring⟩, fun n => by ring⟩
  have h : ∀ n, b n = n ^ 2 := by
    intro n
    induction n with
    | zero => exact b0
    | succ n ih => rw [hb, ih]; ring
  have a1 : a 1 = 2 := by rw [ha 0, a0]
  have a2 : a 2 = 5 := by rw [ha 1, a1]
  have a3 : a 3 = 16 := by rw [ha 2, a2]
  exact ⟨⟨a3, h 4, h 10⟩, ⟨a1, a2⟩, ⟨h 1, h 2, h 3⟩, h⟩

/-- `r(n) = 1 + 2 + ⋯ + n`, with `r(0) = 0`. -/
def upTo (n : ℕ) : ℕ := ∑ i ∈ Finset.Icc 1 n, i

/-- Drill `dev.set.numbers.recursion.postman/name-the-rule`. The map `r(n) = 1 + 2 + ⋯ + n` satisfies
`r(n + 1) = g(n, r(n))` for all `n` with rule 2, `y + n + 1`, and not with rules 0, 1 and 3. A map that
begins with `0` and follows rule 2 is `r`; with rule 0 it is `n`, which at `2` is not `r(2) = 3`; with rule 1
it is `0 + 1 + ⋯ + (n - 1)`, and with rule 3 it is `0` everywhere, and both are not `r(1) = 1` at `1`. Rule 1
gives another value than `r(n + 1)` at every step. -/
theorem name_the_rule :
    (¬ (∀ n, upTo (n + 1) = upTo n + 1) ∧ ¬ (∀ n, upTo (n + 1) = upTo n + n) ∧
      (∀ n, upTo (n + 1) = upTo n + n + 1) ∧ ¬ (∀ n, upTo (n + 1) = (n + 1) * upTo n)) ∧
    (upTo 0 = 0 ∧ upTo 1 = 1 ∧ upTo 2 = 3) ∧
    (∀ n, upTo (n + 1) ≠ upTo n + n) ∧
    (∀ q : ℕ → ℕ, q 0 = 0 →
      ((∀ n, q (n + 1) = q n + 1) → (∀ n, q n = n) ∧ q 2 = 2) ∧
      ((∀ n, q (n + 1) = q n + n) → (∀ n, q n = ∑ i ∈ Finset.range n, i) ∧ q 1 = 0) ∧
      ((∀ n, q (n + 1) = q n + n + 1) → q = upTo) ∧
      ((∀ n, q (n + 1) = (n + 1) * q n) → ∀ n, q n = 0)) := by
  have h : ∀ n, upTo (n + 1) = upTo n + n + 1 := by
    intro n
    rw [upTo, Finset.sum_Icc_succ_top (by omega), ← upTo, add_assoc]
  have v : upTo 0 = 0 ∧ upTo 1 = 1 ∧ upTo 2 = 3 := by decide
  refine ⟨⟨fun k => absurd (k 1) (by decide), fun k => absurd (k 0) (by decide), h,
    fun k => absurd (k 0) (by decide)⟩, v, fun n => by rw [h]; omega, fun q q0 =>
    ⟨fun k => ?_, fun k => ?_, fun k => funext fun n => ?_, fun k n => ?_⟩⟩
  · have : ∀ n, q n = n := by
      intro n
      induction n with
      | zero => exact q0
      | succ n ih => rw [k, ih]
    exact ⟨this, this 2⟩
  · have : ∀ n, q n = ∑ i ∈ Finset.range n, i := by
      intro n
      induction n with
      | zero => exact q0
      | succ n ih => rw [k, ih, Finset.sum_range_succ]
    exact ⟨this, this 1⟩
  · induction n with
    | zero => exact q0
    | succ n ih => rw [k, ih, h]
  · induction n with
    | zero => exact q0
    | succ n ih => rw [k, ih, mul_zero]

/-- What the first line of the argument writes: `c` at the first element `o`, and whenever `y` is written
at `n`, also `g y` at `s n`. `Written o s c g n y` says that `y` is written at `n`. -/
inductive Written {N Y : Type*} (o : N) (s : N → N) (c : Y) (g : Y → Y) : N → Y → Prop
  | first : Written o s c g o c
  | next {n : N} {y : Y} : Written o s c g n y → Written o s c g (s n) (g y)

/-- If the first element is no next one and no element is the next one of two, at most one value is
written at each element. -/
theorem Written.unique {N Y : Type*} {o : N} {s : N → N} (h0 : ∀ n, s n ≠ o)
    (hs : Function.Injective s) {c : Y} {g : Y → Y} {n : N} {y z : Y}
    (hy : Written o s c g n y) (hz : Written o s c g n z) : y = z := by
  induction hy generalizing z with
  | first =>
    generalize ho : o = m at hz
    cases hz with
    | first => rfl
    | next _ => exact absurd ho.symm (h0 _)
  | @next n y _ ih =>
    generalize hm : s n = m at hz
    cases hz with
    | first => exact absurd hm (h0 _)
    | next hz' =>
      obtain rfl := hs hm
      rw [ih hz']

/-- Drill `dev.set.numbers.recursion.postman/at-least-one`. `N` is any set with an element `o` and a map
`s` for which only induction is known.
First part: lines 1 and 2 follow. The set `A` of the elements at which something is written contains
`o` and with each `n` also `s n`, and so it is everything.
Second part: line 3 does not follow. On the circle `0 → 1 → 2 → 0` induction holds, but with the first value
`0` and the rule "add `1`" the element `0` gets `0` and also `3`, and there is no map `r` at all.
Third part: what is missing. If `o` is not of the form `s n` and `s` is injective, exactly one value is
written at every element, for all `Y`, `c` and `g`, and there is exactly one map `r`. Conversely, if
induction holds and there is a map `r` for all `Y`, `c` and `g`, then `o` is not of the form `s n`
and `s` is injective. -/
theorem at_least_one.{u, v} :
    (∀ (N : Type u) (Y : Type v) (o : N) (s : N → N),
      (∀ A : Set N, o ∈ A → (∀ n ∈ A, s n ∈ A) → A = Set.univ) → ∀ (c : Y) (g : Y → Y),
        let A := {n | ∃ y, Written o s c g n y}
        (o ∈ A ∧ ∀ n ∈ A, s n ∈ A) ∧ A = Set.univ) ∧
    ((∀ A : Set (ZMod 3), 0 ∈ A → (∀ n ∈ A, n + 1 ∈ A) → A = Set.univ) ∧
      (Written (0 : ZMod 3) (· + 1) (0 : ℤ) (· + 1) 0 0 ∧
        Written (0 : ZMod 3) (· + 1) (0 : ℤ) (· + 1) 0 3) ∧
      ¬ ∃ r : ZMod 3 → ℤ, r 0 = 0 ∧ ∀ n, r (n + 1) = r n + 1) ∧
    ((∀ (N : Type u) (Y : Type v) (o : N) (s : N → N),
      (∀ A : Set N, o ∈ A → (∀ n ∈ A, s n ∈ A) → A = Set.univ) →
      (∀ n, s n ≠ o) → Function.Injective s → ∀ (c : Y) (g : Y → Y),
        (∀ n, ∃! y, Written o s c g n y) ∧ ∃! r : N → Y, r o = c ∧ ∀ n, r (s n) = g (r n)) ∧
     (∀ (N : Type u) (o : N) (s : N → N),
      (∀ A : Set N, o ∈ A → (∀ n ∈ A, s n ∈ A) → A = Set.univ) →
      (∀ (Y : Type u) (c : Y) (g : Y → Y), ∃ r : N → Y, r o = c ∧ ∀ n, r (s n) = g (r n)) →
        (∀ n, s n ≠ o) ∧ Function.Injective s)) := by
  have all : ∀ (N : Type u) (Y : Type v) (o : N) (s : N → N),
      (∀ A : Set N, o ∈ A → (∀ n ∈ A, s n ∈ A) → A = Set.univ) → ∀ (c : Y) (g : Y → Y),
        let A := {n | ∃ y, Written o s c g n y}
        (o ∈ A ∧ ∀ n ∈ A, s n ∈ A) ∧ A = Set.univ := by
    intro N Y o s ind c g A
    have h0 : o ∈ A := ⟨c, .first⟩
    have h1 : ∀ n ∈ A, s n ∈ A := fun n ⟨y, hy⟩ => ⟨g y, .next hy⟩
    exact ⟨⟨h0, h1⟩, ind A h0 h1⟩
  refine ⟨all, ⟨?_, ⟨.first, ?_⟩, ?_⟩, ?_, ?_⟩
  · intro A h0 hs
    have h1 : (1 : ZMod 3) ∈ A := hs 0 h0
    have h2 : (2 : ZMod 3) ∈ A := hs 1 h1
    refine Set.eq_univ_of_forall fun x => ?_
    have : x = 0 ∨ x = 1 ∨ x = 2 := by revert x; decide
    rcases this with rfl | rfl | rfl <;> assumption
  · exact Written.next (n := (2 : ZMod 3)) (y := (2 : ℤ))
      (.next (n := (1 : ZMod 3)) (y := (1 : ℤ)) (.next (n := (0 : ZMod 3)) (y := (0 : ℤ)) .first))
  · rintro ⟨r, _, hr⟩
    have h1 := hr 0
    have h2 := hr 1
    have h3 := hr 2
    rw [show (0 + 1 : ZMod 3) = 1 by decide] at h1
    rw [show (1 + 1 : ZMod 3) = 2 by decide] at h2
    rw [show (2 + 1 : ZMod 3) = 0 by decide] at h3
    omega
  · intro N Y o s ind h0 hs c g
    have ex : ∀ n, ∃ y, Written o s c g n y := by
      have h : {n | ∃ y, Written o s c g n y} = Set.univ :=
        ind _ ⟨c, .first⟩ fun n ⟨y, hy⟩ => ⟨g y, .next hy⟩
      exact fun n => (Set.ext_iff.1 h n).2 trivial
    choose r hr using ex
    refine ⟨fun n => ⟨r n, hr n, fun z hz => hz.unique h0 hs (hr n)⟩, r,
      ⟨(hr o).unique h0 hs .first, fun n => (hr (s n)).unique h0 hs (.next (hr n))⟩, ?_⟩
    rintro q ⟨q0, hq⟩
    have : ∀ n, Written o s c g n (q n) := by
      have h : {n | Written o s c g n (q n)} = Set.univ := by
        refine ind _ ?_ fun n hn => ?_
        · change Written o s c g o (q o)
          rw [q0]; exact .first
        · change Written o s c g (s n) (q (s n))
          rw [hq]; exact .next hn
      exact fun n => (Set.ext_iff.1 h n).2 trivial
    exact funext fun n => (this n).unique h0 hs (hr n)
  · intro N o s ind H
    constructor
    · intro n hn
      obtain ⟨r, r0, hr⟩ := H (ULift Bool) ⟨false⟩ fun _ => ⟨true⟩
      have := hr n
      rw [hn, r0] at this
      exact absurd (congrArg ULift.down this) (by decide)
    · obtain ⟨r, r0, hr⟩ := H (N × N) (o, o) fun p => (s p.1, p.1)
      have h : {n | (r n).1 = n} = Set.univ := by
        refine ind _ ?_ fun n hn => ?_
        · change (r o).1 = o
          rw [r0]
        · change (r (s n)).1 = s n
          rw [hr]; exact congrArg s hn
      have h' : ∀ n, (r (s n)).2 = n := fun n => by
        rw [hr]; exact (Set.ext_iff.1 h n).2 trivial
      intro m n hmn
      rw [← h' m, hmn, h' n]

/-! ### The same with other names -/

/-- Drill `dev.set.numbers.recursion.postman/which-are-numbers`. Options 0, 1 and 3 satisfy the three
postulates, options 2 and 4 do not. The next element of `1/n` is written `x/(x + 1)` for `x = 1/n`, and
this is `1/(n + 1)`; the last set has the next elements `0 → 1 → 1`. The postulates hold exactly if
the set differs from `0, 1, 2, …` only in the names. In option 2 induction fails, and `0` is not reached
from `1`; in option 4 the elements `0` and `1` have the same next one, `1`, while the other two
postulates hold. -/
theorem which_are_numbers :
    (Postulates {x : ℕ | 5 ≤ x} 5 (fun n => n + 1) ∧
      Postulates {x : ℚ | ∃ n : ℕ, 1 ≤ n ∧ x = 1 / n} 1 (fun x => x / (x + 1)) ∧
      ¬ Postulates (Set.univ : Set ℕ) 1 (fun n => n + 1) ∧
      Postulates {x : ℤ | ∃ n : ℕ, x = -2 * n} 0 (fun n => n - 2) ∧
      ¬ Postulates ({0, 1} : Set ℕ) 0 (fun _ => 1)) ∧
    (∀ n : ℕ, 1 ≤ n → (1 / n : ℚ) / (1 / n + 1) = 1 / ((n + 1 : ℕ) : ℚ)) ∧
    (∀ (X : Type*) (S : Set X) (e : X) (t : X → X), Postulates S e t ↔
      ∃ φ : ℕ → X, φ 0 = e ∧ (∀ n, φ (n + 1) = t (φ n)) ∧ Function.Injective φ ∧
        Set.range φ = S) ∧
    (¬ Induction (Set.univ : Set ℕ) 1 (fun n => n + 1) ∧
      ¬ ∃ k : ℕ, (fun n : ℕ => n + 1)^[k] 1 = 0) ∧
    ((∀ x ∈ ({0, 1} : Set ℕ), (fun _ => 1 : ℕ → ℕ) x ≠ 0) ∧
      Induction ({0, 1} : Set ℕ) 0 (fun _ => 1)) := by
  have hq : ∀ n : ℕ, 1 ≤ n → (1 / n : ℚ) / (1 / n + 1) = 1 / ((n + 1 : ℕ) : ℚ) := by
    intro n hn
    have : (n : ℚ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  have hi : ¬ Induction (Set.univ : Set ℕ) 1 (fun n => n + 1) := by
    intro h
    have := h {x | 1 ≤ x} (Set.subset_univ _) (le_refl (1 : ℕ))
      (fun x (hx : 1 ≤ x) => show 1 ≤ x + 1 by omega)
    have h1 : (0 : ℕ) ∈ {x : ℕ | 1 ≤ x} := this ▸ Set.mem_univ _
    exact absurd h1 (by simp)
  refine ⟨⟨?_, ?_, fun h => hi h.nothing_left_over, ?_, fun h => ?_⟩, hq,
    fun X S e t => postulates_iff_names, ⟨hi, ?_⟩, fun x _ => one_ne_zero, ?_⟩
  · refine postulates_iff_names.2 ⟨fun n => n + 5, rfl, fun n => by ring,
      fun m n h => by simpa using h, ?_⟩
    ext x
    exact ⟨by rintro ⟨n, rfl⟩; exact Nat.le_add_left 5 n, fun h => ⟨x - 5, Nat.sub_add_cancel h⟩⟩
  · refine postulates_iff_names.2 ⟨fun n => 1 / ((n + 1 : ℕ) : ℚ), by simp,
      fun n => (hq (n + 1) (by omega)).symm, fun m n h => ?_, ?_⟩
    · simp only [one_div, inv_inj, Nat.cast_inj] at h
      omega
    · ext x
      constructor
      · rintro ⟨n, rfl⟩; exact ⟨n + 1, by omega, rfl⟩
      · rintro ⟨n, hn, rfl⟩; exact ⟨n - 1, by simp only [Nat.sub_add_cancel hn]⟩
  · refine postulates_iff_names.2 ⟨fun n => -2 * (n : ℤ), rfl, fun n => by push_cast; ring,
      fun m n h => by simpa using h, ?_⟩
    ext x
    exact ⟨by rintro ⟨n, rfl⟩; exact ⟨n, rfl⟩, by rintro ⟨n, rfl⟩; exact ⟨n, rfl⟩⟩
  · exact absurd (h.no_meeting 0 (by simp) 1 (by simp) rfl) (by decide)
  · rintro ⟨k, hk⟩
    cases k with
    | zero => exact absurd hk (by decide)
    | succ k => rw [Function.iterate_succ_apply'] at hk; exact absurd hk (Nat.succ_ne_zero _)
  · intro A hA h0 hs
    refine hA.antisymm ?_
    rintro x (rfl | rfl)
    · exact h0
    · exact hs 0 h0

/-- Drill `dev.set.numbers.recursion.postman/translate`. Both systems satisfy the postulates. Every map
`φ` from the first to the second that sends `3` to `1` and next elements to next ones has `φ(9) = 8`,
sends `13` and nothing else to `32`, and has `φ(23) = 1024`. It sends the element `2n + 3` to `2ⁿ`; these are
the elements after `n` steps. There is such a map. -/
theorem translate :
    let S : Set ℕ := {x | ∃ n : ℕ, x = 2 * n + 3}
    let T : Set ℕ := {x | ∃ n : ℕ, x = 2 ^ n}
    (Postulates S 3 (fun x => x + 2) ∧ Postulates T 1 (fun x => 2 * x)) ∧
    (∀ φ : S → T, (∀ x : S, x.1 = 3 → (φ x).1 = 1) →
      (∀ x y : S, y.1 = x.1 + 2 → (φ y).1 = 2 * (φ x).1) →
      ((∀ x : S, x.1 = 9 → (φ x).1 = 8) ∧ (∀ x : S, (φ x).1 = 32 ↔ x.1 = 13) ∧
        (∀ x : S, x.1 = 23 → (φ x).1 = 1024)) ∧
      ∀ (x : S) (n : ℕ), x.1 = 2 * n + 3 → (φ x).1 = 2 ^ n) ∧
    (∃ φ : S → T, (∀ x : S, x.1 = 3 → (φ x).1 = 1) ∧
      ∀ x y : S, y.1 = x.1 + 2 → (φ y).1 = 2 * (φ x).1) ∧
    (9 ∈ S ∧ 13 ∈ S ∧ 23 ∈ S ∧ 32 ∈ T) ∧
    (∀ n : ℕ, (fun x : ℕ => x + 2)^[n] 3 = 2 * n + 3 ∧ (fun x : ℕ => 2 * x)^[n] 1 = 2 ^ n) := by
  intro S T
  refine ⟨⟨?_, ?_⟩, fun φ h0 hs => ?_, ⟨fun x => ⟨2 ^ ((x.1 - 3) / 2), _, rfl⟩, ?_, ?_⟩,
    ⟨⟨3, rfl⟩, ⟨5, rfl⟩, ⟨10, rfl⟩, ⟨5, rfl⟩⟩, fun n => ?_⟩
  · refine postulates_iff_names.2 ⟨fun n => 2 * n + 3, rfl, fun n => by ring,
      fun m n h => by simpa using h, ?_⟩
    ext x
    exact ⟨by rintro ⟨n, rfl⟩; exact ⟨n, rfl⟩, by rintro ⟨n, rfl⟩; exact ⟨n, rfl⟩⟩
  · refine postulates_iff_names.2 ⟨fun n => 2 ^ n, rfl, fun n => pow_succ' 2 n,
      Nat.pow_right_injective le_rfl, ?_⟩
    ext x
    exact ⟨by rintro ⟨n, rfl⟩; exact ⟨n, rfl⟩, by rintro ⟨n, rfl⟩; exact ⟨n, rfl⟩⟩
  · have h : ∀ (n : ℕ) (x : S), x.1 = 2 * n + 3 → (φ x).1 = 2 ^ n := by
      intro n
      induction n with
      | zero => exact fun x hx => h0 x hx
      | succ n ih =>
        intro x hx
        rw [hs ⟨2 * n + 3, n, rfl⟩ x (by rw [hx]; ring), ih _ rfl, pow_succ']
    refine ⟨⟨fun x hx => h 3 x hx, fun x => ⟨fun hx => ?_, fun hx => h 5 x hx⟩,
      fun x hx => h 10 x hx⟩, fun x n => h n x⟩
    obtain ⟨n, hn⟩ := x.2
    rw [h n x hn] at hx
    have : n = 5 := Nat.pow_right_injective le_rfl (hx.trans (by norm_num : 32 = 2 ^ 5))
    rw [hn, this]
  · intro x hx
    simp [hx]
  · intro x y hxy
    obtain ⟨n, hn⟩ := x.2
    have h1 : (x.1 - 3) / 2 = n := by omega
    have h2 : (y.1 - 3) / 2 = n + 1 := by omega
    simp only [h1, h2, pow_succ']
  · induction n with
    | zero => exact ⟨rfl, rfl⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih.1, ih.2]
      exact ⟨by ring, (pow_succ' 2 n).symm⟩

/-- Drill `dev.set.numbers.recursion.postman/smallest-part`. Call a set of integers closed if it
contains `1`, and with each `x` also `x + 3`. There is a smallest closed set, one that lies in every
closed set, so option 3 is false. It satisfies the three postulates (option 1), and so option 2 is
false, although `1 = -2 + 3`. It is not the set of all integers with the remainder `1` on division by
`3` (option 0): `-2` is one of these and is not in it. It is `1, 4, 7, 10, …`, the common part of all closed
sets. The map `x + 3` is injective on the integers. -/
theorem smallest_part :
    let closed : Set (Set ℤ) := {A | 1 ∈ A ∧ ∀ x ∈ A, x + 3 ∈ A}
    (∃ S, IsLeast closed S) ∧
    (∀ S, IsLeast closed S →
      (S ≠ {x : ℤ | x % 3 = 1} ∧ Postulates S 1 (fun x => x + 3)) ∧
      ((-2 : ℤ) % 3 = 1 ∧ -2 ∉ S ∧ (1 : ℤ) = -2 + 3) ∧
      S = {x : ℤ | ∃ n : ℕ, x = 1 + 3 * n} ∧ S = ⋂₀ closed ∧ ∀ A ∈ closed, S ⊆ A) ∧
    Function.Injective (fun x : ℤ => x + 3) := by
  intro closed
  have h : IsLeast closed {x : ℤ | ∃ n : ℕ, x = 1 + 3 * n} := by
    refine ⟨⟨⟨0, rfl⟩, ?_⟩, ?_⟩
    · rintro _ ⟨n, rfl⟩; exact ⟨n + 1, by push_cast; ring⟩
    · rintro A ⟨h1, hs⟩ _ ⟨n, rfl⟩
      induction n with
      | zero => simpa using h1
      | succ n ih => have := hs _ ih; push_cast; convert this using 1; ring
  refine ⟨⟨_, h⟩, fun S hS => ?_, add_left_injective 3⟩
  obtain rfl := hS.unique h
  have h2 : (-2 : ℤ) ∉ {x : ℤ | ∃ n : ℕ, x = 1 + 3 * n} := by rintro ⟨n, hn⟩; omega
  refine ⟨⟨fun k => h2 ?_, ?_⟩, ⟨by decide, h2, by norm_num⟩, rfl, ?_, fun A hA => h.2 hA⟩
  · rw [k]; decide
  · refine postulates_iff_names.2 ⟨fun n => 1 + 3 * (n : ℤ), rfl, fun n => by push_cast; ring,
      fun m n k => by simpa using k, ?_⟩
    ext x
    exact ⟨by rintro ⟨n, rfl⟩; exact ⟨n, rfl⟩, by rintro ⟨n, rfl⟩; exact ⟨n, rfl⟩⟩
  · exact (Set.subset_sInter fun A hA => h.2 hA).antisymm (Set.sInter_subset_of_mem h.1)

end Arche.Drills.Items.Postman
