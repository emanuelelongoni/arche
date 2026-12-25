import Arche.Lessons.Games.Fifteen
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Option
import Mathlib.Tactic
import TauCeti.GroupTheory.Perm.SwapFactors

set_option autoImplicit false

namespace Arche.Drills.Items.TwentyFiveExchanges

/-!
Certificates for the drills of
`library/drills/dev.grp.permutations.sign.twenty-five-exchanges.yaml`.

Products of permutations are read from the right to the left. The points `1, …, n` of a drill are
the elements `0, …, n - 1` of `Fin n` here, so every number in a cycle is one smaller than in the
drill. `[a, b, c].formPerm` is the cycle that sends `a` to `b`, `b` to `c` and `c` to `a`.
An exchange of two points is a permutation `g` with `g.IsSwap`. The number of cycles of `σ`, fixed
points counted, is `TauCeti.orbitCount σ`: the number of classes of points, where `x` and `y` are in
one class if a power of `σ` takes `x` to `y`.
-/

open Equiv Equiv.Perm TauCeti

/-! ### Even and odd, as the drills define them -/

/-- A permutation is even if it is a product of an even number of exchanges of two points. -/
def IsEvenPerm {X : Type*} [DecidableEq X] (σ : Perm X) : Prop :=
  ∃ L : List (Perm X), (∀ g ∈ L, g.IsSwap) ∧ L.prod = σ ∧ Even L.length

/-- A permutation is odd if it is a product of an odd number of exchanges of two points. -/
def IsOddPerm {X : Type*} [DecidableEq X] (σ : Perm X) : Prop :=
  ∃ L : List (Perm X), (∀ g ∈ L, g.IsSwap) ∧ L.prod = σ ∧ Odd L.length

section Parity

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- On a finite set a permutation is even exactly when its sign is `1`. -/
theorem isEvenPerm_iff (σ : Perm X) : IsEvenPerm σ ↔ sign σ = 1 := by
  constructor
  · rintro ⟨L, hL, rfl, he⟩
    rw [sign_prod_list_swap hL, he.neg_one_pow]
  · intro h
    obtain ⟨L, hL, hp, -⟩ := σ.exists_isSwap_list_prod_eq_and_orbitCount_add_length_eq_card
    refine ⟨L, hL, hp, ?_⟩
    by_contra ho
    rw [← hp, sign_prod_list_swap hL, (Nat.not_even_iff_odd.1 ho).neg_one_pow] at h
    exact absurd h (by decide)

/-- On a finite set a permutation is odd exactly when its sign is `-1`. -/
theorem isOddPerm_iff (σ : Perm X) : IsOddPerm σ ↔ sign σ = -1 := by
  constructor
  · rintro ⟨L, hL, rfl, ho⟩
    rw [sign_prod_list_swap hL, ho.neg_one_pow]
  · intro h
    obtain ⟨L, hL, hp, -⟩ := σ.exists_isSwap_list_prod_eq_and_orbitCount_add_length_eq_card
    refine ⟨L, hL, hp, ?_⟩
    by_contra he
    rw [← hp, sign_prod_list_swap hL, (Nat.not_odd_iff_even.1 he).neg_one_pow] at h
    exact absurd h (by decide)

/-- On a finite set every permutation is even or odd, and none is both. -/
theorem isOddPerm_iff_not (σ : Perm X) : IsOddPerm σ ↔ ¬ IsEvenPerm σ := by
  rw [isEvenPerm_iff, isOddPerm_iff]
  rcases Int.units_eq_one_or (sign σ) with h | h <;> rw [h] <;> decide

end Parity

/-! ### Made of exchanges -/

/-- `as-exchanges`: the first, the second and the fifth product are `(1 2 3 4)`. The third and the
fourth are `(1 4 3 2)`, which is the inverse of `(1 2 3 4)` and different from it. Point `i` of the
drill is `i - 1` here. -/
theorem as_exchanges :
    (swap 0 3 * swap 0 2 * swap 0 1 : Perm (Fin 4)) = [0, 1, 2, 3].formPerm ∧
    (swap 0 1 * swap 1 2 * swap 2 3 : Perm (Fin 4)) = [0, 1, 2, 3].formPerm ∧
    ((swap 0 1 * swap 0 2 * swap 0 3 : Perm (Fin 4)) ≠ [0, 1, 2, 3].formPerm ∧
      (swap 0 1 * swap 0 2 * swap 0 3 : Perm (Fin 4)) = [0, 3, 2, 1].formPerm) ∧
    ((swap 2 3 * swap 1 2 * swap 0 1 : Perm (Fin 4)) ≠ [0, 1, 2, 3].formPerm ∧
      (swap 2 3 * swap 1 2 * swap 0 1 : Perm (Fin 4)) = [0, 3, 2, 1].formPerm) ∧
    (swap 0 1 * swap 0 2 * swap 2 3 * swap 0 3 * swap 1 3 : Perm (Fin 4)) =
      [0, 1, 2, 3].formPerm ∧
    ([0, 3, 2, 1].formPerm : Perm (Fin 4)) = [0, 1, 2, 3].formPerm⁻¹ := by
  decide

/-- The row of books after a sequence of exchanges. A row says which book stands in which place, and
the pair `(a, b)` exchanges the books in the places `a` and `b`. The first pair is done first. -/
def after {P B : Type*} [DecidableEq P] (row : P → B) : List (P × P) → P → B
  | [] => row
  | e :: l => after (row ∘ swap e.1 e.2) l

/-- All exchanges together carry the row along the product of the exchanges. -/
theorem after_eq {P B : Type*} [DecidableEq P] (l : List (P × P)) (row : P → B) :
    after row l = row ∘ (l.map fun e => swap e.1 e.2).prod := by
  induction l generalizing row with
  | nil => rfl
  | cons e l ih =>
    rw [after, ih, List.map_cons, List.prod_cons]
    rfl

/-- If a book stands in the place `x` and later in another place `y`, then some exchange in between
was done with the place in which the book stood at that time. -/
theorem moved_again {P B : Type*} [DecidableEq P] (l : List (P × P)) (row : P → B)
    (hr : Function.Injective row) (x y : P) (hxy : y ≠ x) (h : after row l y = row x) :
    ∃ l₁ e l₂, l = l₁ ++ e :: l₂ ∧ (after row l₁ e.1 = row x ∨ after row l₁ e.2 = row x) := by
  induction l generalizing row with
  | nil => exact absurd (hr h) hxy
  | cons e l ih =>
    by_cases h1 : e.1 = x
    · exact ⟨[], e, l, rfl, Or.inl (congrArg row h1)⟩
    by_cases h2 : e.2 = x
    · exact ⟨[], e, l, rfl, Or.inr (congrArg row h2)⟩
    have hx : (row ∘ swap e.1 e.2) x = row x := by
      rw [Function.comp_apply, swap_apply_of_ne_of_ne (Ne.symm h1) (Ne.symm h2)]
    obtain ⟨l₁, f, l₂, rfl, hf⟩ := ih (row ∘ swap e.1 e.2) (hr.comp (swap e.1 e.2).injective)
      (by rw [hx]; exact h)
    rw [hx] at hf
    exact ⟨e :: l₁, f, l₂, rfl, hf⟩

/-- Exchange the places `1, 3`, then `1, 2`, then `2, 3`, then `1, 2` of a row of three: every
book is back. -/
theorem four_exchanges {B : Type*} (row : Fin 3 → B) :
    after row [(0, 2), (0, 1), (1, 2), (0, 1)] = row := by
  rw [after_eq, show (([(0, 2), (0, 1), (1, 2), (0, 1)] : List (Fin 3 × Fin 3)).map
    fun e => swap e.1 e.2).prod = 1 by decide]
  rfl

/-- `do-they-pair-off`: the places are any finite set, the books are all different, and each
exchange is done with two different places. The claim at the end is true: if the row is back in its
first order, the number of exchanges is even. The first line is true: the exchange of `a` and `b`
takes the book in `a` to `b`. The second line follows: if the row is back, some later exchange was
done with the place in which this book stood at that time. The third line does not follow:
exchange the places `1, 3`, then `1, 2`, then `2, 3`, then `1, 2` of three books. The row is back,
and after the first exchange that of `1` and `3` was not done again. Place `i` of the drill is
`i - 1` here. -/
theorem do_they_pair_off :
    (∀ (P B : Type*) [Fintype P] [DecidableEq P] (row : P → B), Function.Injective row →
      ∀ l : List (P × P), (∀ e ∈ l, e.1 ≠ e.2) → after row l = row → Even l.length) ∧
    (∀ (P B : Type*) [DecidableEq P] (row : P → B) (a b : P), after row [(a, b)] b = row a) ∧
    (∀ (P B : Type*) [DecidableEq P] (row : P → B), Function.Injective row →
      ∀ (a b : P) (l : List (P × P)), a ≠ b → after row ((a, b) :: l) = row →
        ∃ l₁ e l₂, l = l₁ ++ e :: l₂ ∧
          (after row ((a, b) :: l₁) e.1 = row a ∨ after row ((a, b) :: l₁) e.2 = row a)) ∧
    (∀ (B : Type*) (row : Fin 3 → B), after row [(0, 2), (0, 1), (1, 2), (0, 1)] = row) ∧
    ((0, 2) ∉ ([(0, 1), (1, 2), (0, 1)] : List (Fin 3 × Fin 3)) ∧
      (2, 0) ∉ ([(0, 1), (1, 2), (0, 1)] : List (Fin 3 × Fin 3))) ∧
    (¬ ∀ (n : ℕ) (a b : Fin n) (l : List (Fin n × Fin n)), (∀ e ∈ (a, b) :: l, e.1 ≠ e.2) →
      after id ((a, b) :: l) = id → (a, b) ∈ l ∨ (b, a) ∈ l) := by
  refine ⟨?_, ?_, ?_, fun B row => four_exchanges row, by decide, ?_⟩
  · intro P B _ _ row hr l hl h
    rw [after_eq] at h
    have h1 : (l.map fun e => swap e.1 e.2).prod = 1 :=
      Equiv.ext fun x => hr (congrFun h x)
    have hs : ∀ g ∈ l.map (fun e => swap e.1 e.2), g.IsSwap := by
      intro g hg
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hg
      exact ⟨e.1, e.2, hl e he, rfl⟩
    have h2 := sign_prod_list_swap hs
    rw [h1, Perm.sign_one, List.length_map] at h2
    by_contra ho
    rw [(Nat.not_even_iff_odd.1 ho).neg_one_pow] at h2
    exact absurd h2 (by decide)
  · intro P B _ row a b
    simp [after]
  · intro P B _ row hr a b l hab h
    have hb : (row ∘ swap a b) b = row a := by simp
    obtain ⟨l₁, e, l₂, hl, he⟩ := moved_again l (row ∘ swap a b)
      (hr.comp (swap a b).injective) b a hab (by rw [hb]; exact congrFun h a)
    rw [hb] at he
    exact ⟨l₁, e, l₂, hl, he⟩
  · intro H
    have := H 3 0 2 [(0, 1), (1, 2), (0, 1)] (by decide) (four_exchanges id)
    revert this
    decide

/-! ### Cut or join -/

/-- `how-many-cycles-now`: `σ = (1 2 3 4 5)(6 7)` has `2` cycles, and `σ (1 3)`, `σ (2 6)`,
`σ (6 7)` have `3`, `1` and `3`. The cycles are written out. The rule behind it: on any finite set,
if `a ≠ b` lie on one cycle of `σ`, then `σ (a b)` has one cycle more, and if they lie on different
cycles, one fewer. Point `i` of the drill is `i - 1` here. -/
theorem how_many_cycles_now :
    (∀ σ : Perm (Fin 7), σ = [0, 1, 2, 3, 4].formPerm * [5, 6].formPerm →
      orbitCount σ = 2 ∧
      orbitCount (σ * swap 0 2) = 3 ∧ orbitCount (σ * swap 1 5) = 1 ∧
      orbitCount (σ * swap 5 6) = 3 ∧
      (σ.SameCycle 0 2 ∧ ¬ σ.SameCycle 1 5 ∧ σ.SameCycle 5 6) ∧
      σ * swap 0 2 = [0, 3, 4].formPerm * [1, 2].formPerm * [5, 6].formPerm ∧
      σ * swap 1 5 = [0, 1, 6, 5, 2, 3, 4].formPerm ∧
      σ * swap 5 6 = [0, 1, 2, 3, 4].formPerm) ∧
    (∀ (X : Type*) [Finite X] [DecidableEq X] (σ : Perm X) (a b : X), a ≠ b →
      (σ.SameCycle a b → orbitCount (σ * swap a b) = orbitCount σ + 1) ∧
      (¬ σ.SameCycle a b → orbitCount (σ * swap a b) + 1 = orbitCount σ)) := by
  refine ⟨?_, fun X _ _ σ a b hab => ⟨orbitCount_mul_swap_of_sameCycle hab,
    orbitCount_mul_swap_add_one_of_not_sameCycle⟩⟩
  rintro σ rfl
  simp only [orbitCount_eq_card_parts_partition]
  refine ⟨?_, ?_, ?_, ?_, ⟨⟨2, ?_⟩, ?_, ⟨1, ?_⟩⟩, ?_, ?_, ?_⟩
  all_goals decide +kernel

/-- One permutation arises from another by multiplying it with an exchange, on either side. -/
def TimesExchange {X : Type*} [DecidableEq X] (σ σ' : Perm X) : Prop :=
  ∃ τ : Perm X, τ.IsSwap ∧ (σ' = σ * τ ∨ σ' = τ * σ)

/-- Multiplying with an exchange changes the number of cycles by exactly one. -/
theorem TimesExchange.count {X : Type*} [Finite X] [DecidableEq X] {σ σ' : Perm X}
    (h : TimesExchange σ σ') :
    orbitCount σ' = orbitCount σ + 1 ∨ orbitCount σ' + 1 = orbitCount σ := by
  obtain ⟨τ, ⟨a, b, hab, rfl⟩, rfl | rfl⟩ := h
  · by_cases hs : σ.SameCycle a b
    · exact Or.inl (orbitCount_mul_swap_of_sameCycle hab hs)
    · exact Or.inr (orbitCount_mul_swap_add_one_of_not_sameCycle hs)
  · by_cases hs : σ.SameCycle a b
    · exact Or.inl (orbitCount_swap_mul_of_sameCycle hab hs)
    · exact Or.inr (orbitCount_swap_mul_add_one_of_not_sameCycle hs)

/-- `from-one-circle`: a permutation of a finite set with `5` cycles, multiplied three times by an
exchange, on whichever side, has `2`, `4`, `6` or `8` cycles, so never `3` or `5`. Each of the four
numbers occurs, already with all exchanges on the right. Each exchange changes the number of cycles
by exactly one. For `8` cycles there must be at least eight points. The permutation in the example
for `8` is a cycle with four points and four fixed points. A long cycle is not necessary: the last
part gets from `5` to `8` with `(1 2)(3 4)(5 6)` on eight points. -/
theorem from_one_circle :
    (∀ (X : Type*) [Finite X] [DecidableEq X] (σ₀ σ₁ σ₂ σ₃ : Perm X), orbitCount σ₀ = 5 →
      TimesExchange σ₀ σ₁ → TimesExchange σ₁ σ₂ → TimesExchange σ₂ σ₃ →
      orbitCount σ₃ ∈ ({2, 4, 6, 8} : Finset ℕ) ∧ orbitCount σ₃ ≠ 3 ∧ orbitCount σ₃ ≠ 5 ∧
        (orbitCount σ₃ = 8 → 8 ≤ Nat.card X)) ∧
    (∀ k ∈ ({2, 4, 6, 8} : Finset ℕ), ∃ (n : ℕ) (σ τ₁ τ₂ τ₃ : Perm (Fin n)),
      τ₁.IsSwap ∧ τ₂.IsSwap ∧ τ₃.IsSwap ∧ orbitCount σ = 5 ∧
      orbitCount (σ * τ₁ * τ₂ * τ₃) = k) ∧
    (∀ (X : Type*) [Finite X] [DecidableEq X] (σ σ' : Perm X), TimesExchange σ σ' →
      orbitCount σ' = orbitCount σ + 1 ∨ orbitCount σ' + 1 = orbitCount σ) ∧
    (orbitCount ([0, 1, 2, 3].formPerm : Perm (Fin 8)) = 5 ∧
      orbitCount ([0, 1, 2, 3].formPerm * swap 2 3 * swap 1 2 * swap 0 1 : Perm (Fin 8)) = 8) ∧
    (orbitCount (swap 0 1 * swap 2 3 * swap 4 5 : Perm (Fin 8)) = 5 ∧
      (swap 0 1 * swap 2 3 * swap 4 5 : Perm (Fin 8)).cycleType = {2, 2, 2} ∧
      orbitCount (swap 0 1 * swap 2 3 * swap 4 5 * swap 4 5 * swap 2 3 * swap 0 1 :
        Perm (Fin 8)) = 8) := by
  have sw : ∀ {n : ℕ} (a b : Fin n), a ≠ b → (swap a b).IsSwap := fun a b h => ⟨a, b, h, rfl⟩
  have four : orbitCount ([0, 1, 2, 3].formPerm : Perm (Fin 8)) = 5 ∧
      orbitCount ([0, 1, 2, 3].formPerm * swap 2 3 * swap 1 2 * swap 0 1 :
        Perm (Fin 8)) = 8 := by
    simp only [orbitCount_eq_card_parts_partition]
    decide +kernel
  refine ⟨?_, ?_, fun X _ _ σ σ' h => h.count, four, ?_⟩
  · intro X _ _ σ₀ σ₁ σ₂ σ₃ h h1 h2 h3
    have a1 := h1.count
    have a2 := h2.count
    have a3 := h3.count
    have a4 := orbitCount_le_card σ₃
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  · intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl
    · refine ⟨5, 1, swap 0 1, swap 1 2, swap 2 3, sw _ _ (by decide), sw _ _ (by decide),
        sw _ _ (by decide), ?_⟩
      simp only [orbitCount_eq_card_parts_partition]
      decide +kernel
    · refine ⟨5, 1, swap 0 1, swap 1 2, swap 1 2, sw _ _ (by decide), sw _ _ (by decide),
        sw _ _ (by decide), ?_⟩
      simp only [orbitCount_eq_card_parts_partition]
      decide +kernel
    · refine ⟨6, swap 0 1, swap 0 1, swap 0 1, swap 0 1, sw _ _ (by decide), sw _ _ (by decide),
        sw _ _ (by decide), ?_⟩
      simp only [orbitCount_eq_card_parts_partition]
      decide +kernel
    · exact ⟨8, [0, 1, 2, 3].formPerm, swap 2 3, swap 1 2, swap 0 1, sw _ _ (by decide),
        sw _ _ (by decide), sw _ _ (by decide), four⟩
  · simp only [orbitCount_eq_card_parts_partition]
    decide +kernel

/-! ### Even or odd? -/

/-- The least number of exchanges of two points whose product is `σ` is `m`. -/
def LeastExchanges {X : Type*} [DecidableEq X] (σ : Perm X) (m : ℕ) : Prop :=
  IsLeast {m : ℕ | ∃ L : List (Perm X), (∀ g ∈ L, g.IsSwap) ∧ L.prod = σ ∧ L.length = m} m

/-- The least number of exchanges for a cycle is one less than the number of its points. -/
theorem least_of_isCycle {X : Type*} [Fintype X] [DecidableEq X] {c : Perm X} (hc : c.IsCycle) :
    LeastExchanges c (c.supportFinset.card - 1) := by
  have h := isLeast_card_sub_orbitCount c
  have h1 : orbitCount c = 1 + (Fintype.card X - c.supportFinset.card) := by
    rw [orbitCount_eq_card_parts_partition, parts_partition, hc.cycleType]
    simp [add_comm]
  have h2 : c.supportFinset.card ≤ Fintype.card X := Finset.card_le_univ _
  have h3 := hc.two_le_card_supportFinset
  rw [h1, Nat.card_eq_fintype_card] at h
  have h4 : Fintype.card X - (1 + (Fintype.card X - c.supportFinset.card)) =
    c.supportFinset.card - 1 := by omega
  rwa [h4] at h

/-- `odd-ones`: `(1 2 3 4)`, `(1 2)(3 4 5)` and `(1 2 3)(1 2)` are odd, and `(1 2 3 4 5)` and
`(1 2)(3 4)` are not; they are even. The reasons: on every finite set a cycle with `k` points is a
product of `k - 1` exchanges and not of fewer, so it is odd exactly when `k` is even; and a product
of a product of `m` exchanges and a product of `m'` exchanges is one of `m + m'`, whether the
factors share points or not. All five are taken as permutations of five points. Point `i` of the
drill is `i - 1` here. -/
theorem odd_ones :
    IsOddPerm ([0, 1, 2, 3].formPerm : Perm (Fin 5)) ∧
    (¬ IsOddPerm ([0, 1, 2, 3, 4].formPerm : Perm (Fin 5)) ∧
      IsEvenPerm ([0, 1, 2, 3, 4].formPerm : Perm (Fin 5))) ∧
    (¬ IsOddPerm ([0, 1].formPerm * [2, 3].formPerm : Perm (Fin 5)) ∧
      IsEvenPerm ([0, 1].formPerm * [2, 3].formPerm : Perm (Fin 5))) ∧
    IsOddPerm ([0, 1].formPerm * [2, 3, 4].formPerm : Perm (Fin 5)) ∧
    IsOddPerm ([0, 1, 2].formPerm * [0, 1].formPerm : Perm (Fin 5)) ∧
    (∀ (X : Type*) [Fintype X] [DecidableEq X] (c : Perm X), c.IsCycle →
      LeastExchanges c (c.supportFinset.card - 1) ∧
      (IsOddPerm c ↔ Even c.supportFinset.card)) ∧
    (∀ (X : Type*) [DecidableEq X] (L M : List (Perm X)), (∀ g ∈ L, g.IsSwap) →
      (∀ g ∈ M, g.IsSwap) → (∀ g ∈ L ++ M, g.IsSwap) ∧ (L ++ M).prod = L.prod * M.prod ∧
        (L ++ M).length = L.length + M.length) := by
  simp only [isOddPerm_iff, isEvenPerm_iff]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, fun X _ _ c hc => ⟨least_of_isCycle hc, ?_⟩, fun X _ L M hL hM =>
      ⟨fun g hg => (List.mem_append.1 hg).elim (hL g) (hM g), List.prod_append,
        List.length_append⟩⟩
  rw [hc.sign]
  rcases Nat.even_or_odd c.supportFinset.card with h | h
  · simp [h]
  · rw [h.neg_one_pow, neg_neg]
    exact iff_of_false (by decide) (Nat.not_even_iff_odd.2 h)

/-- `least-exchanges`: the least numbers of exchanges are `5` for `(1 2 3)(4 5 6 7)`, `4` for
`(1 8)(2 7)(3 6)(4 5)` and `7` for `(1 2 3 4 5 6 7 8)`, as permutations of eight points. On every
finite set the least number is the number of points minus the number of cycles, fixed points
counted; here the numbers of cycles are `3`, `4` and `1`. Point `i` of the drill is `i - 1` here. -/
theorem least_exchanges :
    LeastExchanges ([0, 1, 2].formPerm * [3, 4, 5, 6].formPerm : Perm (Fin 8)) 5 ∧
    LeastExchanges (swap 0 7 * swap 1 6 * swap 2 5 * swap 3 4 : Perm (Fin 8)) 4 ∧
    LeastExchanges ([0, 1, 2, 3, 4, 5, 6, 7].formPerm : Perm (Fin 8)) 7 ∧
    orbitCount ([0, 1, 2].formPerm * [3, 4, 5, 6].formPerm : Perm (Fin 8)) = 3 ∧
    orbitCount (swap 0 7 * swap 1 6 * swap 2 5 * swap 3 4 : Perm (Fin 8)) = 4 ∧
    orbitCount ([0, 1, 2, 3, 4, 5, 6, 7].formPerm : Perm (Fin 8)) = 1 ∧
    (∀ (X : Type*) [Finite X] [DecidableEq X] (σ : Perm X),
      LeastExchanges σ (Nat.card X - orbitCount σ)) := by
  have h1 : orbitCount ([0, 1, 2].formPerm * [3, 4, 5, 6].formPerm : Perm (Fin 8)) = 3 := by
    rw [orbitCount_eq_card_parts_partition]; decide +kernel
  have h2 : orbitCount (swap 0 7 * swap 1 6 * swap 2 5 * swap 3 4 : Perm (Fin 8)) = 4 := by
    rw [orbitCount_eq_card_parts_partition]; decide +kernel
  have h3 : orbitCount ([0, 1, 2, 3, 4, 5, 6, 7].formPerm : Perm (Fin 8)) = 1 := by
    rw [orbitCount_eq_card_parts_partition]; decide +kernel
  have key : ∀ (σ : Perm (Fin 8)) (c : ℕ), orbitCount σ = c → LeastExchanges σ (8 - c) := by
    rintro σ _ rfl
    simpa [LeastExchanges] using isLeast_card_sub_orbitCount σ
  exact ⟨key _ _ h1, key _ _ h2, key _ _ h3, h1, h2, h3,
    fun X _ _ σ => isLeast_card_sub_orbitCount σ⟩

/-- `always-even`: for all permutations `σ`, `τ` of a finite set, `σ²` and `σ τ σ⁻¹ τ⁻¹` are even,
and `σ` is even if `σ³ = e`. The other two options are not always even: `σ τ σ⁻¹` is even exactly
when `τ` is, `σ τ` is odd exactly when one of the two is odd and the other is not, and with two
points there are `σ` and `τ` for which both products are odd. Also `σ⁻¹` is even exactly when `σ`
is. -/
theorem always_even :
    (∀ (X : Type*) [Finite X] [DecidableEq X] (σ τ : Perm X),
      IsEvenPerm (σ ^ 2) ∧ IsEvenPerm (σ * τ * σ⁻¹ * τ⁻¹) ∧ (σ ^ 3 = 1 → IsEvenPerm σ) ∧
      (IsEvenPerm (σ * τ * σ⁻¹) ↔ IsEvenPerm τ) ∧
      (IsOddPerm (σ * τ) ↔ (IsOddPerm σ ∧ ¬ IsOddPerm τ) ∨ (IsOddPerm τ ∧ ¬ IsOddPerm σ)) ∧
      (IsEvenPerm σ⁻¹ ↔ IsEvenPerm σ)) ∧
    (∃ σ τ : Perm (Fin 2), IsOddPerm (σ * τ * σ⁻¹) ∧ ¬ IsEvenPerm (σ * τ * σ⁻¹)) ∧
    (∃ σ τ : Perm (Fin 2), IsOddPerm (σ * τ) ∧ ¬ IsEvenPerm (σ * τ)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro X _ _ σ τ
    have := Fintype.ofFinite X
    simp only [isEvenPerm_iff, isOddPerm_iff, map_mul, map_pow, sign_inv]
    refine ⟨?_, ?_, fun h => ?_, ?_, ?_, trivial⟩
    · rcases Int.units_eq_one_or (sign σ) with h | h <;> rw [h] <;> decide
    · rcases Int.units_eq_one_or (sign σ) with h | h <;>
        rcases Int.units_eq_one_or (sign τ) with h' | h' <;> rw [h, h'] <;> decide
    · have h3 := congrArg sign h
      rw [map_pow, Perm.sign_one] at h3
      revert h3
      rcases Int.units_eq_one_or (sign σ) with h | h <;> rw [h] <;> decide
    · rcases Int.units_eq_one_or (sign σ) with h | h <;>
        rcases Int.units_eq_one_or (sign τ) with h' | h' <;> rw [h, h'] <;> decide
    · rcases Int.units_eq_one_or (sign σ) with h | h <;>
        rcases Int.units_eq_one_or (sign τ) with h' | h' <;> rw [h, h'] <;> decide
  · refine ⟨1, swap 0 1, ?_⟩
    rw [isOddPerm_iff, isEvenPerm_iff]
    decide
  · refine ⟨1, swap 0 1, ?_⟩
    rw [isOddPerm_iff, isEvenPerm_iff]
    decide

/-! ### Pairs in the wrong order -/

/-- The number of pairs of places `i < j` in a row such that the number in place `i` is larger than
the number in place `j`. -/
def wrongPairs {n : ℕ} (row : Fin n → ℕ) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ row p.2 < row p.1).card

/-- The number of pairs in the wrong order, counted by the place on the left. -/
theorem wrongPairs_eq_sum {n : ℕ} (row : Fin n → ℕ) :
    wrongPairs row = ∑ i, (Finset.univ.filter fun j => i < j ∧ row j < row i).card := by
  simp only [wrongPairs, Finset.card_filter, Fintype.sum_prod_type]

/-- In a row that falls from the left to the right every pair is in the wrong order, and there are
`n (n - 1) / 2` pairs. -/
theorem wrongPairs_of_strictAnti {n : ℕ} (row : Fin n → ℕ) (h : StrictAnti row) :
    wrongPairs row = n * (n - 1) / 2 := by
  have h1 : ∀ i : Fin n,
      (Finset.univ.filter fun j => i < j ∧ row j < row i).card = n - 1 - i := by
    intro i
    rw [← Fin.card_Ioi]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioi]
    exact ⟨fun q => q.1, fun q => ⟨q, h q⟩⟩
  rw [wrongPairs_eq_sum, Finset.sum_congr rfl fun i _ => h1 i,
    Fin.sum_univ_eq_sum_range (fun i => n - 1 - i) n, Finset.sum_range_reflect (fun i => i) n,
    Finset.sum_range_id]

/-- `count-the-pairs`: the rows `2 4 1 3`, `5 4 3 2 1` and `5 1 2 3 4` have `3`, `10` and `4` pairs
in the wrong order. In the first row they are `2, 1` and `4, 1` and `4, 3`. A row of `n` numbers
that falls from the left to the right has `n (n - 1) / 2` such pairs, and `5 · 4 / 2 = 10`. In the
third row each pair in the wrong order has `5` on the left. The way of counting in the note is right
for every row: add up, over all places, how many smaller numbers come later. -/
theorem count_the_pairs :
    wrongPairs ![2, 4, 1, 3] = 3 ∧ wrongPairs ![5, 4, 3, 2, 1] = 10 ∧
    wrongPairs ![5, 1, 2, 3, 4] = 4 ∧
    (∀ i j : Fin 4, i < j → ((![2, 4, 1, 3] : Fin 4 → ℕ) j < (![2, 4, 1, 3] : Fin 4 → ℕ) i ↔
      ((![2, 4, 1, 3] : Fin 4 → ℕ) i, (![2, 4, 1, 3] : Fin 4 → ℕ) j) ∈
        ({(2, 1), (4, 1), (4, 3)} : Finset (ℕ × ℕ)))) ∧
    (∀ (n : ℕ) (row : Fin n → ℕ), StrictAnti row → wrongPairs row = n * (n - 1) / 2) ∧
    5 * 4 / 2 = 10 ∧
    (∀ i j : Fin 5, i < j →
      ((![5, 1, 2, 3, 4] : Fin 5 → ℕ) j < (![5, 1, 2, 3, 4] : Fin 5 → ℕ) i ↔ i = 0)) ∧
    (∀ (n : ℕ) (row : Fin n → ℕ),
      wrongPairs row = ∑ i, (Finset.univ.filter fun j => i < j ∧ row j < row i).card) :=
  ⟨by decide, by decide, by decide, by decide, fun _ => wrongPairs_of_strictAnti, by norm_num,
    by decide, fun _ => wrongPairs_eq_sum⟩

/-- The sign of a permutation of `n` numbers in a row is `-1` to the number of pairs in the wrong
order. -/
theorem sign_eq_wrongPairs {n : ℕ} (σ : Perm (Fin n)) :
    sign σ = (-1) ^ wrongPairs fun i => (σ i : ℕ) := by
  rw [sign_eq_prod_prod_Ioi, wrongPairs_eq_sum, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h : (Finset.univ.filter fun j => i < j ∧ (σ j : ℕ) < σ i) =
      (Finset.Ioi i).filter fun j => ¬ σ i < σ j := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioi, not_lt]
    refine and_congr_right fun hij => ?_
    have : σ j ≠ σ i := σ.injective.ne hij.ne'
    omega
  rw [h, Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]

/-- `turn-the-row-round`: the permutation of `n` places that brings a row into the opposite order
sends place `i` to place `n - 1 - i`, places counted from `0`. All `n (n - 1) / 2` pairs are in the
wrong order, and a permutation is even exactly when its number of such pairs is even. So the
reversal is even exactly when `n` or `n - 1` is divisible by `4`: for `4`, `5`, `8` and not for
`2`, `3`, `6`, `7`. The numbers of pairs for `n = 2, …, 8` are `1, 3, 6, 10, 15, 21, 28`. For these
`n` the reversal is also the product of the exchanges of the first with the last, the second with
the last but one, and so on, and these are `1, 1, 2, 2, 3, 3, 4` exchanges. -/
theorem turn_the_row_round :
    (∀ (n : ℕ) (i : Fin n), ((Fin.revPerm i : Fin n) : ℕ) = n - 1 - i) ∧
    (IsEvenPerm (Fin.revPerm : Perm (Fin 4)) ∧ IsEvenPerm (Fin.revPerm : Perm (Fin 5)) ∧
      IsEvenPerm (Fin.revPerm : Perm (Fin 8))) ∧
    (¬ IsEvenPerm (Fin.revPerm : Perm (Fin 2)) ∧ ¬ IsEvenPerm (Fin.revPerm : Perm (Fin 3)) ∧
      ¬ IsEvenPerm (Fin.revPerm : Perm (Fin 6)) ∧ ¬ IsEvenPerm (Fin.revPerm : Perm (Fin 7))) ∧
    (∀ n : ℕ, wrongPairs (fun i : Fin n => ((Fin.revPerm i : Fin n) : ℕ)) = n * (n - 1) / 2 ∧
      (IsEvenPerm (Fin.revPerm : Perm (Fin n)) ↔ 4 ∣ n ∨ 4 ∣ n - 1)) ∧
    (∀ (n : ℕ) (σ : Perm (Fin n)), IsEvenPerm σ ↔ Even (wrongPairs fun i => (σ i : ℕ))) ∧
    ([2, 3, 4, 5, 6, 7, 8].map fun n => n * (n - 1) / 2) = [1, 3, 6, 10, 15, 21, 28] ∧
    ((swap 0 1 : Perm (Fin 2)) = Fin.revPerm ∧ (swap 0 2 : Perm (Fin 3)) = Fin.revPerm ∧
      (swap 0 3 * swap 1 2 : Perm (Fin 4)) = Fin.revPerm ∧
      (swap 0 4 * swap 1 3 : Perm (Fin 5)) = Fin.revPerm ∧
      (swap 0 5 * swap 1 4 * swap 2 3 : Perm (Fin 6)) = Fin.revPerm ∧
      (swap 0 6 * swap 1 5 * swap 2 4 : Perm (Fin 7)) = Fin.revPerm ∧
      (swap 0 7 * swap 1 6 * swap 2 5 * swap 3 4 : Perm (Fin 8)) = Fin.revPerm) := by
  have rev : ∀ (n : ℕ) (i : Fin n), ((Fin.revPerm i : Fin n) : ℕ) = n - 1 - i := by
    intro n i
    rw [Fin.revPerm_apply, Fin.val_rev]
    omega
  have pairs : ∀ n : ℕ, wrongPairs (fun i : Fin n => ((Fin.revPerm i : Fin n) : ℕ)) =
      n * (n - 1) / 2 := by
    refine fun n => wrongPairs_of_strictAnti _ fun i j hij => ?_
    simp only [rev]
    omega
  have even : ∀ (n : ℕ) (σ : Perm (Fin n)),
      IsEvenPerm σ ↔ Even (wrongPairs fun i => (σ i : ℕ)) := by
    intro n σ
    rw [isEvenPerm_iff, sign_eq_wrongPairs]
    rcases Nat.even_or_odd (wrongPairs fun i => (σ i : ℕ)) with h | h
    · simp [h]
    · rw [h.neg_one_pow]
      exact iff_of_false (by decide) (Nat.not_even_iff_odd.2 h)
  have key : ∀ n : ℕ, IsEvenPerm (Fin.revPerm : Perm (Fin n)) ↔ 4 ∣ n ∨ 4 ∣ n - 1 := by
    intro n
    rw [even, pairs]
    obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ n = 4 * q + r :=
      ⟨n / 4, n % 4, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 4).symm⟩
    interval_cases r
    · have h : (4 * q + 0) * (4 * q + 0 - 1) / 2 = 2 * (q * (4 * q - 1)) := by
        rw [Nat.add_zero, show 4 * q * (4 * q - 1) = 2 * (2 * (q * (4 * q - 1))) by ring,
          Nat.mul_div_cancel_left _ (by norm_num)]
      rw [h]
      exact iff_of_true (even_two_mul _) (Or.inl ⟨q, rfl⟩)
    · have h : (4 * q + 1) * (4 * q + 1 - 1) / 2 = 2 * (q * (4 * q + 1)) := by
        rw [Nat.add_sub_cancel, show (4 * q + 1) * (4 * q) = 2 * (2 * (q * (4 * q + 1))) by ring,
          Nat.mul_div_cancel_left _ (by norm_num)]
      rw [h]
      exact iff_of_true (even_two_mul _) (Or.inr ⟨q, rfl⟩)
    · have h : (4 * q + 2) * (4 * q + 2 - 1) / 2 = 2 * (4 * q * q + 3 * q) + 1 := by
        rw [show 4 * q + 2 - 1 = 4 * q + 1 by omega,
          show (4 * q + 2) * (4 * q + 1) = 2 * (2 * (4 * q * q + 3 * q) + 1) by ring,
          Nat.mul_div_cancel_left _ (by norm_num)]
      rw [h]
      exact iff_of_false (Nat.not_even_two_mul_add_one _) (by omega)
    · have h : (4 * q + 3) * (4 * q + 3 - 1) / 2 = 2 * (4 * q * q + 5 * q + 1) + 1 := by
        rw [show 4 * q + 3 - 1 = 4 * q + 2 by omega,
          show (4 * q + 3) * (4 * q + 2) = 2 * (2 * (4 * q * q + 5 * q + 1) + 1) by ring,
          Nat.mul_div_cancel_left _ (by norm_num)]
      rw [h]
      exact iff_of_false (Nat.not_even_two_mul_add_one _) (by omega)
  refine ⟨rev, ?_, ?_, fun n => ⟨pairs n, key n⟩, even, by decide, by decide +kernel⟩
  · simp only [key]
    decide
  · simp only [key]
    decide

/-! ### What the sign forbids -/

/-- The sixteen cells of the frame: row and column, counted from `0`. -/
abbrev Cell := Fin 4 × Fin 4

/-- Two cells are neighbours if they lie side by side in one row or one above the other in one
column. -/
def Neighbours (c d : Cell) : Prop :=
  (c.1 = d.1 ∧ (c.2.val + 1 = d.2.val ∨ d.2.val + 1 = c.2.val)) ∨
    (c.2 = d.2 ∧ (c.1.val + 1 = d.1.val ∨ d.1.val + 1 = c.1.val))

instance (c d : Cell) : Decidable (Neighbours c d) := by unfold Neighbours; infer_instance

/-- An arrangement says what lies in each cell: a tile, or nothing. The tile with the number `k` of
the drill is `k - 1` here. -/
abbrev Board := Cell → Option (Fin 15)

/-- All tiles in order, row by row, and the cell at the lower right empty. -/
def inOrder : Board := fun c =>
  if h : 4 * c.1.val + c.2.val < 15 then some ⟨4 * c.1.val + c.2.val, h⟩ else none

/-- A move: the cell `c` is empty, and the tile of a neighbouring cell `d` is shifted into it. -/
def Move (b b' : Board) : Prop :=
  ∃ c d : Cell, Neighbours c d ∧ b c = none ∧ b' = b ∘ swap c d

/-- `Moves m b b'`: one can come from `b` to `b'` with exactly `m` moves. -/
inductive Moves : ℕ → Board → Board → Prop
  | zero (b : Board) : Moves 0 b b
  | next {m : ℕ} {b b' b'' : Board} : Moves m b b' → Move b' b'' → Moves (m + 1) b b''

/-- The arrangement in which the place of each tile `t` of the first order is taken by the tile
`p t`, and the empty cell is at the lower right again. -/
def changed (p : Perm (Fin 15)) : Board := fun c => (inOrder c).map p

/-- After `m` moves there is one empty cell, and its colour on the chessboard is that of the first
empty cell if `m` is even, and the other one if `m` is odd. -/
theorem Moves.colour {m : ℕ} {b : Board} (h : Moves m inOrder b) :
    (∀ c d, b c = none → b d = none → c = d) ∧
      ∀ c, b c = none → (c.1.val + c.2.val + m) % 2 = 0 := by
  generalize hs : inOrder = s at h
  induction h with
  | zero b =>
    subst hs
    constructor
    · decide +kernel
    · decide +kernel
  | @next m b b' b'' _ hm ih =>
    obtain ⟨h1, h2⟩ := ih hs
    obtain ⟨c, d, hn, hc, rfl⟩ := hm
    have hole : ∀ x, (b' ∘ swap c d) x = none → x = d := by
      intro x hx
      have := h1 _ _ hx hc
      rw [swap_apply_eq_iff, swap_apply_left] at this
      exact this
    refine ⟨fun x y hx hy => (hole x hx).trans (hole y hy).symm, fun x hx => ?_⟩
    rw [hole x hx]
    have h3 := h2 c hc
    rcases hn with ⟨e, h | h⟩ | ⟨e, h | h⟩ <;> rw [← e] <;> omega

/-- Moves can be done one after the other. -/
theorem Moves.trans {m n : ℕ} {a b c : Board} (h : Moves m a b) (k : Moves n b c) :
    Moves (m + n) a c := by
  induction k with
  | zero => exact h
  | next _ hm ih => exact .next (ih h) hm

/-- Every move can be taken back. -/
theorem Move.symm {b b' : Board} (h : Move b b') : Move b' b := by
  obtain ⟨c, d, hn, hc, rfl⟩ := h
  refine ⟨d, c, ?_, by simpa using hc, ?_⟩
  · rcases hn with ⟨e, h⟩ | ⟨e, h⟩
    · exact Or.inl ⟨e.symm, h.symm⟩
    · exact Or.inr ⟨e.symm, h.symm⟩
  · funext x
    simp [swap_comm d c]

/-- A sequence of moves can be taken back. -/
theorem Moves.symm {m : ℕ} {b b' : Board} (h : Moves m b b') : ∃ n, Moves n b' b := by
  induction h with
  | zero b => exact ⟨0, .zero b⟩
  | next _ hm ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨_, (Moves.next (.zero _) hm.symm).trans hn⟩

/-- The numbering of the cells along a snake, which `Arche.Lessons.Games.Fifteen` uses: the first
row from the left to the right, the second from the right to the left, and so on. -/
def snake : Cell ≃ Fin 16 where
  toFun c := if c.1.val % 2 = 0 then ⟨4 * c.1.val + c.2.val, by omega⟩
    else ⟨4 * c.1.val + (3 - c.2.val), by omega⟩
  invFun i := (⟨i.val / 4, by omega⟩,
    if i.val / 4 % 2 = 0 then ⟨i.val % 4, by omega⟩ else ⟨3 - i.val % 4, by omega⟩)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

open Arche.Lessons.Games.Fifteen in
/-- The neighbours are the same in both descriptions. -/
theorem neighbours_iff (c d : Cell) : Neighbours c d ↔ edge (snake c) (snake d) := by
  unfold edge Nat.dist
  revert c d
  decide +kernel

open Arche.Lessons.Games.Fifteen in
/-- A path of the empty cell takes the cell where it begins to the cell where it ends. -/
theorem path_apply {i j : Fin 16} {p : Perm (Fin 16)} (h : Path i j p) : p i = j := by
  induction h with
  | stay => rfl
  | step _ => exact swap_apply_left _ _
  | cat _ _ h1 h2 => rw [Perm.mul_apply, h1, h2]
  | back _ h => rw [Perm.inv_eq_iff_eq, h]

/-- An arrangement after the things in the cells have been moved by `p`, cells numbered along the
snake. -/
def carried (b : Board) (p : Perm (Fin 16)) : Board := fun c => b (snake.symm (p⁻¹ (snake c)))

/-- Carrying twice is carrying along the product. -/
theorem carried_carried (b : Board) (p q : Perm (Fin 16)) :
    carried (carried b p) q = carried b (q * p) := by
  funext c
  simp [carried]

/-- Carrying along the identity changes nothing. -/
theorem carried_one (b : Board) : carried b 1 = b := by
  funext c
  simp [carried]

/-- Exchanging the things in two cells. -/
theorem carried_swap (b : Board) (c d : Cell) :
    carried b (swap (snake c) (snake d)) = b ∘ swap c d := by
  funext x
  have h : swap (snake c) (snake d) (snake x) = snake (swap c d x) :=
    (snake.injective.map_swap c d x).symm
  rw [carried, swap_inv, Function.comp_apply, h, Equiv.symm_apply_apply]

open Arche.Lessons.Games.Fifteen in
/-- A path of the empty cell is a sequence of moves. -/
theorem moves_of_path {i j : Fin 16} {p : Perm (Fin 16)} (h : Path i j p) :
    ∀ b : Board, b (snake.symm i) = none → ∃ m, Moves m b (carried b p) := by
  induction h with
  | stay i => exact fun b _ => ⟨0, by rw [carried_one]; exact .zero b⟩
  | @step i j e =>
    intro b hb
    refine ⟨1, .next (.zero b) ⟨snake.symm i, snake.symm j, ?_, hb, ?_⟩⟩
    · rw [neighbours_iff]
      simpa using e
    · rw [← carried_swap]
      simp
  | @cat i j k p q h1 _ ih1 ih2 =>
    intro b hb
    obtain ⟨m, hm⟩ := ih1 b hb
    obtain ⟨n, hn⟩ := ih2 (carried b p) (by
      rw [carried, Equiv.apply_symm_apply, ← path_apply h1, Perm.inv_eq_iff_eq.2 rfl]
      exact hb)
    rw [carried_carried] at hn
    exact ⟨_, hm.trans hn⟩
  | @back i j p h1 ih =>
    intro b hb
    obtain ⟨m, hm⟩ := ih (carried b p⁻¹) (by
      rw [carried, Equiv.apply_symm_apply, inv_inv, path_apply h1]
      exact hb)
    rw [carried_carried, mul_inv_cancel, carried_one] at hm
    exact hm.symm

open Arche.Lessons.Games.Fifteen in
/-- A sequence of moves from the first order is a path of the empty cell. -/
theorem path_of_moves {m : ℕ} {b : Board} (h : Moves m inOrder b) :
    ∃ j p, Path 12 j p ∧ b = carried inOrder p := by
  generalize hs : inOrder = s at h
  induction h with
  | zero b => exact ⟨12, 1, .stay _, by funext c; simp [carried]⟩
  | @next m b b' b'' _ hm ih =>
    obtain ⟨j, p, hp, rfl⟩ := ih hs
    obtain ⟨c, d, hn, hc, rfl⟩ := hm
    have hole : ∀ i : Fin 16, inOrder (snake.symm i) = none → i = 12 := by decide +kernel
    have hj : snake c = j := by
      subst hs
      have := hole _ hc
      rw [Perm.inv_eq_iff_eq, path_apply hp] at this
      exact this
    refine ⟨snake d, swap (snake c) (snake d) * p, ?_, ?_⟩
    · subst hj
      exact hp.cat (.step ((neighbours_iff c d).1 hn))
    · rw [← carried_carried, carried_swap]

/-- The first order as a bijection between the cells along the snake and the sixteen things: the
fifteen tiles and the empty place. -/
noncomputable def things : Fin 16 ≃ Option (Fin 15) :=
  Equiv.ofBijective (fun i => inOrder (snake.symm i)) (by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨by unfold Function.Injective; decide +kernel, by simp⟩)

/-- A change of the tiles can be reached exactly when it is even: one direction is the colouring,
the other is the theorem on the fifteen puzzle. -/
theorem reached_iff (p : Perm (Fin 15)) :
    (∃ m, Moves m inOrder (changed p)) ↔ IsEvenPerm p := by
  let q : Perm (Fin 16) := things.symm.permCongr (optionCongr p)⁻¹
  have hq : changed p = carried inOrder q := by
    funext c
    have h : things (q⁻¹ (snake c)) = optionCongr p (things (snake c)) := by
      have : q⁻¹ (snake c) = things.symm (optionCongr p (things (snake c))) := by
        rw [Perm.inv_eq_iff_eq]
        simp only [q, Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
        rw [Perm.inv_eq_iff_eq.2 rfl, Equiv.symm_apply_apply]
      rw [this, Equiv.apply_symm_apply]
    have h2 : things (snake c) = inOrder c := by simp [things]
    rw [h2] at h
    exact h.symm
  have h12 : things 12 = none := by
    change inOrder (snake.symm 12) = none
    decide +kernel
  have hfix : q 12 = 12 := by
    simp only [q, Equiv.permCongr_apply, Equiv.symm_symm, h12]
    rw [Equiv.symm_apply_eq, h12, Perm.inv_eq_iff_eq]
    rfl
  have hsign : sign q = sign p := by
    rw [sign_permCongr, sign_inv, optionCongr_sign]
  have hth := Arche.Lessons.Games.Fifteen.fifteen q hfix
  rw [isEvenPerm_iff, ← hsign, ← hth, hq]
  constructor
  · rintro ⟨m, hm⟩
    obtain ⟨j, r, hr, he⟩ := path_of_moves hm
    have hrq : r = q := by
      have : ∀ i, r⁻¹ i = q⁻¹ i := by
        intro i
        have := congrFun he (snake.symm i)
        simp only [carried, Equiv.apply_symm_apply] at this
        exact things.injective this.symm
      exact inv_injective (Equiv.ext this)
    subst hrq
    have := path_apply hr
    rw [hfix] at this
    subst this
    exact hr
  · intro h
    exact moves_of_path h inOrder h12

/-- `forbidden-arrangements`: from the first order of the fifteen puzzle a change of the tiles, with
the empty cell at the lower right again, can be reached exactly when it is an even permutation of
the tiles. So the first and the fourth change are impossible, and the second and the third are
possible. The first is one exchange, the fourth consists of seven exchanges, the second is a cycle
of length `3` and the third consists of two exchanges. The number of moves is even whenever the
empty cell is at the lower right again. Tile `k` of the drill is `k - 1` here, and `changed p` has
the tile `p t` in the place of the tile `t`. -/
theorem forbidden_arrangements :
    (¬ ∃ m, Moves m inOrder (changed (swap 13 14))) ∧
    (∃ m, Moves m inOrder (changed [13, 12, 14].formPerm)) ∧
    (∃ m, Moves m inOrder (changed (swap 0 3 * swap 1 2))) ∧
    (¬ ∃ m, Moves m inOrder (changed Fin.revPerm)) ∧
    (IsOddPerm (swap 13 14 : Perm (Fin 15)) ∧ IsEvenPerm ([13, 12, 14].formPerm : Perm (Fin 15)) ∧
      IsEvenPerm (swap 0 3 * swap 1 2 : Perm (Fin 15)) ∧
      IsOddPerm (Fin.revPerm : Perm (Fin 15))) ∧
    (swap 0 14 * swap 1 13 * swap 2 12 * swap 3 11 * swap 4 10 * swap 5 9 * swap 6 8 :
      Perm (Fin 15)) = Fin.revPerm ∧
    (changed [13, 12, 14].formPerm (3, 1) = some 12 ∧
      changed [13, 12, 14].formPerm (3, 2) = some 13 ∧
      changed [13, 12, 14].formPerm (3, 0) = some 14) ∧
    (∀ p : Perm (Fin 15), (∃ m, Moves m inOrder (changed p)) ↔ IsEvenPerm p) ∧
    (∀ (m : ℕ) (b : Board), Moves m inOrder b → b (3, 3) = none → Even m) := by
  have h1 : IsOddPerm (swap 13 14 : Perm (Fin 15)) := by
    rw [isOddPerm_iff]; exact sign_swap (by decide)
  have h2 : IsEvenPerm ([13, 12, 14].formPerm : Perm (Fin 15)) := by
    rw [isEvenPerm_iff]; decide +kernel
  have h3 : IsEvenPerm (swap 0 3 * swap 1 2 : Perm (Fin 15)) := by
    rw [isEvenPerm_iff]; decide +kernel
  have h4 : IsOddPerm (Fin.revPerm : Perm (Fin 15)) := by
    rw [isOddPerm_iff]; decide +kernel
  refine ⟨?_, (reached_iff _).2 h2, (reached_iff _).2 h3, ?_, ⟨h1, h2, h3, h4⟩, by decide +kernel,
    by decide +kernel, reached_iff, ?_⟩
  · rw [reached_iff]
    exact (isOddPerm_iff_not _).1 h1
  · rw [reached_iff]
    exact (isOddPerm_iff_not _).1 h4
  · intro m b hm hb
    have h := hm.colour.2 (3, 3) hb
    rw [Nat.even_iff]
    change (3 + 3 + m) % 2 = 0 at h
    omega

/-! ### One bit -/

/-- If a group of permutations of a finite set has an odd element, then multiplying by it gives a
bijection between its even and its odd elements. -/
theorem even_card_eq_odd_card {X : Type*} [Finite X] [DecidableEq X] (H : Subgroup (Perm X))
    (h : ∃ σ ∈ H, IsOddPerm σ) :
    Nat.card {σ : H // IsEvenPerm (σ : Perm X)} = Nat.card {σ : H // IsOddPerm (σ : Perm X)} := by
  have := Fintype.ofFinite X
  obtain ⟨σ, hσ, ho⟩ := h
  refine Nat.card_congr (Equiv.subtypeEquiv (Equiv.mulLeft (⟨σ, hσ⟩ : H)) fun τ => ?_)
  rw [isOddPerm_iff] at ho
  rw [isEvenPerm_iff, isOddPerm_iff, Equiv.coe_mulLeft, Subgroup.coe_mul, map_mul, ho]
  rcases Int.units_eq_one_or (sign (τ : Perm X)) with h | h <;> rw [h] <;> decide

/-- In such a group exactly half of the elements are even. -/
theorem two_mul_even_card {X : Type*} [Finite X] [DecidableEq X] (H : Subgroup (Perm X))
    (h : ∃ σ ∈ H, IsOddPerm σ) :
    2 * Nat.card {σ : H // IsEvenPerm (σ : Perm X)} = Nat.card H := by
  classical
  have := Fintype.ofFinite X
  have h1 := even_card_eq_odd_card H h
  have h2 := Nat.card_congr (Equiv.sumCompl fun σ : H => IsEvenPerm (σ : Perm X))
  rw [Nat.card_sum] at h2
  have h3 : Nat.card {σ : H // ¬ IsEvenPerm (σ : Perm X)} =
      Nat.card {σ : H // IsOddPerm (σ : Perm X)} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun σ => (isOddPerm_iff_not _).symm)
  omega

/-- `a-subgroup-with-an-odd-one`: a group of `24` permutations of a set with ten points, at least
one of them odd, has exactly `12` even elements. For every finite set and every group of
permutations of it with an odd element there are as many even as odd elements, and twice the number
of even ones is the number of all. Such a group with `24` elements exists on ten points. -/
theorem a_subgroup_with_an_odd_one :
    (∀ (X : Type*) [Finite X] [DecidableEq X], Nat.card X = 10 → ∀ H : Subgroup (Perm X),
      Nat.card H = 24 → (∃ σ ∈ H, IsOddPerm σ) →
      Nat.card {σ : H // IsEvenPerm (σ : Perm X)} = 12) ∧
    (∀ (X : Type*) [Finite X] [DecidableEq X] (H : Subgroup (Perm X)), (∃ σ ∈ H, IsOddPerm σ) →
      Nat.card {σ : H // IsEvenPerm (σ : Perm X)} = Nat.card {σ : H // IsOddPerm (σ : Perm X)} ∧
      2 * Nat.card {σ : H // IsEvenPerm (σ : Perm X)} = Nat.card H) ∧
    (∃ H : Subgroup (Perm (Fin 10)), Nat.card H = 24 ∧ ∃ σ ∈ H, IsOddPerm σ) := by
  refine ⟨?_, fun X _ _ H h => ⟨even_card_eq_odd_card H h, two_mul_even_card H h⟩, ?_⟩
  · intro X _ _ _ H h24 h
    have := two_mul_even_card H h
    omega
  · refine ⟨(ofSubtype : Perm {x : Fin 10 // x < 4} →* Perm (Fin 10)).range, ?_, swap 0 1, ?_, ?_⟩
    · rw [← Nat.card_congr (MonoidHom.ofInjective ofSubtype_injective).toEquiv,
        Nat.card_eq_fintype_card, Fintype.card_perm,
        show Fintype.card {x : Fin 10 // x < 4} = 4 by decide]
      rfl
    · exact ⟨swap ⟨0, by decide⟩ ⟨1, by decide⟩, by rw [ofSubtype_swap_eq]⟩
    · rw [isOddPerm_iff]
      exact sign_swap (by decide)

/-- The homomorphism from `{1, -1}` to a commutative group that sends `-1` to an element `a` with
`a * a = 1`. -/
def fromUnits {A : Type*} [CommGroup A] (a : A) (ha : a * a = 1) : ℤˣ →* A where
  toFun u := if u = 1 then 1 else a
  map_one' := by simp
  map_mul' u v := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl <;>
      simp [ha]

/-- A homomorphism to a commutative group has the same value for all exchanges. -/
theorem same_on_swaps {X A : Type*} [DecidableEq X] [CommGroup A] (f : Perm X →* A)
    {τ ρ : Perm X} (hτ : τ.IsSwap) (hρ : ρ.IsSwap) : f τ = f ρ := by
  obtain ⟨x, y, hxy, rfl⟩ := hτ
  obtain ⟨z, w, hzw, rfl⟩ := hρ
  exact isConj_iff_eq.1 (f.map_isConj (isConj_swap hxy hzw))

/-- Doing an exchange twice gives the identity, so its value `a` has `a * a = 1`. -/
theorem value_mul_self {X A : Type*} [DecidableEq X] [CommGroup A] (f : Perm X →* A)
    {τ : Perm X} (hτ : τ.IsSwap) : f τ * f τ = 1 := by
  obtain ⟨x, y, -, rfl⟩ := hτ
  rw [← map_mul, swap_mul_self, map_one]

/-- On a finite set two homomorphisms that agree on the exchanges are equal. -/
theorem hom_ext_swaps {X A : Type*} [Finite X] [DecidableEq X] [CommGroup A]
    {f g : Perm X →* A} (h : ∀ τ : Perm X, τ.IsSwap → f τ = g τ) : f = g :=
  MonoidHom.eq_of_eqOn_dense closure_isSwap fun τ hτ => h τ hτ

/-- The homomorphisms from the permutations of a finite set to a commutative group correspond to the
elements `a` of the group with `a * a = 1`, if the set has two different points `x`, `y`. -/
noncomputable def homsEquiv {X : Type*} [Fintype X] [DecidableEq X] {x y : X} (hxy : x ≠ y)
    (A : Type*) [CommGroup A] : (Perm X →* A) ≃ {a : A // a * a = 1} where
  toFun f := ⟨f (swap x y), value_mul_self f ⟨x, y, hxy, rfl⟩⟩
  invFun a := (fromUnits a.1 a.2).comp sign
  left_inv f := hom_ext_swaps fun τ hτ => by
    rw [MonoidHom.comp_apply, hτ.sign_eq, same_on_swaps f hτ ⟨x, y, hxy, rfl⟩]
    simp [fromUnits]
  right_inv a := Subtype.ext (by
    change fromUnits a.1 a.2 (sign (swap x y)) = a.1
    rw [sign_swap hxy]
    simp [fromUnits])

/-- `how-many-homomorphisms`: from the group of all permutations of a set with five points there are
`2` homomorphisms to `{1, -1}` with multiplication, `1` to the integers modulo `3`, `2` to the
integers modulo `4` and `1` to the integers, the last three with addition. The reasons, for every
finite set with at least two points and every commutative group: all exchanges have the same value
`a`, and `a a = 1`; two homomorphisms with the same value for one exchange are equal; and for each
`a` with `a a = 1` there is a homomorphism that is `a` for odd and the identity for even
permutations. The elements with `a a = 1`, or `a + a = 0`, are `1, -1` in the first group, only `0`
modulo `3`, `0` and `2` modulo `4`, and only `0` among the integers. -/
theorem how_many_homomorphisms :
    (∀ (X : Type*) [Finite X], Nat.card X = 5 →
      Nat.card (Perm X →* ℤˣ) = 2 ∧ Nat.card (Perm X →* Multiplicative (ZMod 3)) = 1 ∧
      Nat.card (Perm X →* Multiplicative (ZMod 4)) = 2 ∧
      Nat.card (Perm X →* Multiplicative ℤ) = 1) ∧
    (∀ (X A : Type*) [Finite X] [DecidableEq X] [CommGroup A],
      (∀ (f : Perm X →* A) (τ ρ : Perm X), τ.IsSwap → ρ.IsSwap → f τ = f ρ ∧ f τ * f τ = 1) ∧
      (∀ (f g : Perm X →* A) (τ : Perm X), τ.IsSwap → f τ = g τ → f = g) ∧
      (∀ a : A, a * a = 1 → ∃ f : Perm X →* A,
        (∀ σ, IsOddPerm σ → f σ = a) ∧ ∀ σ, IsEvenPerm σ → f σ = 1)) ∧
    ((∀ a : ℤˣ, a * a = 1) ∧ (∀ a : ZMod 3, a + a = 0 ↔ a = 0) ∧
      (∀ a : ZMod 4, a + a = 0 ↔ a = 0 ∨ a = 2) ∧ ∀ a : ℤ, a + a = 0 ↔ a = 0) := by
  refine ⟨?_, ?_, by decide, by decide, by decide, fun a => by omega⟩
  · intro X _ h5
    classical
    have := Fintype.ofFinite X
    obtain ⟨x, y, hxy⟩ : ∃ x y : X, x ≠ y :=
      Fintype.one_lt_card_iff.1 (by rw [← Nat.card_eq_fintype_card, h5]; norm_num)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Nat.card_congr (homsEquiv hxy ℤˣ), Nat.card_eq_fintype_card]
      decide
    · rw [Nat.card_congr (homsEquiv hxy (Multiplicative (ZMod 3)))]
      have : Nat.card {a : ZMod 3 // a + a = 0} = 1 := by
        rw [Nat.card_eq_fintype_card]; decide
      exact this
    · rw [Nat.card_congr (homsEquiv hxy (Multiplicative (ZMod 4)))]
      have : Nat.card {a : ZMod 4 // a + a = 0} = 2 := by
        rw [Nat.card_eq_fintype_card]; decide
      exact this
    · rw [Nat.card_congr (homsEquiv hxy (Multiplicative ℤ))]
      have : Nat.card {a : ℤ // a + a = 0} = 1 := by
        rw [Nat.card_eq_one_iff_unique]
        exact ⟨⟨fun a b => Subtype.ext (by have := a.2; have := b.2; omega)⟩, ⟨⟨0, rfl⟩⟩⟩
      exact this
  · intro X A _ _ _
    have := Fintype.ofFinite X
    refine ⟨fun f τ ρ hτ hρ => ⟨same_on_swaps f hτ hρ, value_mul_self f hτ⟩, ?_, ?_⟩
    · intro f g τ hτ h
      exact hom_ext_swaps fun ρ hρ => by
        rw [same_on_swaps f hρ hτ, h, same_on_swaps g hτ hρ]
    · intro a ha
      refine ⟨(fromUnits a ha).comp sign, fun σ hσ => ?_, fun σ hσ => ?_⟩
      · rw [MonoidHom.comp_apply, (isOddPerm_iff σ).1 hσ]
        simp [fromUnits]
      · rw [MonoidHom.comp_apply, (isEvenPerm_iff σ).1 hσ, map_one]

end Arche.Drills.Items.TwentyFiveExchanges
