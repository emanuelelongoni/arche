import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Set.Finite.List
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

set_option autoImplicit false

open Function

namespace Arche.Drills.Items.SameNumber

/-!
Certificates for the drills of `library/drills/dev.comb.tally.rules.same-number.yaml`.

The number of elements of a finite set is Mathlib's `Fintype.card`, `Nat.card` or, for a finite set of
numbers, `Finset.card`. A matching is a map that is `Bijective`; `Set.BijOn f s t` says that `f` gives
a bijective map from the set `s` to the set `t`.
-/

/-! ### Count something else -/

/-- `Breaks s n t`: from the pieces `s` one can come to the pieces `t` by `n` breaks. A piece `(r, c)`
has `r` rows of `c` squares. A break takes one piece and divides it into two, neither of them empty,
along a line between rows or between columns. -/
inductive Breaks : Multiset (ℕ × ℕ) → ℕ → Multiset (ℕ × ℕ) → Prop
  /-- no break -/
  | none (s : Multiset (ℕ × ℕ)) : Breaks s 0 s
  /-- a break between two rows, and then `n` more breaks -/
  | rows {s t : Multiset (ℕ × ℕ)} {n a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
      (h : Breaks ((a, c) ::ₘ (b, c) ::ₘ s) n t) : Breaks ((a + b, c) ::ₘ s) (n + 1) t
  /-- a break between two columns, and then `n` more breaks -/
  | columns {s t : Multiset (ℕ × ℕ)} {n r a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
      (h : Breaks ((r, a) ::ₘ (r, b) ::ₘ s) n t) : Breaks ((r, a + b) ::ₘ s) (n + 1) t

/-- The number of squares in all pieces together. -/
def squares (s : Multiset (ℕ × ℕ)) : ℕ := (s.map fun p => p.1 * p.2).sum

/-- Every break makes one piece more. -/
theorem Breaks.card {s t : Multiset (ℕ × ℕ)} {n : ℕ} (h : Breaks s n t) :
    Multiset.card t = Multiset.card s + n := by
  induction h with
  | none => simp
  | rows _ _ _ ih => simp only [Multiset.card_cons] at ih ⊢; omega
  | columns _ _ _ ih => simp only [Multiset.card_cons] at ih ⊢; omega

/-- No square is lost. -/
theorem Breaks.squares {s t : Multiset (ℕ × ℕ)} {n : ℕ} (h : Breaks s n t) :
    squares t = squares s := by
  induction h with
  | none => rfl
  | rows _ _ _ ih =>
    rw [ih]; simp only [SameNumber.squares, Multiset.map_cons, Multiset.sum_cons]; ring
  | columns _ _ _ ih =>
    rw [ih]; simp only [SameNumber.squares, Multiset.map_cons, Multiset.sum_cons]; ring

/-- When all squares are apart, there are as many pieces as squares. -/
theorem squares_apart {t : Multiset (ℕ × ℕ)} (h : ∀ p ∈ t, p = (1, 1)) :
    squares t = Multiset.card t := by
  rw [Multiset.eq_replicate_of_mem h]; simp [squares]

/-- As many breaks as squares, less the pieces at the beginning. -/
theorem breaks_number {s t : Multiset (ℕ × ℕ)} {n : ℕ} (h : Breaks s n t)
    (ht : ∀ p ∈ t, p = (1, 1)) : Multiset.card s + n = squares s := by
  rw [← h.card, ← h.squares, squares_apart ht]

/-- From any pieces one can go on until all squares are apart. -/
theorem exists_breaks : ∀ (k : ℕ) (s : Multiset (ℕ × ℕ)), (∀ p ∈ s, 1 ≤ p.1 ∧ 1 ≤ p.2) →
    squares s = Multiset.card s + k → ∃ n t, Breaks s n t ∧ ∀ p ∈ t, p = (1, 1) := by
  intro k
  induction k with
  | zero =>
    intro s hs hk
    refine ⟨0, s, .none s, ?_⟩
    have ge : ∀ u : Multiset (ℕ × ℕ), (∀ p ∈ u, 1 ≤ p.1 ∧ 1 ≤ p.2) → Multiset.card u ≤ squares u := by
      intro u
      induction u using Multiset.induction_on with
      | empty => simp
      | cons q u ih =>
        intro h
        have h1 := ih fun p hp => h p (Multiset.mem_cons_of_mem hp)
        have h2 := h q (Multiset.mem_cons_self q u)
        have h3 : 1 ≤ q.1 * q.2 := Nat.mul_pos h2.1 h2.2
        simp only [squares, Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons] at h1 ⊢
        omega
    intro p hp
    obtain ⟨u, rfl⟩ := Multiset.exists_cons_of_mem hp
    have h1 := ge u fun p hp => hs p (Multiset.mem_cons_of_mem hp)
    have h2 := hs p hp
    simp only [squares, Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons] at hk h1
    have h3 : p.1 * p.2 ≤ 1 := by omega
    have h4 : p.1 * p.2 = 1 := le_antisymm h3 (Nat.mul_pos h2.1 h2.2)
    exact Prod.ext (Nat.eq_one_of_mul_eq_one_right h4) (Nat.eq_one_of_mul_eq_one_left h4)
  | succ k ih =>
    intro s hs hk
    by_cases hall : ∀ p ∈ s, p = (1, 1)
    · exact ⟨0, s, .none s, hall⟩
    push Not at hall
    obtain ⟨⟨r, c⟩, hp, hne⟩ := hall
    obtain ⟨u, rfl⟩ := Multiset.exists_cons_of_mem hp
    have h2 := hs _ hp
    have hu : ∀ p ∈ u, 1 ≤ p.1 ∧ 1 ≤ p.2 := fun p hp => hs p (Multiset.mem_cons_of_mem hp)
    simp only at h2
    simp only [squares, Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons] at hk
    by_cases hr : 2 ≤ r
    · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ r by omega)
      obtain ⟨n, t, h, ht⟩ := ih ((a, c) ::ₘ (1, c) ::ₘ u) (by
        simp only [Multiset.forall_mem_cons]
        exact ⟨⟨by omega, h2.2⟩, ⟨le_rfl, h2.2⟩, hu⟩) (by
        simp only [squares, Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
        rw [add_mul] at hk; omega)
      exact ⟨n + 1, t, .rows (by omega) le_rfl h, ht⟩
    · obtain rfl : r = 1 := by omega
      have hc : c ≠ 1 := fun h => hne (by rw [h])
      obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' h2.2
      obtain ⟨n, t, h, ht⟩ := ih ((1, a) ::ₘ (1, 1) ::ₘ u) (by
        simp only [Multiset.forall_mem_cons]
        exact ⟨⟨le_rfl, by omega⟩, ⟨le_rfl, le_rfl⟩, hu⟩) (by
        simp only [squares, Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
        omega)
      exact ⟨n + 1, t, .columns (by omega) le_rfl h, ht⟩

/-- Drill `dev.comb.tally.rules.same-number/break-the-bar`. From one bar of `4` rows of `6` squares
every sequence of breaks that ends with all squares apart has `23` breaks, and from three such bars it
has `69`; and there are such sequences. A break adds one piece, whatever is broken. At the end there
are `24` pieces, or `72`. -/
theorem break_the_bar :
    ((∀ n t, Breaks {(4, 6)} n t → (∀ p ∈ t, p = (1, 1)) → n = 23 ∧ Multiset.card t = 24) ∧
      ∃ t, Breaks {(4, 6)} 23 t ∧ ∀ p ∈ t, p = (1, 1)) ∧
    ((∀ n t, Breaks {(4, 6), (4, 6), (4, 6)} n t → (∀ p ∈ t, p = (1, 1)) →
        n = 69 ∧ Multiset.card t = 72) ∧
      ∃ t, Breaks {(4, 6), (4, 6), (4, 6)} 69 t ∧ ∀ p ∈ t, p = (1, 1)) ∧
    (∀ s n t, Breaks s n t → Multiset.card t = Multiset.card s + n) := by
  have one : ∀ n t, Breaks {(4, 6)} n t → (∀ p ∈ t, p = (1, 1)) →
      n = 23 ∧ Multiset.card t = 24 := by
    intro n t h ht
    have h1 := breaks_number h ht
    have h2 := h.card
    simp [squares] at h1 h2
    omega
  have three : ∀ n t, Breaks {(4, 6), (4, 6), (4, 6)} n t → (∀ p ∈ t, p = (1, 1)) →
      n = 69 ∧ Multiset.card t = 72 := by
    intro n t h ht
    have h1 := breaks_number h ht
    have h2 := h.card
    simp [squares] at h1 h2
    omega
  refine ⟨⟨one, ?_⟩, ⟨three, ?_⟩, fun s n t h => h.card⟩
  · obtain ⟨n, t, h, ht⟩ := exists_breaks 23 {(4, 6)} (by simp) (by simp [squares])
    obtain rfl := (one n t h ht).1
    exact ⟨t, h, ht⟩
  · obtain ⟨n, t, h, ht⟩ := exists_breaks 69 {(4, 6), (4, 6), (4, 6)} (by simp) (by simp [squares])
    obtain rfl := (three n t h ht).1
    exact ⟨t, h, ht⟩

/-! ### Twice or never? -/

/-- The set `S` of the numbers from `1` to `5`. -/
def S : Finset ℕ := {1, 2, 3, 4, 5}

/-- Drill `dev.comb.tally.rules.same-number/is-it-a-matching`. Rules 0 and 1 give bijective maps: rule 0
is undone by the same rule, rule 1 by taking `5` away. Rule 2 (`A.sup id` is the largest element of `A`)
reaches every number from `2` to `5`, but sends `{1, 3}` and `{2, 3}`, and no other set, to `3`. Rule 3
sends `{1}` and `{1, 5}` to `{1, 5}`; it leaves a set that has `5` as it is. -/
theorem is_it_a_matching :
    (Set.BijOn (fun A => S \ A) (S.powersetCard 2) (S.powersetCard 3) ∧
      ∀ A ∈ S.powersetCard 2, S \ (S \ A) = A) ∧
    (Set.BijOn (fun A => insert 5 A) {A | A ⊆ S ∧ 5 ∉ A} {A | A ⊆ S ∧ 5 ∈ A} ∧
      ∀ A : Finset ℕ, 5 ∉ A → (insert 5 A).erase 5 = A) ∧
    (¬ Set.BijOn (fun A : Finset ℕ => A.sup id) (S.powersetCard 2) {2, 3, 4, 5} ∧
      Set.SurjOn (fun A : Finset ℕ => A.sup id) (S.powersetCard 2) {2, 3, 4, 5} ∧
      ∀ A ∈ S.powersetCard 2, A.sup id = 3 ↔ A = {1, 3} ∨ A = {2, 3}) ∧
    (¬ Set.BijOn (fun A => insert 5 A) {A | A ⊆ S} {A | A ⊆ S ∧ 5 ∈ A} ∧
      (insert 5 {1} : Finset ℕ) = {1, 5} ∧ (insert 5 {1, 5} : Finset ℕ) = {1, 5} ∧
      ∀ A : Finset ℕ, 5 ∈ A → insert 5 A = A) := by
  have h5 : 5 ∈ S := by decide
  have fibre : ∀ A ∈ S.powersetCard 2, A.sup id = 3 ↔ A = {1, 3} ∨ A = {2, 3} := by decide
  refine ⟨⟨?_, by decide⟩, ⟨?_, fun A => Finset.erase_insert⟩, ⟨fun h => ?_, ?_, fibre⟩,
    ⟨fun h => ?_, by decide, by decide, fun A => Finset.insert_eq_of_mem⟩⟩
  · have m : ∀ A ∈ S.powersetCard 2, S \ A ∈ S.powersetCard 3 := by decide
    have m' : ∀ A ∈ S.powersetCard 3, S \ A ∈ S.powersetCard 2 := by decide
    have i : ∀ A ∈ S.powersetCard 2, S \ (S \ A) = A := by decide
    have i' : ∀ A ∈ S.powersetCard 3, S \ (S \ A) = A := by decide
    exact Set.InvOn.bijOn (f' := fun A => S \ A) ⟨fun A hA => i A hA, fun A hA => i' A hA⟩
      (fun A hA => m A hA) (fun A hA => m' A hA)
  · refine Set.InvOn.bijOn (f' := fun A => A.erase 5) ⟨fun A hA => Finset.erase_insert hA.2,
      fun A hA => Finset.insert_erase hA.2⟩ (fun A hA => ?_) (fun A hA => ?_)
    · exact ⟨Finset.insert_subset h5 hA.1, Finset.mem_insert_self _ _⟩
    · exact ⟨(Finset.erase_subset _ _).trans hA.1, Finset.notMem_erase _ _⟩
  · have := h.injOn (x₁ := {1, 3}) (x₂ := {2, 3}) (show ({1, 3} : Finset ℕ) ∈ S.powersetCard 2 by decide)
      (show ({2, 3} : Finset ℕ) ∈ S.powersetCard 2 by decide) (by decide)
    exact absurd this (by decide)
  · have : ∀ k ∈ ({2, 3, 4, 5} : Finset ℕ), ∃ A ∈ S.powersetCard 2, A.sup id = k := by decide
    intro k hk
    exact this k (by simpa using hk)
  · have := h.injOn (x₁ := {1}) (x₂ := {1, 5}) (show ({1} : Finset ℕ) ⊆ S by decide)
      (show ({1, 5} : Finset ℕ) ⊆ S by decide) (by decide)
    exact absurd this (by decide)

/-! ### One step of the proof -/

/-- Drill `dev.comb.tally.rules.same-number/one-step-down`. The thing `i` lies in the place `f i`, and
`g i` is its place after the exchange of what lies in the places `3` and `6`. Then `1, 2, 3` lie in the
places `5, 2, 3`, and `4` lies in the last place `6`. Only the things `3` and `4` have moved. The things
`1, 2, 3` lie in places from `1` to `5`, each in its own. -/
theorem one_step_down (f : ℕ → ℕ) (h1 : f 1 = 5) (h2 : f 2 = 2) (h3 : f 3 = 6) (h4 : f 4 = 3) :
    let g := fun i => Equiv.swap 3 6 (f i)
    (g 1 = 5 ∧ g 2 = 2 ∧ g 3 = 3) ∧ g 4 = 6 ∧
    (g 1 = f 1 ∧ g 2 = f 2 ∧ g 3 ≠ f 3 ∧ g 4 ≠ f 4) ∧
    Set.MapsTo g (Set.Icc 1 3) (Set.Icc 1 5) ∧ Set.InjOn g (Set.Icc 1 3) := by
  intro g
  have g1 : g 1 = 5 := by simp only [g, h1]; decide
  have g2 : g 2 = 2 := by simp only [g, h2]; decide
  have g3 : g 3 = 3 := by simp only [g, h3]; decide
  have g4 : g 4 = 6 := by simp only [g, h4]; decide
  refine ⟨⟨g1, g2, g3⟩, g4, by omega, ?_, ?_⟩
  · rintro i ⟨hi, hi'⟩
    interval_cases i <;> simp [g1, g2, g3]
  · rintro i ⟨hi, hi'⟩ j ⟨hj, hj'⟩ hij
    interval_cases i <;> interval_cases j <;> simp_all

/-! ### Sort, then add -/

section SecondLoss

variable {P : Type*} [DecidableEq P]

/-- `Play m L`: after `m` games it is possible that each player `p` has lost `L p` games. In each game
two different players meet who are still in, that is, who have lost fewer than two games; one of
them wins and the other loses. -/
inductive Play : ℕ → (P → ℕ) → Prop
  /-- before the first game nobody has lost -/
  | start : Play 0 fun _ => 0
  /-- `w` wins against `l` -/
  | game {m : ℕ} {L : P → ℕ} (w l : P) (h : Play m L) (hwl : w ≠ l) (hw : L w < 2) (hl : L l < 2) :
      Play (m + 1) (update L l (L l + 1))

/-- The tournament is over: only one player has lost fewer than two games. -/
def Over (L : P → ℕ) : Prop := ∃! p, L p < 2

/-- Nobody loses more than two games. -/
theorem Play.le_two {m : ℕ} {L : P → ℕ} (h : Play m L) (p : P) : L p ≤ 2 := by
  induction h with
  | start => simp
  | game w l _ _ _ hl ih =>
    by_cases hp : p = l
    · subst hp; rw [update_self]; omega
    · rw [update_of_ne hp]; exact ih

/-- Sorted by their losers, the games add up. -/
theorem Play.sum [Fintype P] {m : ℕ} {L : P → ℕ} (h : Play m L) : ∑ p, L p = m := by
  induction h with
  | start => simp
  | @game m L w l _ _ _ _ ih =>
    rw [Finset.sum_update_of_mem (Finset.mem_univ l), ← ih,
      ← Finset.sum_sdiff (Finset.singleton_subset_iff.2 (Finset.mem_univ l)), Finset.sum_singleton]
    ring

/-- At the end everybody but one player has lost two games, and the number of games is twice the
number of these, and the losses of the last player. -/
theorem Play.number [Fintype P] {m : ℕ} {L : P → ℕ} (h : Play m L) (ho : Over L) :
    ∃ w, L w < 2 ∧ (∀ p, p ≠ w → L p = 2) ∧ m = 2 * (Fintype.card P - 1) + L w := by
  obtain ⟨w, hw, hu⟩ := ho
  have h2 : ∀ p, p ≠ w → L p = 2 := fun p hp => by
    have := h.le_two p
    by_contra hne
    exact hp (hu p (by simp only; omega))
  refine ⟨w, hw, h2, ?_⟩
  rw [← h.sum, ← Finset.sum_erase_add _ _ (Finset.mem_univ w),
    Finset.sum_congr rfl fun p hp => h2 p (Finset.ne_of_mem_erase hp), Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ, smul_eq_mul, mul_comm]

/-- A player `w` who is still in can beat the players of a set `s`, who have not lost yet, twice each. -/
theorem Play.beat {m : ℕ} {L : P → ℕ} (h : Play m L) (w : P) (hw : L w < 2) (s : Finset P)
    (hs : ∀ p ∈ s, p ≠ w ∧ L p = 0) : Play (m + 2 * s.card) fun p => if p ∈ s then 2 else L p := by
  induction s using Finset.induction_on with
  | empty => simpa using h
  | insert q s hq ih =>
    have h1 := ih fun p hp => hs p (Finset.mem_insert_of_mem hp)
    obtain ⟨hqw, hq0⟩ := hs q (Finset.mem_insert_self q s)
    have hws : w ∉ s := fun hw' => (hs w (Finset.mem_insert_of_mem hw')).1 rfl
    have h2 := h1.game w q hqw.symm (by simpa [hws] using hw) (by simp [hq, hq0])
    have h3 := h2.game w q hqw.symm (by simpa [hws, update_of_ne hqw.symm] using hw)
      (by simp [hq, hq0])
    rw [Finset.card_insert_of_notMem hq]
    convert h3 using 1
    funext p
    by_cases hp : p = q
    · subst hp; simp [hq, hq0]
    · simp [hp]

/-- With `n ≥ 2` players the possible numbers of games are `2 (n - 1)` and `2 (n - 1) + 1`. -/
theorem possible_numbers [Fintype P] (hP : 2 ≤ Fintype.card P) :
    {m | ∃ L : P → ℕ, Play m L ∧ Over L} =
      {2 * (Fintype.card P - 1), 2 * (Fintype.card P - 1) + 1} := by
  obtain ⟨w, q, hwq⟩ := Fintype.exists_pair_of_one_lt_card (show 1 < Fintype.card P by omega)
  have card : (Finset.univ.erase w).card = Fintype.card P - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ]
  have isOver : ∀ L : P → ℕ, L w < 2 → Over fun p => if p ∈ Finset.univ.erase w then 2 else L p :=
    fun L hL => ⟨w, by simpa using hL, fun p hp => by
      by_contra hne
      simp [hne] at hp⟩
  ext m
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨L, h, ho⟩
    obtain ⟨v, hv, -, hm⟩ := h.number ho
    omega
  · rintro (rfl | rfl)
    · have h := (Play.start (P := P)).beat w (by simp) (Finset.univ.erase w) (by simp)
      rw [card, zero_add] at h
      exact ⟨_, h, isOver _ (by simp)⟩
    · -- first `w` loses to `q`, and then beats everybody twice
      have h0 := (Play.start (P := P)).game q w hwq.symm (by simp) (by simp)
      have h := h0.beat w (by simp) (Finset.univ.erase w) (fun p hp => by
        have hp := Finset.ne_of_mem_erase hp
        exact ⟨hp, by simp [hp]⟩)
      rw [card, show 0 + 1 + 2 * (Fintype.card P - 1) = 2 * (Fintype.card P - 1) + 1 by ring] at h
      exact ⟨_, h, isOver _ (by simp)⟩

end SecondLoss

/-- Drill `dev.comb.tally.rules.same-number/second-loss`. With a thousand players the number of games is
at least `1998` and at most `1999`, and both numbers occur, and no other. At the end each player but
one has lost exactly two games, and the winner none or one; and these losses add up to the number of
games. With `n ≥ 2` players the possible numbers are `2 (n - 1)` and `2 (n - 1) + 1`. -/
theorem second_loss :
    (∀ (P : Type*) [Fintype P] [DecidableEq P], Fintype.card P = 1000 →
      let possible := {m | ∃ L : P → ℕ, Play m L ∧ Over L}
      IsLeast possible 1998 ∧ IsGreatest possible 1999 ∧ possible = {1998, 1999}) ∧
    (∀ (P : Type*) [Fintype P] [DecidableEq P] (m : ℕ) (L : P → ℕ), Play m L → Over L →
      ∑ p, L p = m ∧ ∃ w, (L w = 0 ∨ L w = 1) ∧ (∀ p, p ≠ w → L p = 2) ∧
        m = 2 * (Fintype.card P - 1) + L w) ∧
    (∀ (P : Type*) [Fintype P] [DecidableEq P], 2 ≤ Fintype.card P →
      {m | ∃ L : P → ℕ, Play m L ∧ Over L} =
        {2 * (Fintype.card P - 1), 2 * (Fintype.card P - 1) + 1}) := by
  refine ⟨?_, ?_, fun P _ _ hP => possible_numbers hP⟩
  · intro P _ _ hP possible
    have h : possible = {1998, 1999} := by
      have := possible_numbers (P := P) (by omega)
      rwa [hP] at this
    rw [h]
    refine ⟨⟨by simp, ?_⟩, ⟨by simp, ?_⟩, rfl⟩
    · rintro m (rfl | rfl) <;> norm_num
    · rintro m (rfl | rfl) <;> norm_num
  · intro P _ _ m L h ho
    obtain ⟨w, hw, h2, hm⟩ := h.number ho
    exact ⟨h.sum, w, by omega, h2, hm⟩

/-- The size of the fibre of `f` over `b`. -/
def fibreSize {A B : Type*} [Fintype A] [DecidableEq B] (f : A → B) (b : B) : ℕ :=
  (Finset.univ.filter fun a => f a = b).card

/-- Drill `dev.comb.tally.rules.same-number/twelve-over-six`. Let `A` have `12` and `B` have `6` elements.
For every map the sizes of the fibres add up to `12`, and if none is larger than `2`, all are `2`. The
other two sentences are false: the sizes can be `12, 0, 0, 0, 0, 0`, and they can be `7, 1, 1, 1, 1, 1`,
where no fibre is empty. -/
theorem twelve_over_six :
    (∀ (A B : Type*) [Fintype A] [Fintype B] [DecidableEq B] (f : A → B),
      Fintype.card A = 12 → Fintype.card B = 6 →
      ∑ b, fibreSize f b = 12 ∧ ((∀ b, fibreSize f b ≤ 2) → ∀ b, fibreSize f b = 2)) ∧
    (∃ f : Fin 12 → Fin 6, List.ofFn (fibreSize f) = [12, 0, 0, 0, 0, 0] ∧
      ¬ ∀ b, fibreSize f b = 2) ∧
    (∃ f : Fin 12 → Fin 6, List.ofFn (fibreSize f) = [7, 1, 1, 1, 1, 1] ∧
      ¬ ((∀ b, fibreSize f b ≠ 0) → ∀ b, fibreSize f b = 2)) := by
  refine ⟨?_, ⟨fun _ => 0, by decide, by decide⟩,
    ⟨fun i => ⟨i.val - 6, by omega⟩, by decide, by decide⟩⟩
  intro A B _ _ _ f hA hB
  have sum : ∑ b, fibreSize f b = 12 := by
    rw [← hA, ← Finset.card_univ]
    exact (Finset.card_eq_sum_card_fiberwise fun a _ => Finset.mem_univ (f a)).symm
  refine ⟨sum, fun h => ?_⟩
  have h2 : ∑ b, fibreSize f b = ∑ _b : B, 2 := by
    rw [sum, Finset.sum_const, Finset.card_univ, hB]; rfl
  exact fun b => (Finset.sum_eq_sum_iff_of_le fun b _ => h b).1 h2 b (Finset.mem_univ b)

/-! ### Which half is free? -/

/-- The two letters. -/
inductive Letter
  | a
  | b
  deriving DecidableEq, Fintype

/-- Drill `dev.comb.tally.rules.same-number/injective-so-surjective`. Every injective map from the set to
itself is surjective for the numbers `0, …, 99` and for the words of at most ten letters, because these
sets are finite. For the integers it is false: `n ↦ 2n` is injective, and `1` is not a value. For all
words it is false: putting `a` in front is injective, and no value begins with `b`. -/
theorem injective_so_surjective :
    (∀ f : {n : ℕ // n < 100} → {n : ℕ // n < 100}, Injective f → Surjective f) ∧
    (¬ ∀ f : ℤ → ℤ, Injective f → Surjective f) ∧
    (∀ f : {w : List Letter // w.length ≤ 10} → {w : List Letter // w.length ≤ 10},
      Injective f → Surjective f) ∧
    (¬ ∀ f : List Letter → List Letter, Injective f → Surjective f) ∧
    (Finite {n : ℕ // n < 100} ∧ Finite {w : List Letter // w.length ≤ 10}) ∧
    ((Injective fun n : ℤ => 2 * n) ∧ ¬ ∃ n : ℤ, 2 * n = 1) ∧
    ((Injective fun w : List Letter => Letter.a :: w) ∧
      ¬ ∃ w v : List Letter, Letter.a :: w = Letter.b :: v) := by
  have f1 : Finite {n : ℕ // n < 100} := (Set.finite_lt_nat 100).to_subtype
  have f2 : Finite {w : List Letter // w.length ≤ 10} := (List.finite_length_le Letter 10).to_subtype
  have i1 : Injective fun n : ℤ => 2 * n := fun m n h => by simp only at h; omega
  have n1 : ¬ ∃ n : ℤ, 2 * n = 1 := by omega
  have i2 : Injective fun w : List Letter => Letter.a :: w := fun v w h => (List.cons.inj h).2
  have n2 : ¬ ∃ w v : List Letter, Letter.a :: w = Letter.b :: v := by
    rintro ⟨w, v, h⟩
    exact Letter.noConfusion (List.cons.inj h).1
  refine ⟨fun f => Finite.surjective_of_injective, fun h => n1 (h _ i1 1),
    fun f => Finite.surjective_of_injective, fun h => ?_, ⟨f1, f2⟩, ⟨i1, n1⟩, ⟨i2, n2⟩⟩
  obtain ⟨w, hw⟩ := h _ i2 [Letter.b]
  exact n2 ⟨w, [], hw⟩

/-- Drill `dev.comb.tally.rules.same-number/there-and-back`. For finite sets `A` and `B` and surjective
maps `f : A → B` and `g : B → A` the map `f` is bijective: `|A| ≥ |B|` and `|B| ≥ |A|`, so the numbers are
equal. The two maps need not undo each other, not even for sets with two elements. -/
theorem there_and_back :
    (∀ (A B : Type*) [Finite A] [Finite B] (f : A → B) (g : B → A), Surjective f → Surjective g →
      Bijective f ∧ Nat.card B ≤ Nat.card A ∧ Nat.card A ≤ Nat.card B) ∧
    (∃ f g : Bool → Bool, Surjective f ∧ Surjective g ∧ g ∘ f ≠ id ∧ f ∘ g ≠ id) := by
  refine ⟨?_, id, not, by decide, by decide, ?_, ?_⟩
  · intro A B _ _ f g hf hg
    have h1 := Nat.card_le_card_of_surjective f hf
    have h2 := Nat.card_le_card_of_surjective g hg
    exact ⟨(Nat.bijective_iff_surjective_and_card f).2 ⟨hf, le_antisymm h2 h1⟩, h1, h2⟩
  · exact fun h => absurd (congrFun h true) (by decide)
  · exact fun h => absurd (congrFun h true) (by decide)

/-! ### No last one -/

/-- Two sets have the same size if there is a bijective map between them. -/
def SameSize (X Y : Type*) : Prop := ∃ f : X → Y, Bijective f

/-- An injective map that is not surjective matches `X` with the set of its values, a part of `Y` that
is not all of `Y`. -/
theorem first_lines {X Y : Type*} (f : X → Y) (hf : Injective f) (hs : ¬ Surjective f) :
    (Bijective fun x => (⟨f x, x, rfl⟩ : Set.range f)) ∧ Set.range f ≠ Set.univ ∧
      ∃ Z : Set Y, Z ≠ Set.univ ∧ SameSize X Z := by
  have h1 : Bijective fun x => (⟨f x, x, rfl⟩ : Set.range f) :=
    ⟨fun x y h => hf (congrArg Subtype.val h), fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩
  have h2 : Set.range f ≠ Set.univ := fun h => hs (Set.range_eq_univ.1 h)
  exact ⟨h1, h2, _, h2, _, h1⟩

/-- Drill `dev.comb.tally.rules.same-number/larger-by-a-part`. Let `f : X → Y` be injective and not
surjective. Lines 0, 1 and 2 are true: `f` matches `X` with the set `Z` of its values, `Z` is not all of
`Y`, and so `X` has the same size as a part of `Y` that is not all of `Y`. Line 3 does not follow: for
`X = Y = {0, 1, 2, …}` and `f n = 2 * n` everything before it holds, and `n ↦ n` is bijective. Line 4 says
what line 3 means. For finite sets the claim is right. -/
theorem larger_by_a_part :
    (∀ (X Y : Type*) (f : X → Y), Injective f → ¬ Surjective f →
      (Bijective fun x => (⟨f x, x, rfl⟩ : Set.range f)) ∧ Set.range f ≠ Set.univ ∧
      ∃ Z : Set Y, Z ≠ Set.univ ∧ SameSize X Z) ∧
    ((Injective fun n : ℕ => 2 * n) ∧ (¬ Surjective fun n : ℕ => 2 * n) ∧
      (∃ Z : Set ℕ, Z ≠ Set.univ ∧ SameSize ℕ Z) ∧ SameSize ℕ ℕ ∧ Bijective fun n : ℕ => n) ∧
    (∀ X Y : Type*, ¬ SameSize X Y ↔ ¬ ∃ f : X → Y, Bijective f) ∧
    (∀ (X Y : Type*) [Finite Y] (f : X → Y), Injective f → ¬ Surjective f → ¬ SameSize X Y) := by
  have inj : Injective fun n : ℕ => 2 * n := fun m n h => by simp only at h; omega
  have sur : ¬ Surjective fun n : ℕ => 2 * n := fun h => by
    obtain ⟨n, hn⟩ := h 1
    have hn : 2 * n = 1 := hn
    omega
  refine ⟨fun _ _ => first_lines, ⟨inj, sur, ?_, ⟨id, bijective_id⟩, bijective_id⟩, fun X Y => Iff.rfl, ?_⟩
  · exact (first_lines _ inj sur).2.2
  · rintro X Y _ f hf hs ⟨g, hg⟩
    have : Finite X := Finite.of_injective f hf
    have hc : Nat.card X = Nat.card Y := Nat.card_congr (Equiv.ofBijective g hg)
    exact hs ((Nat.bijective_iff_injective_and_card f).2 ⟨hf, hc⟩).2

/-- A non-empty set of whole numbers without a largest number (that is, beyond every `n` there is one
of its numbers) is matched with `0, 1, 2, …` in its order: `0` goes to the smallest number of the set,
`1` to the next one, and so on, and every number has its turn. -/
theorem in_order (T : Set ℕ) (h : ∀ n, ∃ k ∈ T, n < k) :
    ∃ f : ℕ → T, Bijective f ∧ StrictMono f := by
  have hT : T.Infinite := Set.infinite_of_not_bddAbove fun ⟨n, hn⟩ => by
    obtain ⟨k, hk, hnk⟩ := h n
    exact absurd (hn hk) (by omega)
  have hT' : (Set.ofPred (· ∈ T)).Infinite := hT
  have mono : StrictMono (Nat.nth (· ∈ T)) := Nat.nth_strictMono hT'
  refine ⟨fun n => ⟨Nat.nth (· ∈ T) n, Nat.nth_mem_of_infinite hT' n⟩,
    ⟨fun m n e => mono.injective (congrArg Subtype.val e), fun ⟨k, hk⟩ => ?_⟩, fun m n e => mono e⟩
  have : k ∈ Set.range (Nat.nth (· ∈ T)) := by rw [Nat.range_nth_of_infinite hT']; exact hk
  obtain ⟨n, hn⟩ := this
  exact ⟨n, Subtype.ext hn⟩

/-- There are finitely many whole numbers with at most `d` digits. -/
theorem finite_digits (d : ℕ) : {n : ℕ | (Nat.digits 10 n).length ≤ d}.Finite :=
  (Set.finite_lt_nat (10 ^ d)).subset fun _ hn =>
    (Nat.digits_length_le_iff (by norm_num) _).1 hn

/-- Drill `dev.comb.tally.rules.same-number/as-large-as-the-whole`. The squares, the primes and the numbers
with remainder `3` on division by `7` can be matched with `0, 1, 2, …`, and even in their order, as every
non-empty set of whole numbers without a largest one. The numbers with at most a million digits cannot: they are
finitely many. -/
theorem as_large_as_the_whole :
    SameSize ℕ {n : ℕ | ∃ k, n = k ^ 2} ∧
    SameSize ℕ {n : ℕ | n.Prime} ∧
    ¬ SameSize ℕ {n : ℕ | (Nat.digits 10 n).length ≤ 1000000} ∧
    SameSize ℕ {n : ℕ | n % 7 = 3} ∧
    {n : ℕ | (Nat.digits 10 n).length ≤ 1000000}.Finite ∧
    (∀ T : Set ℕ, (∀ n, ∃ k ∈ T, n < k) → ∃ f : ℕ → T, Bijective f ∧ StrictMono f) := by
  have go : ∀ T : Set ℕ, (∀ n, ∃ k ∈ T, n < k) → SameSize ℕ T := fun T h => by
    obtain ⟨f, hf, -⟩ := in_order T h
    exact ⟨f, hf⟩
  refine ⟨go _ fun n => ⟨(n + 1) ^ 2, ⟨_, rfl⟩, by nlinarith⟩, go _ fun n => ?_, ?_,
    go _ fun n => ⟨7 * n + 3, ?_, by omega⟩, finite_digits _, in_order⟩
  · obtain ⟨p, hp, h⟩ := Nat.exists_infinite_primes (n + 1)
    exact ⟨p, h, hp⟩
  · rintro ⟨f, hf⟩
    have := (finite_digits 1000000).to_subtype
    exact not_finite_iff_infinite.2 (inferInstance : Infinite ℕ) (Finite.of_injective f hf.1)
  · change (7 * n + 3) % 7 = 3
    omega

end Arche.Drills.Items.SameNumber
