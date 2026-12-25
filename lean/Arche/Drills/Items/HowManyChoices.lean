import Arche.Developments.HowManyChoices.Claim5
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Sym.Sym2
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

set_option autoImplicit false

open Finset Function
open Arche.Lessons.First.W9Counting.Words Arche.Lessons.First.W9Counting.Multinomial
open Arche.Lessons.First.W9Counting.MultinomialTheorem Arche.Lessons.First.W9Counting.Dividing
open Arche.Developments.HowManyChoices.Claim5 (card_selection card_positive_eq)

namespace Arche.Drills.Items.HowManyChoices

/-!
Certificates for the drills of `library/drills/dev.comb.tally.multinomial.how-many-choices.yaml`.

A word of length `k` with letters in `X` is a map `Fin k → X`; an arrangement is an injective one; a
selection is a `Finset X` with `k` elements; a selection with repetition is a map `m : X → ℕ` with sum `k`,
where `m x` says how often `x` is taken.
-/

/-! ### General numbers -/

/-- The four numbers for a set with `n ≥ 1` elements. -/
theorem four_numbers (X : Type*) [Fintype X] (n k : ℕ) (hn : 1 ≤ n) (hX : Fintype.card X = n) :
    Nat.card (Fin k → X) = n ^ k ∧
    Nat.card {w : Fin k → X // Injective w} = n.descFactorial k ∧
    Nat.card {s : Finset X // #s = k} = n.choose k ∧
    Nat.card {m : X → ℕ // ∑ x, m x = k} = (n + k - 1).choose k := by
  subst hX
  refine ⟨by simp, ?_, by rw [Nat.card_eq_fintype_card, Fintype.card_finset_len], ?_⟩
  · rw [Nat.card_congr (Equiv.subtypeInjectiveEquivEmbedding _ _), Nat.card_eq_fintype_card,
      Fintype.card_embedding_eq, Fintype.card_fin]
  · rw [← card_selection _ k hn]
    refine Nat.card_congr (((Fintype.equivFin X).arrowCongr (Equiv.refl ℕ)).subtypeEquiv fun m => ?_)
    rw [← Equiv.sum_comp (Fintype.equivFin X)]
    simp

/-! ### Make the four lists -/

/-- Drill `dev.comb.tally.multinomial.how-many-choices/three-letters`, for `a = 0`, `b = 1`, `c = 2`: 9
words of length 2, 6 arrangements, 3 selections, 6 selections with repetition. The words that are not
arrangements are `aa`, `bb`, `cc`. Each selection is the set of letters of two arrangements. There are
three selections with repetition that take a letter twice, and three that do not. -/
theorem three_letters :
    (Nat.card (Fin 2 → Fin 3) = 9 ∧ Nat.card {w : Fin 2 → Fin 3 // Injective w} = 6 ∧
      Nat.card {s : Finset (Fin 3) // #s = 2} = 3 ∧
      Nat.card {m : Fin 3 → ℕ // ∑ x, m x = 2} = 6) ∧
    (∀ w : Fin 2 → Fin 3, ¬ Injective w ↔ w = ![0, 0] ∨ w = ![1, 1] ∨ w = ![2, 2]) ∧
    (∀ s : Finset (Fin 3), (#s = 2 ↔ s = {0, 1} ∨ s = {0, 2} ∨ s = {1, 2}) ∧
      (#s = 2 → #{w : Fin 2 → Fin 3 | Injective w ∧ univ.image w = s} = 2)) ∧
    (Nat.card {m : Fin 3 → ℕ // ∑ x, m x = 2 ∧ ∃ x, m x = 2} = 3 ∧
      Nat.card {m : Fin 3 → ℕ // ∑ x, m x = 2 ∧ ¬ ∃ x, m x = 2} = 3) := by
  have h := four_numbers (Fin 3) 3 2 (by norm_num) (by simp)
  have small (P : (Fin 3 → ℕ) → Prop) [DecidablePred P]
      (hc : #{m : Fin 3 → Fin 3 | ∑ x, (m x).val = 2 ∧ P fun x => (m x).val} = 3) :
      Nat.card {m : Fin 3 → ℕ // ∑ x, m x = 2 ∧ P m} = 3 := by
    refine Eq.trans ?_ hc
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    symm
    refine Nat.card_eq_of_bijective (fun m => ⟨fun x => (m.1 x).val, m.2⟩) ⟨fun m m' e => ?_, ?_⟩
    · ext x
      exact congrFun (congrArg Subtype.val e) x
    · rintro ⟨m, hm⟩
      have lt (x) : m x < 3 := by
        have := single_le_sum (fun i _ => Nat.zero_le (m i)) (mem_univ x)
        have := hm.1
        omega
      exact ⟨⟨fun x => ⟨m x, lt x⟩, hm⟩, rfl⟩
  exact ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩, by decide, by decide, small _ (by decide),
    small _ (by decide)⟩

/-! ### May one multiply? -/

/-- The number of possibilities for `j` among `1, …, 5` after `i`, under the condition `R`. -/
def possibilities (R : ℕ → ℕ → Prop) [DecidableRel R] (i : ℕ) : ℕ := #{j ∈ Icc 1 5 | R i j}

/-- The number of possibilities for `j` is the same for every `i` among `1, …, 5`. -/
def Same (R : ℕ → ℕ → Prop) [DecidableRel R] : Prop :=
  ∀ i ∈ Icc 1 5, ∀ i' ∈ Icc 1 5, possibilities R i = possibilities R i'

/-- Drill `dev.comb.tally.multinomial.how-many-choices/number-of-continuations`. The number is the same
for the conditions 0 and 3, and not for 1 and 2. It is always `4` for option 0; `5, 4, 3, 2, 1` for option
1; `3` for odd and `2` for even `i` in option 2, where `j` is odd exactly when `i` is; always `1` in option
3, where `j = i`. -/
theorem number_of_continuations :
    (Same (fun i j => i ≠ j) ∧ ¬ Same (fun i j => i + j ≤ 6) ∧ ¬ Same (fun i j => Even (i + j)) ∧
      Same (fun i j => (5 : ℤ) ∣ (i : ℤ) - j)) ∧
    (∀ i ∈ Icc 1 5, possibilities (fun i j => i ≠ j) i = 4) ∧
    (∀ i ∈ Icc 1 5, possibilities (fun i j => i + j ≤ 6) i = 6 - i) ∧
    (∀ i ∈ Icc 1 5, possibilities (fun i j => Even (i + j)) i = if Odd i then 3 else 2) ∧
    (∀ i j : ℕ, Even (i + j) ↔ (Odd j ↔ Odd i)) ∧
    (∀ i ∈ Icc 1 5, possibilities (fun i j => (5 : ℤ) ∣ (i : ℤ) - j) i = 1) ∧
    (∀ i ∈ Icc 1 5, ∀ j ∈ Icc 1 5, (5 : ℤ) ∣ (i : ℤ) - j ↔ j = i) := by
  unfold Same
  refine ⟨by decide, by decide, by decide, by decide, fun i j => ?_, by decide, by decide⟩
  rw [Nat.even_add, ← Nat.not_odd_iff_even, ← Nat.not_odd_iff_even]
  tauto

/-- Pairs of subsets are words. If a condition on `(A, B)` asks of each element the same condition `Q` on
"lies in `A`" and "lies in `B`", and `Q` allows `c` of the four possibilities, there are `c ^ n` pairs. -/
theorem card_pairs (X : Type*) [Finite X] (Q : Bool → Bool → Bool) (P : Set X → Set X → Prop)
    (h : ∀ a b : X → Bool, P {x | a x} {x | b x} ↔ ∀ x, Q (a x) (b x)) :
    Nat.card {p : Set X × Set X // P p.1 p.2} =
      Nat.card {q : Bool × Bool // Q q.1 q.2} ^ Nat.card X := by
  classical
  rw [← Nat.card_fun]
  symm
  refine Nat.card_eq_of_bijective (fun w => ⟨({x | (w x).1.1}, {x | (w x).1.2}),
    (h _ _).2 fun x => (w x).2⟩) ⟨fun w w' e => ?_, ?_⟩
  · have e' := congrArg Subtype.val e
    have e1 := Set.ext_iff.1 (congrArg Prod.fst e')
    have e2 := Set.ext_iff.1 (congrArg Prod.snd e')
    funext x
    exact Subtype.ext (Prod.ext (Bool.eq_iff_iff.2 (e1 x)) (Bool.eq_iff_iff.2 (e2 x)))
  · rintro ⟨⟨A, B⟩, hp⟩
    have hA : {x | decide (x ∈ A) = true} = A := by ext; simp
    have hB : {x | decide (x ∈ B) = true} = B := by ext; simp
    have := (h (fun x => decide (x ∈ A)) fun x => decide (x ∈ B)).1 (by rw [hA, hB]; exact hp)
    exact ⟨fun x => ⟨(decide (x ∈ A), decide (x ∈ B)), this x⟩, Subtype.ext (Prod.ext hA hB)⟩

/-- The numbers of pairs of each kind for a set with `n` elements. -/
theorem three_kinds (X : Type*) [Finite X] :
    Nat.card {p : Set X × Set X // p.1 ⊆ p.2} = 3 ^ Nat.card X ∧
    Nat.card {p : Set X × Set X // ¬ ∃ x, x ∈ p.1 ∧ x ∈ p.2} = 3 ^ Nat.card X ∧
    Nat.card {p : Set X × Set X // ∀ x, x ∈ p.1 ∨ x ∈ p.2} = 3 ^ Nat.card X := by
  refine ⟨?_, ?_, ?_⟩
  · rw [card_pairs X (fun a b => !a || b) (fun A B => A ⊆ B) fun a b => by
      simp [Set.subset_def, or_iff_not_imp_left],
      Nat.card_eq_fintype_card]
    rfl
  · rw [card_pairs X (fun a b => !(a && b)) (fun A B => ¬ ∃ x, x ∈ A ∧ x ∈ B) fun a b => by
      simp [← not_and_or, ← Bool.not_eq_true], Nat.card_eq_fintype_card]
    rfl
  · rw [card_pairs X (fun a b => a || b) (fun A B => ∀ x, x ∈ A ∨ x ∈ B) fun a b => by simp,
      Nat.card_eq_fintype_card]
    rfl

/-- Drill `dev.comb.tally.multinomial.how-many-choices/two-subsets`. For every set with `n` elements there
are `3 ^ n` pairs of each kind, and `3 ^ 4 = 81` for `n = 4`. In each case an element has three of the four
possibilities: for `A ⊆ B` all but "only in `A`", for no common element all but "in both", for the third
condition all but "in neither". -/
theorem two_subsets :
    (∀ (X : Type*) [Finite X], Nat.card X = 4 →
      Nat.card {p : Set X × Set X // p.1 ⊆ p.2} = 81 ∧
      Nat.card {p : Set X × Set X // ¬ ∃ x, x ∈ p.1 ∧ x ∈ p.2} = 81 ∧
      Nat.card {p : Set X × Set X // ∀ x, x ∈ p.1 ∨ x ∈ p.2} = 81) ∧
    (∀ (X : Type*) [Finite X],
      Nat.card {p : Set X × Set X // p.1 ⊆ p.2} = 3 ^ Nat.card X ∧
      Nat.card {p : Set X × Set X // ¬ ∃ x, x ∈ p.1 ∧ x ∈ p.2} = 3 ^ Nat.card X ∧
      Nat.card {p : Set X × Set X // ∀ x, x ∈ p.1 ∨ x ∈ p.2} = 3 ^ Nat.card X) ∧
    (∀ (X : Type*) (A B : Set X), (A ⊆ B ↔ ∀ x, ¬ (x ∈ A ∧ x ∉ B)) ∧
      ((¬ ∃ x, x ∈ A ∧ x ∈ B) ↔ ∀ x, ¬ (x ∈ A ∧ x ∈ B)) ∧
      ((∀ x, x ∈ A ∨ x ∈ B) ↔ ∀ x, ¬ (x ∉ A ∧ x ∉ B))) := by
  refine ⟨fun X _ hX => ?_, fun X _ => three_kinds X, fun X A B => ⟨?_, by simp, ?_⟩⟩
  · have := three_kinds X
    rw [hX] at this
    exact this
  · simp [Set.subset_def]
  · exact forall_congr' fun x => by tauto

/-! ### What is forgotten? -/

/-- `f` sends each outcome to what is left when something is forgotten. Every result that occurs comes
from the same number of outcomes. -/
def SameFibres {A B : Type*} (f : A → B) : Prop :=
  ∃ m, ∀ a, Nat.card {a' // f a' = f a} = m

/-- Two ways to occupy the places `0, …, n - 1` of a ring differ by a turn. -/
def ring (n : ℕ) (α : Type*) : Setoid (ZMod n → α) where
  r c c' := ∃ t, ∀ x, c' x = c (x + t)
  iseqv :=
    { refl := fun c => ⟨0, fun x => by rw [add_zero]⟩
      symm := fun {c c'} ⟨t, h⟩ => ⟨-t, fun x => by rw [h, neg_add_cancel_right]⟩
      trans := fun {c c' c''} ⟨t, h⟩ ⟨u, h'⟩ => ⟨u + t, fun x => by rw [h', h, add_assoc]⟩ }

/-- Forget the numbers of the places: only the class up to turns is left. -/
def forgetNumbers {n : ℕ} {α : Type*} (c : ZMod n → α) : Quotient (ring n α) := Quotient.mk _ c

/-- The outcomes with the same result as `c` are those that differ from `c` by a turn. -/
theorem forgetNumbers_eq {n : ℕ} {α : Type*} (c c' : ZMod n → α) :
    forgetNumbers c' = forgetNumbers c ↔ ∃ t, ∀ x, c' x = c (x + t) :=
  eq_comm.trans Quotient.eq

/-- If all `n` people are different, every round comes from `n` seatings. -/
theorem card_round (n : ℕ) (P : Type*) (s : {s : ZMod n → P // Bijective s}) :
    Nat.card {s' : {s : ZMod n → P // Bijective s} // forgetNumbers s'.1 = forgetNumbers s.1} = n := by
  refine Eq.trans ?_ (Nat.card_zmod n)
  symm
  refine Nat.card_eq_of_bijective (fun t : ZMod n => ⟨⟨fun x => s.1 (x + t),
    s.2.comp (Equiv.addRight t).bijective⟩, (forgetNumbers_eq _ _).2 ⟨t, fun _ => rfl⟩⟩)
    ⟨fun t u h => ?_, ?_⟩
  · have := congrFun (congrArg (fun a => a.1.1) h) 0
    simpa using s.2.1 this
  · rintro ⟨⟨s', hs'⟩, h⟩
    obtain ⟨t, ht⟩ := (forgetNumbers_eq _ _).1 h
    exact ⟨t, Subtype.ext (Subtype.ext (funext fun x => (ht x).symm))⟩

/-- A red and a blue team of five people each, without a common member. -/
abbrev TwoTeams (X : Type*) := {p : Finset X × Finset X // #p.1 = 5 ∧ #p.2 = 5 ∧ Disjoint p.1 p.2}

/-- Teams with five members and no common member are different, and exchanging the colours gives the only
other outcome with the same two teams. -/
theorem card_two_teams {X : Type*} (p : TwoTeams X) :
    p.1.1 ≠ p.1.2 ∧
      Nat.card {q : TwoTeams X // s(q.1.1, q.1.2) = s(p.1.1, p.1.2)} = 2 := by
  obtain ⟨⟨R, B⟩, hR, hB, hd⟩ := p
  dsimp only at hR hB hd ⊢
  have hne : R ≠ B := by
    rintro rfl
    rw [disjoint_self_iff_empty] at hd
    simp [hd] at hR
  refine ⟨hne, ?_⟩
  rw [← Nat.card_fin 2]
  symm
  refine Nat.card_eq_of_bijective
    (![⟨⟨(R, B), hR, hB, hd⟩, rfl⟩, ⟨⟨(B, R), hB, hR, hd.symm⟩, Sym2.eq_swap⟩]) ⟨?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [Subtype.ext_iff, Prod.ext_iff, eq_comm]
  · rintro ⟨⟨⟨R', B'⟩, h1, h2, h3⟩, h⟩
    rcases Sym2.eq_iff.1 h with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> dsimp only at e1 e2 <;> subst e1 <;> subst e2
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

/-- Drill `dev.comb.tally.multinomial.how-many-choices/when-to-divide`. Every result comes from the same
number of outcomes in the cases 0 and 3, and not in the cases 1 and 2. In case 0 each round comes from 8
seatings. "Two sixes" comes from one throw, "a five and a six" from two. The ring with four white beads
(`false`) comes from one colouring, the ring with one black bead (`true`) from four. Two teams of five are
never the same, and come from two outcomes. Seatings and pairs of teams exist. -/
theorem when_to_divide :
    ((∀ P : Type*, SameFibres fun s : {s : ZMod 8 → P // Bijective s} => forgetNumbers s.1) ∧
      (¬ SameFibres fun d : Fin 6 × Fin 6 => s(d.1, d.2)) ∧
      (¬ SameFibres fun c : ZMod 4 → Bool => forgetNumbers c) ∧
      (∀ X : Type*, Nat.card X = 10 → SameFibres fun p : TwoTeams X => s(p.1.1, p.1.2))) ∧
    (∀ (P : Type*) (s : {s : ZMod 8 → P // Bijective s}), Nat.card
      {s' : {s : ZMod 8 → P // Bijective s} // forgetNumbers s'.1 = forgetNumbers s.1} = 8) ∧
    (Nat.card {d : Fin 6 × Fin 6 // s(d.1, d.2) = s(5, 5)} = 1 ∧
      Nat.card {d : Fin 6 × Fin 6 // s(d.1, d.2) = s(4, 5)} = 2) ∧
    (Nat.card {c : ZMod 4 → Bool // forgetNumbers c = forgetNumbers fun _ => false} = 1 ∧
      Nat.card {c : ZMod 4 → Bool // forgetNumbers c = forgetNumbers fun x => decide (x = 0)} = 4) ∧
    (∀ X : Type*, Nat.card X = 10 → ∀ p : TwoTeams X, p.1.1 ≠ p.1.2 ∧
      Nat.card {q : TwoTeams X // s(q.1.1, q.1.2) = s(p.1.1, p.1.2)} = 2) ∧
    ((∀ P : Type*, Nat.card P = 8 → Nonempty {s : ZMod 8 → P // Bijective s}) ∧
      ∀ X : Type*, Nat.card X = 10 → Nonempty (TwoTeams X)) := by
  have d1 : Nat.card {d : Fin 6 × Fin 6 // s(d.1, d.2) = s(5, 5)} = 1 := by
    rw [Nat.card_eq_fintype_card]; decide
  have d2 : Nat.card {d : Fin 6 × Fin 6 // s(d.1, d.2) = s(4, 5)} = 2 := by
    rw [Nat.card_eq_fintype_card]; decide
  have b (c : ZMod 4 → Bool) (m : ℕ)
      (h : Fintype.card {c' : Fin 4 → Bool // ∃ t : Fin 4, ∀ x : Fin 4, c' x = c (x + t : Fin 4)} = m) :
      Nat.card {c' : ZMod 4 → Bool // forgetNumbers c' = forgetNumbers c} = m := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight fun c' => forgetNumbers_eq c c'), ← h,
      ← Nat.card_eq_fintype_card]
    rfl
  have b1 := b (fun _ => false) 1 (by decide)
  have b2 := b (fun x => decide (x = 0)) 4 (by decide)
  refine ⟨⟨fun P => ⟨8, card_round 8 P⟩, ?_, ?_, fun X _ => ⟨2, fun p => (card_two_teams p).2⟩⟩,
    card_round 8, ⟨d1, d2⟩, ⟨b1, b2⟩, fun X _ => card_two_teams, fun P hP => ?_, fun X hX => ?_⟩
  · rintro ⟨m, hm⟩
    have h1 := (hm (5, 5)).symm.trans d1
    have h2 := (hm (4, 5)).symm.trans d2
    omega
  · rintro ⟨m, hm⟩
    have h1 := (hm _).symm.trans b1
    have h2 := (hm _).symm.trans b2
    omega
  · have : Finite P := Nat.finite_of_card_ne_zero (by omega)
    have e : ZMod 8 ≃ P := (finCongr hP.symm).trans (Finite.equivFin P).symm
    exact ⟨⟨e, e.bijective⟩⟩
  · classical
    have : Finite X := Nat.finite_of_card_ne_zero (by omega)
    have := Fintype.ofFinite X
    rw [Nat.card_eq_fintype_card] at hX
    obtain ⟨R, -, hR⟩ := exists_subset_card_eq (s := (univ : Finset X)) (n := 5)
      (by rw [card_univ, hX]; norm_num)
    exact ⟨⟨(R, Rᶜ), hR, by rw [card_compl, hX, hR], disjoint_compl_right⟩⟩

/-- The divisions of `X` into two teams without names with `a` and `b` members: unordered pairs of sets
without a common element that contain all of `X`. -/
abbrev Divisions (X : Type*) (a b : ℕ) :=
  {d : Sym2 (Finset X) // ∃ A B : Finset X, d = s(A, B) ∧ #A = a ∧ #B = b ∧
    (∀ x, ¬ (x ∈ A ∧ x ∈ B)) ∧ ∀ x, x ∈ A ∨ x ∈ B}

/-- The division that is found by choosing one team. -/
def divide {X : Type*} [Fintype X] [DecidableEq X] {a b : ℕ} (h : Fintype.card X = a + b)
    (A : {A : Finset X // #A = a}) : Divisions X a b :=
  ⟨s(A.1, A.1ᶜ), A.1, A.1ᶜ, rfl, A.2, by rw [card_compl, A.2, h, Nat.add_sub_cancel_left],
    fun x hx => mem_compl.1 hx.2 hx.1, fun x => by simpa using em (x ∈ A.1)⟩

/-- Every division is found by choosing one team. -/
theorem divide_surjective {X : Type*} [Fintype X] [DecidableEq X] {a b : ℕ}
    (h : Fintype.card X = a + b) : Surjective (divide h) := by
  rintro ⟨d, A, B, rfl, hA, hB, h1, h2⟩
  have e : B = Aᶜ := by
    ext x
    have := h1 x
    have := h2 x
    rw [mem_compl]
    tauto
  subst e
  exact ⟨⟨A, hA⟩, rfl⟩

/-- Drill `dev.comb.tally.multinomial.how-many-choices/divide-into-teams`. For every set of ten people
there are 210 divisions into teams of 4 and 6, and 126 into two teams of 5. The first number is that of the
sets of 4 people, and every division is found once. There are 252 sets of 5 people, and every division is
found twice. -/
theorem divide_into_teams (X : Type*) [Fintype X] [DecidableEq X] (hX : Fintype.card X = 10) :
    (Nat.card (Divisions X 4 6) = 210 ∧ Nat.card (Divisions X 5 5) = 126) ∧
    (Nat.card {A : Finset X // #A = 4} = 210 ∧ Bijective (divide (X := X) (a := 4) (b := 6) hX)) ∧
    (Nat.card {A : Finset X // #A = 5} = 252 ∧
      ∀ d, Nat.card {A // divide (X := X) (a := 5) (b := 5) hX A = d} = 2) := by
  have c4 : Nat.card {A : Finset X // #A = 4} = 210 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_finset_len, hX]; rfl
  have c5 : Nat.card {A : Finset X // #A = 5} = 252 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_finset_len, hX]; rfl
  have b4 : Bijective (divide (X := X) (a := 4) (b := 6) hX) := by
    refine ⟨fun A B h => ?_, divide_surjective _⟩
    rcases Sym2.eq_iff.1 (congrArg Subtype.val h) with ⟨e, -⟩ | ⟨e, -⟩
    · exact Subtype.ext e
    · have := congrArg card e
      rw [card_compl, A.2, B.2, hX] at this
      omega
  have f5 (d) : Nat.card {A // divide (X := X) (a := 5) (b := 5) hX A = d} = 2 := by
    obtain ⟨A, rfl⟩ := divide_surjective (X := X) (a := 5) (b := 5) hX d
    have hc : #(A.1ᶜ) = 5 := by rw [card_compl, A.2, hX]
    have hne : A.1 ≠ A.1ᶜ := fun e => by
      obtain ⟨x, hx⟩ := card_pos.1 (by rw [A.2]; norm_num : 0 < #A.1)
      have hx' := hx
      rw [e] at hx'
      exact mem_compl.1 hx' hx
    rw [← Nat.card_fin 2]
    symm
    refine Nat.card_eq_of_bijective (![⟨A, rfl⟩, ⟨⟨A.1ᶜ, hc⟩, Subtype.ext ?_⟩]) ⟨?_, ?_⟩
    · change s(A.1ᶜ, A.1ᶜᶜ) = s(A.1, A.1ᶜ)
      rw [compl_compl, Sym2.eq_swap]
    · intro i j h
      have h' := congrArg (fun a => a.1.1) h
      fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h' hne | exact absurd h'.symm hne
    · rintro ⟨B, h⟩
      rcases Sym2.eq_iff.1 (congrArg Subtype.val h) with ⟨e, -⟩ | ⟨e, -⟩
      · exact ⟨0, Subtype.ext (Subtype.ext e.symm)⟩
      · exact ⟨1, Subtype.ext (Subtype.ext e.symm)⟩
  refine ⟨⟨(Nat.card_eq_of_bijective _ b4).symm.trans c4, ?_⟩, ⟨c4, b4⟩, c5, f5⟩
  have := card_of_fibres _ 2 f5
  omega

/-! ### Equal letters -/

/-- The letters of COFFEE. -/
inductive Letter
  | C
  | O
  | F
  | E
  deriving DecidableEq, Fintype

/-- How often each letter occurs in COFFEE. -/
def coffeeCount : Letter → ℕ
  | .C => 1
  | .O => 1
  | .F => 2
  | .E => 2

/-- The words with exactly the letters of COFFEE. -/
abbrev CoffeeWord := {w : Fin 6 → Letter // ∀ i, Nat.card {p // w p = i} = coffeeCount i}

/-- The letter `c` stands on two neighbouring places. -/
def Together (c : Letter) (w : Fin 6 → Letter) : Prop :=
  ∃ p q : Fin 6, q.val = p.val + 1 ∧ w p = c ∧ w q = c

instance (c : Letter) (w : Fin 6 → Letter) : Decidable (Together c w) := by
  unfold Together; infer_instance

/-- Counting the words of COFFEE with a further property is counting in a finite list. -/
theorem card_coffee (P : (Fin 6 → Letter) → Prop) [DecidablePred P] (m : ℕ)
    (h : #{w : Fin 6 → Letter | (∀ i, #{p | w p = i} = coffeeCount i) ∧ P w} = m) :
    Nat.card {w : CoffeeWord // P w.1} = m := by
  rw [Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter _ P), ← h, ← Fintype.card_subtype,
    ← Nat.card_eq_fintype_card]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun w => ?_)
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Drill `dev.comb.tally.multinomial.how-many-choices/coffee`. COFFEE has these letters. There are 180
words, 60 with the two F next to each other, and 24 with the two F and the two E next to each other. These
are the values of the three formulas in the explanation. -/
theorem coffee :
    (∀ i, #{p | (![.C, .O, .F, .F, .E, .E] : Fin 6 → Letter) p = i} = coffeeCount i) ∧
    (Nat.card CoffeeWord = 180 ∧ Nat.card {w : CoffeeWord // Together .F w.1} = 60 ∧
      Nat.card {w : CoffeeWord // Together .F w.1 ∧ Together .E w.1} = 24) ∧
    ((Nat.factorial 6 : ℚ) / (Nat.factorial 2 * Nat.factorial 2) = 180 ∧
      (Nat.factorial 5 : ℚ) / Nat.factorial 2 = 60 ∧ Nat.factorial 4 = 24) := by
  refine ⟨by decide, ⟨?_, card_coffee (Together .F) 60 (by decide +kernel),
    card_coffee (fun w => Together .F w ∧ Together .E w) 24 (by decide +kernel)⟩,
    by norm_num [Nat.factorial], by norm_num [Nat.factorial], rfl⟩
  have h := formula_by_names (n := 6) (k := coffeeCount) (by decide)
  have e : ∏ i, ((coffeeCount i).factorial : ℚ) = 4 := by
    rw [← Nat.cast_prod, show ∏ i, (coffeeCount i).factorial = 4 by decide]
    norm_num
  rw [e] at h
  norm_num [Nat.factorial] at h
  exact_mod_cast h

/-! ### Which kind is it? -/

/-- Drill `dev.comb.tally.multinomial.how-many-choices/ten-things`. For every set `X` of ten things: 1000
words of length 3, 720 arrangements, 120 sets, 220 selections with repetition. These are the values in the
explanation, and there are 220 rows of three stars and nine bars. -/
theorem ten_things (X : Type*) [Fintype X] (hX : Fintype.card X = 10) :
    (Nat.card (Fin 3 → X) = 1000 ∧ Nat.card {w : Fin 3 → X // Injective w} = 720 ∧
      Nat.card {s : Finset X // #s = 3} = 120 ∧ Nat.card {m : X → ℕ // ∑ x, m x = 3} = 220) ∧
    (10 ^ 3 = 1000 ∧ 10 * 9 * 8 = 720 ∧ (720 / 6 : ℚ) = 120 ∧ Nat.choose 10 3 = 120 ∧
      Nat.choose 12 3 = 220) ∧
    Nat.card {s : List Arche.Developments.HowManyChoices.Claim5.Sign //
      s.count .star = 3 ∧ s.count .bar = 9} = 220 := by
  have h := four_numbers X 10 3 (by norm_num) hX
  exact ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩,
    ⟨by norm_num, by norm_num, by norm_num, rfl, rfl⟩,
    (Arche.Developments.HowManyChoices.Claim5.certificate.1 10 3 (by norm_num)).2.2.2⟩

/-- Drill `dev.comb.tally.multinomial.how-many-choices/coins-for-children`. A way to share out is the
number `m i` of coins of each child `i`. There are `binom 7 2 = 21` ways, and `binom 4 2 = 6` if every child
gets a coin, as many as there are ways to share out two coins freely. -/
theorem coins_for_children :
    (Nat.card {m : Fin 3 → ℕ // ∑ i, m i = 5} = 21 ∧
      Nat.card {m : Fin 3 → ℕ // ∑ i, m i = 5 ∧ ∀ i, 1 ≤ m i} = 6) ∧
    Nat.card {m : Fin 3 → ℕ // ∑ i, m i = 2} = 6 ∧
    Nat.choose 7 2 = 21 ∧ Nat.choose 4 2 = 6 ∧
    Nat.card {s : List Arche.Developments.HowManyChoices.Claim5.Sign //
      s.count .star = 5 ∧ s.count .bar = 2} = 21 := by
  have h2 : Nat.card {m : Fin 3 → ℕ // ∑ i, m i = 2} = 6 := card_selection 3 2 (by norm_num)
  exact ⟨⟨card_selection 3 5 (by norm_num), (card_positive_eq 3 5 (by norm_num)).trans h2⟩, h2,
    rfl, rfl, (Arche.Developments.HowManyChoices.Claim5.certificate.1 3 5 (by norm_num)).2.2.2⟩

open MvPolynomial in
/-- The coefficient of `x₁ ^ m₁ ⋯ xᵣ ^ mᵣ` in `(x₁ + ⋯ + xᵣ) ^ n`, for unknowns `xᵢ`, is the number of words
with these letter counts if the `mᵢ` have the sum `n`, and `0` if not. -/
theorem coeff_power (r n : ℕ) (m : Fin r →₀ ℕ) :
    ((∑ i, X i : MvPolynomial (Fin r) ℤ) ^ n).coeff m =
      if ∑ i, m i = n then (multinom n m : ℤ) else 0 := by
  classical
  have hp (k : Fin r → ℕ) : powerProduct (X : Fin r → MvPolynomial (Fin r) ℤ) k =
      monomial (Finsupp.equivFunOnFinite.symm k) 1 := by
    rw [powerProduct, List.prod_ofFn, monomial_eq, Finsupp.prod_fintype _ _ fun i => pow_zero _]
    simp
  have hc (k : Fin r → ℕ) : ((multinom n k : MvPolynomial (Fin r) ℤ) * powerProduct X k).coeff m =
      if (m : Fin r → ℕ) = k then (multinom n k : ℤ) else 0 := by
    rw [hp, ← map_natCast (C : ℤ →+* MvPolynomial (Fin r) ℤ), coeff_C_mul, coeff_monomial]
    simp only [Equiv.eq_symm_apply]
    split_ifs with h1 h2 h2
    · simp
    · exact absurd h1 h2
    · exact absurd h2 h1
    · simp
  rw [multinomial_theorem X (fun i j => mul_comm _ _) n, coeff_sum, sum_congr rfl fun k _ => hc k,
    sum_ite_eq]
  simp only [mem_index]

/-- There is a word for all given letter counts. -/
theorem multinom_ne_zero {r n : ℕ} (k : Fin r → ℕ) (h : ∑ i, k i = n) : multinom n k ≠ 0 := by
  intro h0
  have := factorial_eq h.symm
  rw [h0, mul_zero] at this
  exact n.factorial_ne_zero this

/-- The exponents of `x²yz`. -/
noncomputable def xxyz : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![2, 1, 1]

open MvPolynomial in
/-- Drill `dev.comb.tally.multinomial.how-many-choices/power-of-a-sum`, for unknowns `x = X 0`, `y = X 1`,
`z = X 2` over the integers. In `(x + y + z)⁴` the coefficient of `x²yz` is 12, the number of words with
the letters `x, x, y, z`; the sum of all coefficients is `3 ^ 4 = 81`, the number of words of length 4; and
15 different products occur, exactly those with exponents of sum 4. -/
theorem power_of_a_sum :
    let f : MvPolynomial (Fin 3) ℤ := (X 0 + X 1 + X 2) ^ 4
    (monomial xxyz (1 : ℤ) = X 0 ^ 2 * X 1 * X 2 ∧ f.coeff xxyz = 12 ∧
      ∑ m ∈ f.support, f.coeff m = 81 ∧ #f.support = 15) ∧
    (Nat.card {w : Fin 4 → Fin 3 // ∀ i, Nat.card {p // w p = i} = (![2, 1, 1] : Fin 3 → ℕ) i} = 12 ∧
      (Nat.factorial 4 : ℚ) / Nat.factorial 2 = 12 ∧ Nat.card (Fin 4 → Fin 3) = 81) ∧
    (∀ m, m ∈ f.support ↔ m 0 + m 1 + m 2 = 4) ∧
    Nat.card {m : Fin 3 → ℕ // ∑ i, m i = 4} = 15 ∧ Nat.choose 6 2 = 15 := by
  intro f
  have hf : f = (∑ i, X i) ^ 4 := by rw [Fin.sum_univ_three]
  have hw : multinom 4 (![2, 1, 1] : Fin 3 → ℕ) = 12 := by
    have h := formula_by_names (n := 4) (k := (![2, 1, 1] : Fin 3 → ℕ)) (by decide)
    norm_num [Fin.prod_univ_three, Nat.factorial] at h
    exact_mod_cast h
  have hs (m : Fin 3 →₀ ℕ) : m ∈ f.support ↔ ∑ i, m i = 4 := by
    rw [mem_support_iff, hf, coeff_power]
    split_ifs with h
    · simpa [h] using multinom_ne_zero _ h
    · simp [h]
  have hsel : Nat.card {m : Fin 3 → ℕ // ∑ i, m i = 4} = 15 := card_selection 3 4 (by norm_num)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨hw, by norm_num [Nat.factorial], by simp⟩, fun m => ?_, hsel, rfl⟩
  · rw [monomial_eq, Finsupp.prod_fintype _ _ fun i => pow_zero _, Fin.prod_univ_three]
    simp [xxyz]
  · rw [hf, coeff_power, ite_eq_left (by decide)]
    exact_mod_cast hw
  · have h := eval_eq (fun _ => (1 : ℤ)) f
    simp only [one_pow, prod_const_one, mul_one] at h
    rw [← h]
    simp [f]
  · rw [← hsel, ← Nat.card_eq_finsetCard]
    exact Nat.card_congr (Finsupp.equivFunOnFinite.subtypeEquiv fun m => hs m)
  · rw [hs, Fin.sum_univ_three]

end Arche.Drills.Items.HowManyChoices
