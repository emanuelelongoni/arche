import Arche.Developments.OnePicture.Claim1
import Arche.Lessons.Designs.Latin

set_option autoImplicit false

namespace Arche.Developments.OnePicture.Claim2

/-!
Certificate for the claim `m2` of `dev.geo.projective.order.one-picture-in-common`, stated in the
section "Decks from tables" and in its exercise "A recipe for 57 cards".

`Affine R n` of the lessons says: every card has `n` pictures, two pictures are on exactly one card,
through every picture there is exactly one card parallel to a given one, and there are three
pictures not on one card. `Parallel R a b` says that `a = b` or that `a` and `b` have no picture in
common.
-/

open Function
open Claim1 (IsPlane RuleOne RuleTwo RuleThree)
open Arche.Lessons.Designs.Latin (Affine Parallel ExistsFamily)

/-! ### Taking a card away -/

section
variable {P L : Type} {I : P → L → Prop} {n : ℕ}

/-- What is left if the card `c` and all pictures on it are taken away. -/
def rest (I : P → L → Prop) (c : L) (l : {l // l ≠ c}) (p : {p // ¬ I p c}) : Prop := I p.1 l.1

theorem card_ne {A : Type*} [Finite A] (a : A) : Nat.card {x // x ≠ a} = Nat.card A - 1 := by
  classical
  have := Fintype.ofFinite A
  simp [Nat.card_eq_fintype_card, Fintype.card_subtype_compl]

/-- Two remaining cards are parallel exactly if they shared a picture of the lost card. -/
theorem parallel_iff (h : IsPlane I) {c : L} (l m : {l // l ≠ c}) :
    Parallel (rest I c) l m ↔ ∃ a, I a c ∧ I a l.1 ∧ I a m.1 := by
  constructor
  · rintro (rfl | d)
    · obtain ⟨a, ⟨x, y⟩, -⟩ := h.1 l.1 c l.2
      exact ⟨a, y, x, x⟩
    · by_cases e : l.1 = m.1
      · obtain ⟨a, ⟨x, y⟩, -⟩ := h.1 l.1 c l.2
        exact ⟨a, y, x, e ▸ x⟩
      obtain ⟨a, ⟨x, y⟩, -⟩ := h.1 l.1 m.1 e
      by_contra! no
      exact d ⟨a, fun ac => no a ac x y⟩ x y
  · rintro ⟨a, ac, al, am⟩
    by_cases e : l = m
    · exact Or.inl e
    refine Or.inr fun p pl pm => p.2 ?_
    have := (h.1 l.1 m.1 (fun u => e (Subtype.ext u))).unique ⟨pl, pm⟩ ⟨al, am⟩
    exact this ▸ ac

variable [Finite P] (h : IsPlane I) (size : ∀ c, Nat.card {p // I p c} = n + 1)
include h size

/-- All counts of the plane, from the claim `m1`. -/
theorem counts : 2 ≤ n ∧ (∀ p, Nat.card {c // I p c} = n + 1) ∧ Nat.card P = n ^ 2 + n + 1 ∧
    Nat.card L = n ^ 2 + n + 1 := by
  obtain ⟨k, h2, hl, hp, cp, cl⟩ := Claim1.order h
  obtain ⟨a, -⟩ := h.2.2
  obtain ⟨c, -⟩ := Claim1.without h a
  have e : k = n := by have := hl c; have := size c; omega
  subst e
  exact ⟨h2, hp, cp, cl⟩

theorem rest_size (c : L) (l : {l // l ≠ c}) : Nat.card {p // rest I c l p} = n := by
  obtain ⟨a, ⟨al, ac⟩, ua⟩ := h.1 l.1 c l.2
  let e : {p // rest I c l p} ≃ {x : {x // I x l.1} // x ≠ ⟨a, al⟩} :=
    { toFun := fun p => ⟨⟨p.1.1, p.2⟩, fun u => p.1.2 (by
        have : p.1.1 = a := congrArg Subtype.val u
        exact this ▸ ac)⟩
      invFun := fun x => ⟨⟨x.1.1, fun u => x.2 (Subtype.ext (ua _ ⟨x.1.2, u⟩))⟩, x.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, card_ne, size]
  rfl

theorem rest_points (c : L) : Nat.card {p // ¬ I p c} = n ^ 2 := by
  classical
  have := Fintype.ofFinite P
  have a := (counts h size).2.2.1
  have b := size c
  rw [Nat.card_eq_fintype_card] at a b ⊢
  rw [Fintype.card_subtype_compl, a, b]
  omega

theorem rest_affine (c : L) : Affine (rest I c) n := by
  obtain ⟨h2, hp, cp, cl⟩ := counts h size
  have finL : Finite L := Nat.finite_of_card_ne_zero (by omega)
  refine ⟨fun l => ?_, fun p q ne => ?_, fun l p => ?_, ?_⟩
  · exact ⟨Finite.equivFinOfCardEq (rest_size h size c l)⟩
  · obtain ⟨l, ⟨pl, ql⟩, u⟩ := h.2.1 p.1 q.1 (fun e => ne (Subtype.ext e))
    exact ⟨⟨l, fun e => p.2 (e ▸ pl)⟩, ⟨pl, ql⟩, fun m hm => Subtype.ext (u m.1 hm)⟩
  · obtain ⟨a, ⟨al, ac⟩, ua⟩ := h.1 l.1 c l.2
    obtain ⟨m, ⟨pm, am⟩, um⟩ := h.2.1 p.1 a (fun e => p.2 (e ▸ ac))
    refine ⟨⟨m, fun e => p.2 (e ▸ pm)⟩, ⟨pm, (parallel_iff h _ _).mpr ⟨a, ac, am, al⟩⟩, ?_⟩
    rintro k ⟨pk, par⟩
    obtain ⟨b, bc, bk, bl⟩ := (parallel_iff h _ _).mp par
    have e : b = a := ua b ⟨bl, bc⟩
    subst e
    exact Subtype.ext (um k.1 ⟨pk, bk⟩)
  · have : 1 < Nat.card L := by rw [cl]; nlinarith
    have := Finite.one_lt_card_iff_nontrivial.mp this
    obtain ⟨l, hl⟩ := exists_ne c
    have : 1 < Nat.card {p // rest I c ⟨l, hl⟩ p} := by rw [rest_size h size]; omega
    have := Finite.one_lt_card_iff_nontrivial.mp this
    obtain ⟨p, q, ne⟩ := exists_pair_ne {p // rest I c ⟨l, hl⟩ p}
    obtain ⟨r, rl, rc⟩ := Claim1.neither h l c
    have ne' : p.1.1 ≠ q.1.1 := fun e => ne (Subtype.ext (Subtype.ext e))
    refine ⟨p.1, q.1, ⟨r, rc⟩, fun e => ne (Subtype.ext e), fun m pm qm rm => rl ?_⟩
    have e := (h.2.1 _ _ ne').unique (y₁ := m.1) (y₂ := l) ⟨pm, qm⟩ ⟨p.2, q.2⟩
    exact e ▸ rm

/-- There are `n + 1` parallel classes. -/
theorem rest_classes (c : L) : Nat.card (Quot (Parallel (rest I c))) = n + 1 := by
  obtain ⟨h2, hp, cp, cl⟩ := counts h size
  have meet (l : {l // l ≠ c}) := h.1 l.1 c l.2
  choose f hf uf using meet
  let g : Quot (Parallel (rest I c)) → {a // I a c} :=
    Quot.lift (fun l => ⟨f l, (hf l).2⟩) (fun l m par => by
      obtain ⟨a, ac, al, am⟩ := (parallel_iff h l m).mp par
      exact Subtype.ext ((uf l a ⟨al, ac⟩).symm.trans (uf m a ⟨am, ac⟩)))
  have bij : Bijective g := by
    constructor
    · rintro ⟨l⟩ ⟨m⟩ e
      have e' : f l = f m := congrArg Subtype.val e
      exact Quot.sound ((parallel_iff h l m).mpr ⟨f l, (hf l).2, (hf l).1, e' ▸ (hf m).1⟩)
    · rintro ⟨a, ac⟩
      have : 1 < Nat.card {l // I a l} := by rw [hp]; omega
      have : Finite {l // I a l} := Nat.finite_of_card_ne_zero (by omega)
      have := Finite.one_lt_card_iff_nontrivial.mp ‹1 < Nat.card {l // I a l}›
      obtain ⟨l, hl⟩ := exists_ne (⟨c, ac⟩ : {l // I a l})
      exact ⟨Quot.mk _ ⟨l.1, fun e => hl (Subtype.ext e)⟩, Subtype.ext (uf _ a ⟨l.2, ac⟩).symm⟩
  rw [Nat.card_congr (Equiv.ofBijective g bij), size]

/-- Each parallel class has `n` cards. -/
theorem rest_class (c : L) (l : {l // l ≠ c}) :
    Nat.card {m // Parallel (rest I c) m l} = n := by
  obtain ⟨h2, hp, cp, cl⟩ := counts h size
  have finL : Finite L := Nat.finite_of_card_ne_zero (by omega)
  obtain ⟨a, ⟨al, ac⟩, ua⟩ := h.1 l.1 c l.2
  have key (m : {l // l ≠ c}) : Parallel (rest I c) m l ↔ I a m.1 := by
    rw [parallel_iff h]
    constructor
    · rintro ⟨b, bc, bm, bl⟩
      exact ua b ⟨bl, bc⟩ ▸ bm
    · exact fun am => ⟨a, ac, am, al⟩
  let e : {m // Parallel (rest I c) m l} ≃ {x : {x // I a x} // x ≠ ⟨c, ac⟩} :=
    { toFun := fun m => ⟨⟨m.1.1, (key _).mp m.2⟩, fun u => m.1.2 (congrArg Subtype.val u)⟩
      invFun := fun x => ⟨⟨x.1.1, fun u => x.2 (Subtype.ext u)⟩, (key _).mpr x.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, card_ne, hp]
  rfl

end

/-! ### The tables -/

/-- A table is a Latin square: in each row `x` and in each column `y` every value occurs once. -/
def IsLatin {S : Type*} (T : S → S → S) : Prop :=
  (∀ x, Bijective fun y => T x y) ∧ ∀ y, Bijective fun x => T x y

/-- If two tables are laid on each other, every pair of values occurs exactly once. -/
def Orthogonal {S : Type*} (T U : S → S → S) : Prop :=
  Bijective fun z : S × S => (T z.1 z.2, U z.1 z.2)

/-- The table with `m x + y` modulo `k` in the row `x` and the column `y`. -/
def table (k : ℕ) (m : ZMod k) (x y : ZMod k) : ZMod k := m * x + y

/-- The value that is constant on the cards of a class: the row number for the class `none`, and
`m x + y` for the class `some m`. For `m = 0` this is the column number. -/
def value {p : ℕ} : Option (ZMod p) → ZMod p × ZMod p → ZMod p
  | none, z => z.1
  | some m, z => table p m z.1 z.2

/-- The deck of the recipe. Pictures: the places `(x, y)`, and one new picture for each class. Cards:
for each class and each `c` the places with the value `c` and the new picture of the class; and one
card `none` with the new pictures. -/
def deck (p : ℕ) : (ZMod p × ZMod p) ⊕ Option (ZMod p) → Option (Option (ZMod p) × ZMod p) → Prop
  | .inl z, some (k, c) => value k z = c
  | .inl _, none => False
  | .inr j, some (k, _) => j = k
  | .inr _, none => True

section
variable {p : ℕ} [Fact p.Prime]

theorem latin_table {m : ZMod p} (hm : m ≠ 0) : IsLatin (table p m) := by
  refine ⟨fun x => Finite.injective_iff_bijective.mp fun y y' e => add_left_cancel e,
    fun y => Finite.injective_iff_bijective.mp fun x x' e => ?_⟩
  exact mul_left_cancel₀ hm (add_right_cancel e)

theorem value_pair {j k : Option (ZMod p)} (h : j ≠ k) :
    Bijective fun z : ZMod p × ZMod p => (value j z, value k z) := by
  apply Finite.injective_iff_bijective.mp
  rintro ⟨x, y⟩ ⟨u, v⟩ e
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  rcases j with _ | m <;> rcases k with _ | m' <;> simp only [value, table] at e1 e2
  · exact absurd rfl h
  · subst e1
    rw [add_left_cancel e2]
  · subst e2
    rw [add_left_cancel e1]
  · have ne : m - m' ≠ 0 := sub_ne_zero.mpr fun e => h (congrArg some e)
    have : (m - m') * (x - u) = 0 := by linear_combination e1 - e2
    have xu := sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left ne)
    subst xu
    rw [add_left_cancel e1]

theorem value_join {z w : ZMod p × ZMod p} (h : z ≠ w) : ∃! k, value k z = value k w := by
  have ex : ∃ k, value k z = value k w := by
    by_cases e : z.1 = w.1
    · exact ⟨none, e⟩
    have ne := sub_ne_zero.mpr e
    refine ⟨some ((w.2 - z.2) / (z.1 - w.1)), ?_⟩
    have := div_mul_cancel₀ (w.2 - z.2) ne
    simp only [value, table]
    linear_combination this
  obtain ⟨k, hk⟩ := ex
  refine ⟨k, hk, fun j hj => ?_⟩
  by_contra ne
  exact h ((value_pair ne).1 (Prod.ext hj hk))

theorem deck_two : RuleTwo (deck p) := by
  rintro (z | j) (w | k) h
  · obtain ⟨k, hk, uk⟩ := value_join (fun e => h (congrArg Sum.inl e) : z ≠ w)
    refine ⟨some (k, value k z), ⟨rfl, hk.symm⟩, ?_⟩
    rintro (_ | ⟨j, c⟩) ⟨h1, h2⟩
    · exact h1.elim
    · change value j z = c at h1
      change value j w = c at h2
      have e := uk j (h1.trans h2.symm)
      subst e
      rw [h1]
  · refine ⟨some (k, value k z), ⟨rfl, rfl⟩, ?_⟩
    rintro (_ | ⟨j, c⟩) ⟨h1, h2⟩
    · exact h1.elim
    · change value j z = c at h1
      change k = j at h2
      subst h2
      rw [h1]
  · refine ⟨some (j, value j w), ⟨rfl, rfl⟩, ?_⟩
    rintro (_ | ⟨i, c⟩) ⟨h1, h2⟩
    · exact h2.elim
    · change value i w = c at h2
      change j = i at h1
      subst h1
      rw [h2]
  · refine ⟨none, ⟨trivial, trivial⟩, ?_⟩
    rintro (_ | ⟨i, c⟩) ⟨h1, h2⟩
    · rfl
    · exact absurd (congrArg Sum.inr (Eq.trans h1 (Eq.symm h2))) h

theorem deck_one : RuleOne (deck p) := by
  rintro (_ | ⟨j, c⟩) (_ | ⟨k, d⟩) h
  · exact absurd rfl h
  · refine ⟨.inr k, ⟨trivial, rfl⟩, ?_⟩
    rintro (z | i) ⟨h1, h2⟩
    · exact h1.elim
    · exact congrArg Sum.inr h2
  · refine ⟨.inr j, ⟨rfl, trivial⟩, ?_⟩
    rintro (z | i) ⟨h1, h2⟩
    · exact h2.elim
    · exact congrArg Sum.inr h1
  · by_cases e : j = k
    · subst e
      refine ⟨.inr j, ⟨rfl, rfl⟩, ?_⟩
      rintro (z | i) ⟨h1, h2⟩
      · change value j z = c at h1
        change value j z = d at h2
        exact absurd (by rw [← h1, ← h2]) h
      · exact congrArg Sum.inr h1
    · obtain ⟨z, hz⟩ := (value_pair e).2 (c, d)
      obtain ⟨z1, z2⟩ := Prod.mk.inj hz
      refine ⟨.inl z, ⟨z1, z2⟩, ?_⟩
      rintro (w | i) ⟨h1, h2⟩
      · exact congrArg Sum.inl ((value_pair e).1 ((Prod.ext h1 h2 : (_, _) = (c, d)).trans hz.symm))
      · exact absurd (Eq.trans (Eq.symm h1) h2) e

theorem deck_three : RuleThree (deck p) := by
  refine ⟨.inl (0, 0), .inl (0, 1), .inl (1, 0), .inl (1, 1), by simp, by simp, by simp, by simp,
    by simp, by simp, ?_⟩
  rintro (_ | ⟨_ | m, c⟩)
  · simp [deck]
  · simp only [deck, value]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro ⟨h1, h2, h3⟩ <;> exact zero_ne_one (α := ZMod p) (by grind)
  · simp only [deck, value, table]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro ⟨h1, h2, h3⟩ <;> exact zero_ne_one (α := ZMod p) (by grind)

theorem deck_plane : IsPlane (deck p) := ⟨deck_one, deck_two, deck_three⟩

theorem deck_counts : (∀ c, Nat.card {q // deck p q c} = p + 1) ∧
    Nat.card ((ZMod p × ZMod p) ⊕ Option (ZMod p)) = p ^ 2 + p + 1 ∧
    Nat.card (Option (Option (ZMod p) × ZMod p)) = p ^ 2 + p + 1 := by
  have pics : Nat.card ((ZMod p × ZMod p) ⊕ Option (ZMod p)) = p ^ 2 + p + 1 := by
    simp [Nat.card_eq_fintype_card, ZMod.card]
    ring
  obtain ⟨n, -, hl, -, cp, cl⟩ := Claim1.order (deck_plane (p := p))
  have e : n = p := by
    rw [pics] at cp
    rcases lt_trichotomy n p with u | u | u
    · nlinarith
    · exact u
    · nlinarith
  subst e
  exact ⟨hl, cp, cl⟩

end

theorem cast_ne {p m m' : ℕ} (h : m < p) (h' : m' < p) (ne : m ≠ m') :
    (m : ZMod p) ≠ (m' : ZMod p) := by
  intro e
  rw [ZMod.natCast_eq_natCast_iff'] at e
  rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt h'] at e
  exact ne e

/-- The claim `m2`. -/
theorem certificate :
    -- take the card `c` with its pictures out of a projective plane with `n + 1` pictures on each card
    (∀ (P L : Type) (I : P → L → Prop) (n : ℕ), Finite P → IsPlane I →
      (∀ c, Nat.card {p // I p c} = n + 1) → ∀ c : L,
      -- what is left is an affine plane with `n ^ 2` pictures, `n` of them on every card
      Affine (rest I c) n ∧ Nat.card {p // ¬ I p c} = n ^ 2 ∧
      (∀ l, Nat.card {p // rest I c l p} = n) ∧
      -- its cards fall into `n + 1` classes of `n` cards that have nothing in common any more
      Equivalence (Parallel (rest I c)) ∧ Nat.card (Quot (Parallel (rest I c))) = n + 1 ∧
      (∀ l, Nat.card {m // Parallel (rest I c) m l} = n) ∧
      -- and there are `n - 1` Latin squares of order `n`, any two of them orthogonal
      ExistsFamily n (n - 1)) ∧
    -- for a prime `p` and `m = 1, ..., p - 1` the tables `m x + y` are Latin squares, and any two of
    -- them are orthogonal
    (∀ p : ℕ, p.Prime → ∀ m : ℕ, 1 ≤ m → m < p → IsLatin (table p m) ∧
      ∀ m' : ℕ, 1 ≤ m' → m' < p → m ≠ m' → Orthogonal (table p m) (table p m')) ∧
    -- the classes of the deck are the rows, the columns (`m = 0`), and the tables
    (∀ (p : ℕ) (x y m : ZMod p), value none (x, y) = x ∧ value (some 0) (x, y) = y ∧
      value (some m) (x, y) = m * x + y) ∧
    -- for every prime `p` the deck made from them satisfies the three rules, with `p + 1` pictures on
    -- each card, `p ^ 2 + p + 1` pictures and as many cards
    (∀ p : ℕ, p.Prime → IsPlane (deck p) ∧ (∀ c, Nat.card {q // deck p q c} = p + 1) ∧
      Nat.card ((ZMod p × ZMod p) ⊕ Option (ZMod p)) = p ^ 2 + p + 1 ∧
      Nat.card (Option (Option (ZMod p) × ZMod p)) = p ^ 2 + p + 1) ∧
    -- for `p = 7`: 49 places and 8 new pictures; 56 cards and one more, 57; 8 pictures on each
    (IsPlane (deck 7) ∧ Nat.card (ZMod 7 × ZMod 7) = 49 ∧ Nat.card (Option (ZMod 7)) = 8 ∧
      Nat.card (Option (ZMod 7) × ZMod 7) = 56 ∧
      Nat.card (Option (Option (ZMod 7) × ZMod 7)) = 57 ∧
      ∀ c, Nat.card {q // deck 7 q c} = 8) ∧
    -- modulo 6 the first table is a Latin square; for `m = 2` the column `y = 0` has the entries
    -- 0, 2, 4, 0, 2, 4, and the table is not a Latin square
    (IsLatin (table 6 1) ∧
      (List.range 6).map (fun x => (2 * x + 0) % 6) = [0, 2, 4, 0, 2, 4] ∧
      (∀ x : ℕ, table 6 2 x 0 = ((2 * x + 0) % 6 : ℕ)) ∧ ¬ IsLatin (table 6 2)) ∧
    -- the picture: the tables `x + y` and `2 x + y` modulo 3, row by row, and they are orthogonal
    ((List.range 3).map (fun x => (List.range 3).map fun y => (1 * x + y) % 3) =
        [[0, 1, 2], [1, 2, 0], [2, 0, 1]] ∧
      (List.range 3).map (fun x => (List.range 3).map fun y => (2 * x + y) % 3) =
        [[0, 1, 2], [2, 0, 1], [1, 2, 0]] ∧
      IsLatin (table 3 1) ∧ IsLatin (table 3 2) ∧ Orthogonal (table 3 1) (table 3 2)) := by
  have tables (p : ℕ) (hp : p.Prime) (m : ℕ) (h1 : 1 ≤ m) (h2 : m < p) :
      IsLatin (table p m) ∧ ∀ m' : ℕ, 1 ≤ m' → m' < p → m ≠ m' →
        Orthogonal (table p m) (table p m') := by
    have : Fact p.Prime := ⟨hp⟩
    refine ⟨latin_table ?_, fun m' _ h3 ne => ?_⟩
    · simpa using cast_ne h2 (by omega : 0 < p) (by omega)
    · exact value_pair fun e => cast_ne h2 h3 ne (Option.some.inj e)
  have decks (p : ℕ) (hp : p.Prime) := by
    have : Fact p.Prime := ⟨hp⟩
    exact And.intro (deck_plane (p := p)) (deck_counts (p := p))
  have p7 : Nat.Prime 7 := by norm_num
  have p3 : Nat.Prime 3 := by norm_num
  refine ⟨?_, tables, fun p x y m => ⟨rfl, by simp [value, table], rfl⟩, decks,
    ⟨(decks 7 p7).1, by simp, by simp, by simp, (decks 7 p7).2.2.2, (decks 7 p7).2.1⟩,
    ⟨⟨by unfold Bijective table; decide, by unfold Bijective table; decide⟩, by decide,
      fun x => ?_, fun h => ?_⟩, by decide, by decide, ?_, ?_, ?_⟩
  · intro P L I n fin h size c
    have aff := rest_affine h size c
    exact ⟨aff, rest_points h size c, rest_size h size c,
      ⟨fun _ => Or.inl rfl, Lessons.Designs.Latin.symmetry,
        Lessons.Designs.Latin.transitivity aff⟩, rest_classes h size c, rest_class h size c,
      (Lessons.Designs.Latin.latin (counts h size).1).2.1.mpr ⟨_, _, _, aff⟩⟩
  · simp [table]
  · have e : (0 : ZMod 6) = 3 := (h.2 0).1 (by decide)
    revert e
    decide
  · simpa using (tables 3 p3 1 le_rfl (by norm_num)).1
  · simpa using (tables 3 p3 2 (by norm_num) (by norm_num)).1
  · simpa using (tables 3 p3 1 le_rfl (by norm_num)).2 2 (by norm_num) (by norm_num) (by norm_num)

end Arche.Developments.OnePicture.Claim2
