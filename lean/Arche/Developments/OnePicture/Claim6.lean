import Arche.Developments.OnePicture.Claim4

set_option autoImplicit false

/-!
Certificate for the claim `m6` of `dev.geo.projective.order.one-picture-in-common`, stated in the
problem "Two lost cards".

A deck is a set `L` of cards, and a card is the set of its pictures. `S` is the set of the lost cards,
and `L \ S` is the set of the cards that remain.
-/

namespace Arche.Developments.OnePicture.Claim6
open Arche.Developments.OnePicture.Claim4

variable {P : Type*}

/-- The cards of `L` are the lines of a projective plane of order `n` on the finite set `P`. -/
def Deck (L : Set (Set P)) (n : ℕ) : Prop := HasOrder (fun (p : P) (l : L) => p ∈ l.1) n

/-- How often the picture `p` occurs on the cards of `R`. -/
noncomputable def occ (R : Set (Set P)) (p : P) : ℕ := {r ∈ R | p ∈ r}.ncard

/-- One never sees `x` and `y` together on a card of `R`. -/
def Apart (R : Set (Set P)) (x y : P) : Prop := ¬ ∃ r ∈ R, x ∈ r ∧ y ∈ r

/-- The picture `x` with all pictures that one never sees together with it on a card of `R`. -/
def painted (R : Set (Set P)) (x : P) : Set P := {y | y = x ∨ Apart R x y}

section
variable {L S : Set (Set P)} {n : ℕ} {a b l m : Set P} {x y : P}

theorem Deck.finite (h : Deck L n) : Finite P := h.2.1

theorem Deck.line (h : Deck L n) (xy : x ≠ y) : ∃ l ∈ L, x ∈ l ∧ y ∈ l := by
  obtain ⟨l, h1, h2⟩ := (h.1.join x y xy).exists
  exact ⟨l.1, l.2, h1, h2⟩

theorem Deck.one_line (h : Deck L n) (xy : x ≠ y) (hl : l ∈ L) (hm : m ∈ L) (xl : x ∈ l)
    (yl : y ∈ l) (xm : x ∈ m) (ym : y ∈ m) : l = m :=
  congrArg Subtype.val ((h.1.join x y xy).unique (y₁ := ⟨l, hl⟩) (y₂ := ⟨m, hm⟩) ⟨xl, yl⟩ ⟨xm, ym⟩)

theorem Deck.point (h : Deck L n) (ha : a ∈ L) (hb : b ∈ L) (ab : a ≠ b) : ∃ q, a ∩ b = {q} := by
  obtain ⟨q, hq, u⟩ := h.1.meet ⟨a, ha⟩ ⟨b, hb⟩ (fun e => ab (congrArg Subtype.val e))
  refine ⟨q, Set.ext fun x => ⟨fun k => u x k, ?_⟩⟩
  rintro rfl
  exact hq

theorem Deck.card_line (h : Deck L n) (hl : l ∈ L) : l.ncard = n + 1 := h.2.2 ⟨l, hl⟩

theorem Deck.card_lines (h : Deck L n) : L.ncard = n ^ 2 + n + 1 := h.counts.2.2.2

theorem Deck.card_points (h : Deck L n) : Nat.card P = n ^ 2 + n + 1 := h.counts.2.2.1

/-- In the full deck every picture occurs `n + 1` times. -/
theorem Deck.occ_full (h : Deck L n) (p : P) : occ L p = n + 1 := by
  rw [← h.counts.2.1 p]
  exact Nat.card_congr ⟨fun l => ⟨⟨l.1, l.2.1⟩, l.2.2⟩, fun l => ⟨l.1.1, l.1.2, l.2⟩,
    fun _ => rfl, fun _ => rfl⟩

/-- The remaining and the lost cards with `p` are together all cards with `p`. -/
theorem Deck.occ_add (h : Deck L n) (hS : S ⊆ L) (p : P) : occ (L \ S) p + occ S p = n + 1 := by
  have := h.finite
  rw [← h.occ_full p, occ, occ, occ, ← Set.ncard_union_eq _ (Set.toFinite _) (Set.toFinite _)]
  · congr 1
    ext r
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_sdiff]
    constructor
    · rintro (k | k)
      exacts [⟨k.1.1, k.2⟩, ⟨hS k.1, k.2⟩]
    · intro k
      by_cases s : r ∈ S
      exacts [Or.inr ⟨s, k.2⟩, Or.inl ⟨⟨k.1, s⟩, k.2⟩]
  · exact Set.disjoint_left.2 fun r k k' => k.1.2 k'.1

/-- Two pictures are never seen together exactly if their card is lost. -/
theorem Deck.apart_iff (h : Deck L n) (xy : x ≠ y) (hl : l ∈ L) (xl : x ∈ l) (yl : y ∈ l) :
    Apart (L \ S) x y ↔ l ∈ S := by
  constructor
  · intro k
    by_contra s
    exact k ⟨l, ⟨hl, s⟩, xl, yl⟩
  · rintro s ⟨r, hr, xr, yr⟩
    exact hr.2 (h.one_line xy hr.1 hl xr yr xl yl ▸ s)

/-- A picture that is missing once was on exactly one lost card. -/
theorem Deck.once_iff (h : Deck L n) (hS : S ⊆ L) (x : P) :
    occ (L \ S) x = n ↔ ∃! l, l ∈ S ∧ x ∈ l := by
  have e := h.occ_add hS x
  have : occ (L \ S) x = n ↔ occ S x = 1 := by omega
  rw [this, occ, Set.ncard_eq_one]
  constructor
  · rintro ⟨l, hl⟩
    exact ⟨l, (Set.ext_iff.1 hl l).2 rfl, fun m hm => (Set.ext_iff.1 hl m).1 hm⟩
  · rintro ⟨l, hl, u⟩
    exact ⟨l, Set.ext fun m => ⟨fun hm => u m hm, by rintro rfl; exact hl⟩⟩

/-- Such a picture gives the lost card on which it was. -/
theorem Deck.painted_eq (h : Deck L n) (hS : S ⊆ L) (hl : l ∈ S) (xl : x ∈ l)
    (hx : occ (L \ S) x = n) : painted (L \ S) x = l := by
  ext y
  constructor
  · rintro (rfl | k)
    · exact xl
    · by_cases e : x = y
      · exact e ▸ xl
      · obtain ⟨m, hm, xm, ym⟩ := h.line e
        have s := (h.apart_iff e hm xm ym).1 k
        exact ((h.once_iff hS x).1 hx).unique ⟨s, xm⟩ ⟨hl, xl⟩ ▸ ym
  · intro yl
    by_cases e : y = x
    · exact Or.inl e
    · exact Or.inr ((h.apart_iff (Ne.symm e) (hS hl) xl yl).2 hl)

/-- If at most `n + 1` cards are lost, each of them has a picture that is on no other lost card: the
other lost cards share only one picture each with it. -/
theorem Deck.own_picture (h : Deck L n) (hS : S ⊆ L) (c : S.ncard ≤ n + 1) (hl : l ∈ S) :
    ∃ x ∈ l, ∀ m ∈ S, x ∈ m → m = l := by
  have := h.finite
  by_contra! k
  choose! f hf using k
  have le : l.ncard ≤ (S \ {l}).ncard := by
    refine Set.ncard_le_ncard_of_injOn f (fun x hx => ⟨(hf x hx).1, (hf x hx).2.2⟩) ?_
      (Set.toFinite _)
    intro x hx y hy e
    by_contra xy
    have hy' := (hf y hy).2.1
    rw [← e] at hy'
    exact (hf x hx).2.2 (h.one_line xy (hS (hf x hx).1) (hS hl) (hf x hx).2.1 hy' hx hy)
  rw [h.card_line (hS hl), Set.ncard_sdiff_singleton_of_mem hl] at le
  omega

theorem Deck.own_occ (h : Deck L n) (hS : S ⊆ L) (hl : l ∈ S) (xl : x ∈ l)
    (u : ∀ m ∈ S, x ∈ m → m = l) : occ (L \ S) x = n :=
  (h.once_iff hS x).2 ⟨l, ⟨hl, xl⟩, fun m hm => u m hm.1 hm.2⟩

/-- The lost cards, written with the remaining cards only. -/
theorem Deck.recover (h : Deck L n) (hS : S ⊆ L) (c : S.ncard ≤ n + 1) :
    S = {l | ∃ x, occ (L \ S) x = n ∧ l = painted (L \ S) x} := by
  ext l
  constructor
  · intro hl
    obtain ⟨x, xl, u⟩ := h.own_picture hS c hl
    have o := h.own_occ hS hl xl u
    exact ⟨x, o, (h.painted_eq hS hl xl o).symm⟩
  · rintro ⟨x, o, rfl⟩
    obtain ⟨m, ⟨hm, xm⟩, -⟩ := (h.once_iff hS x).1 o
    rwa [h.painted_eq hS hm xm o]

/-- Two decks with the same pictures have the same order. -/
theorem Deck.order_eq {L' : Set (Set P)} {n' : ℕ} (h : Deck L n) (h' : Deck L' n') : n = n' := by
  have e := h.card_points.symm.trans h'.card_points
  rcases lt_trichotomy n n' with k | k | k
  · nlinarith
  · exact k
  · nlinarith

open Classical in
theorem occ_pair (ab : a ≠ b) (p : P) :
    occ {a, b} p = (if p ∈ a then 1 else 0) + if p ∈ b then 1 else 0 := by
  have key : ∀ T : Set (Set P), {r ∈ ({a, b} : Set (Set P)) | p ∈ r} = T → occ {a, b} p = T.ncard :=
    fun T e => by rw [occ, e]
  by_cases ha : p ∈ a <;> by_cases hb : p ∈ b
  · rw [key {a, b} (by ext r; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff,
      Set.mem_singleton_iff]; grind), Set.ncard_pair ab]
    simp [ha, hb]
  · rw [key {a} (by ext r; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff,
      Set.mem_singleton_iff]; grind), Set.ncard_singleton]
    simp [ha, hb]
  · rw [key {b} (by ext r; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff,
      Set.mem_singleton_iff]; grind), Set.ncard_singleton]
    simp [ha, hb]
  · rw [key ∅ (by ext r; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff,
      Set.mem_singleton_iff, Set.mem_empty_iff_false]; grind), Set.ncard_empty]
    simp [ha, hb]

/-- The first two parts of the problem, for two lost cards `a` and `b`. -/
theorem Deck.two_lost (h : Deck L n) (ha : a ∈ L) (hb : b ∈ L) (ab : a ≠ b) : ∃ q,
    a ∩ b = {q} ∧ {p | occ (L \ {a, b}) p = n - 1} = {q} ∧
    {p | occ (L \ {a, b}) p = n} = (a \ {q}) ∪ (b \ {q}) ∧ Disjoint (a \ {q}) (b \ {q}) ∧
    (a \ {q}).ncard = n ∧ (b \ {q}).ncard = n ∧ {p | occ (L \ {a, b}) p = n}.ncard = 2 * n ∧
    {p | occ (L \ {a, b}) p = n + 1} = (a ∪ b)ᶜ ∧
    {p | occ (L \ {a, b}) p = n + 1}.ncard = n ^ 2 - n := by
  classical
  have := h.finite
  have n2 := h.counts.1
  obtain ⟨q, hq⟩ := h.point ha hb ab
  have mem : ∀ x, x ∈ a ∧ x ∈ b ↔ x = q := fun x => Set.ext_iff.1 hq x
  have S : ({a, b} : Set (Set P)) ⊆ L := by rintro _ (rfl | rfl); exacts [ha, hb]
  have o : ∀ p, occ (L \ {a, b}) p +
      ((if p ∈ a then 1 else 0) + if p ∈ b then 1 else 0) = n + 1 := fun p => by
    rw [← occ_pair ab]; exact h.occ_add S p
  have qa := ((mem q).2 rfl).1
  have qb := ((mem q).2 rfl).2
  have e1 : {p | occ (L \ {a, b}) p = n - 1} = {q} := by
    ext p
    have := o p
    rw [Set.mem_ofPred_eq, Set.mem_singleton_iff, ← mem]
    by_cases x : p ∈ a <;> by_cases y : p ∈ b <;> simp only [x, y, ite_true, ite_false] at this <;>
      simp only [x, y, and_true, and_false, iff_true, iff_false] <;> omega
  have e2 : {p | occ (L \ {a, b}) p = n} = (a \ {q}) ∪ (b \ {q}) := by
    ext p
    have := o p
    have k := mem p
    rw [Set.mem_ofPred_eq, Set.mem_union, Set.mem_sdiff, Set.mem_sdiff, Set.mem_singleton_iff, ← k]
    by_cases x : p ∈ a <;> by_cases y : p ∈ b <;> simp only [x, y, ite_true, ite_false] at this <;>
      simp [x, y] <;> omega
  have e3 : {p | occ (L \ {a, b}) p = n + 1} = (a ∪ b)ᶜ := by
    ext p
    have := o p
    rw [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_union]
    by_cases x : p ∈ a <;> by_cases y : p ∈ b <;> simp only [x, y, ite_true, ite_false] at this <;>
      simp [x, y] <;> omega
  have dis : Disjoint (a \ {q}) (b \ {q}) :=
    Set.disjoint_left.2 fun x hx hy => hx.2 ((mem x).1 ⟨hx.1, hy.1⟩)
  have ca : (a \ {q}).ncard = n := by
    rw [Set.ncard_sdiff_singleton_of_mem qa, h.card_line ha, Nat.add_sub_cancel]
  have cb : (b \ {q}).ncard = n := by
    rw [Set.ncard_sdiff_singleton_of_mem qb, h.card_line hb, Nat.add_sub_cancel]
  refine ⟨q, hq, e1, e2, dis, ca, cb, ?_, e3, ?_⟩
  · rw [e2, Set.ncard_union_eq dis (Set.toFinite _) (Set.toFinite _), ca, cb, two_mul]
  · have c1 := Set.ncard_union_add_ncard_inter a b (Set.toFinite _) (Set.toFinite _)
    rw [hq, Set.ncard_singleton, h.card_line ha, h.card_line hb] at c1
    have c2 := Set.ncard_add_ncard_compl (a ∪ b) (Set.toFinite _) (Set.toFinite _)
    rw [h.card_points] at c2
    rw [e3]
    have : n ≤ n ^ 2 := by nlinarith
    omega

end

/-- The claim `m6`. -/
theorem certificate (P : Type*) (L : Set (Set P)) (n : ℕ) (h : Deck L n) :
    -- the numbers of the plane; for `n = 7` there are `57` cards with `8` pictures
    (L.ncard = n ^ 2 + n + 1 ∧ (∀ l ∈ L, l.ncard = n + 1) ∧
      (n = 7 → L.ncard = 57 ∧ ∀ l ∈ L, l.ncard = 8)) ∧
    -- how often a picture occurs on the cards that remain
    (∀ S ⊆ L, ∀ p, occ (L \ S) p = n + 1 - occ S p ∧ occ S p ≤ n + 1) ∧
    -- two lost cards `a` and `b`: the picture `q` on both occurs `n - 1` times, `2 n` pictures occur
    -- `n` times and `n ^ 2 - n` pictures occur `n + 1` times
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → ∃ q, a ∩ b = {q} ∧
      {p | occ (L \ {a, b}) p = n - 1} = {q} ∧
      {p | occ (L \ {a, b}) p = n}.ncard = 2 * n ∧
      {p | occ (L \ {a, b}) p = n + 1}.ncard = n ^ 2 - n ∧
      (n = 7 → (L \ {a, b}).ncard = 55 ∧ {p | occ (L \ {a, b}) p = 6} = {q} ∧
        {p | occ (L \ {a, b}) p = 7}.ncard = 14 ∧ {p | occ (L \ {a, b}) p = 8}.ncard = 42) ∧
      -- the pictures that occur `n` times are two sets of `n`, and with `q` these are `a` and `b`
      {p | occ (L \ {a, b}) p = n} = (a \ {q}) ∪ (b \ {q}) ∧ Disjoint (a \ {q}) (b \ {q}) ∧
      (a \ {q}).ncard = n ∧ (b \ {q}).ncard = n ∧
      -- two of them belong together exactly if one never sees them together
      (∀ x y, occ (L \ {a, b}) x = n → occ (L \ {a, b}) y = n → x ≠ y →
        (Apart (L \ {a, b}) x y ↔ (x ∈ a ∧ y ∈ a) ∨ (x ∈ b ∧ y ∈ b))) ∧
      -- so each of them gives its lost card
      ∀ x, occ (L \ {a, b}) x = n →
        let card := insert q {y | occ (L \ {a, b}) y = n ∧ (y = x ∨ Apart (L \ {a, b}) x y)}
        (x ∈ a → card = a) ∧ (x ∈ b → card = b)) ∧
    -- two pictures have exactly one card, and one never sees them together iff this card is lost
    (∀ S ⊆ L, ∀ x y, x ≠ y → (∃! l, l ∈ L ∧ x ∈ l ∧ y ∈ l) ∧
      ∀ l ∈ L, x ∈ l → y ∈ l → (Apart (L \ S) x y ↔ l ∈ S)) ∧
    -- a picture occurs `n` times iff it was on exactly one lost card, and then this card consists of
    -- the picture and of all pictures that one never sees together with it
    (∀ S ⊆ L, ∀ x, (occ (L \ S) x = n ↔ ∃! l, l ∈ S ∧ x ∈ l) ∧
      ∀ l ∈ S, x ∈ l → occ (L \ S) x = n → {y | y = x ∨ Apart (L \ S) x y} = l) ∧
    -- if at most `n + 1` cards are lost, each has a picture that is on no other lost card, and one
    -- gets all lost cards, and only these, from the cards that remain
    (∀ S ⊆ L, S.ncard ≤ n + 1 → (∀ l ∈ S, ∃ x ∈ l, ∀ m ∈ S, x ∈ m → m = l) ∧
      S = {l | ∃ x, occ (L \ S) x = n ∧ l = {y | y = x ∨ Apart (L \ S) x y}}) ∧
    -- so two decks with the same pictures are equal if the same cards remain
    (∀ (L' : Set (Set P)) (n' : ℕ), Deck L' n' → ∀ S ⊆ L, ∀ S' ⊆ L', S.ncard ≤ n + 1 →
      S'.ncard ≤ n' + 1 → L \ S = L' \ S' → S = S' ∧ L = L') ∧
    -- if at most `n + 1` cards are lost, a picture is on no remaining card exactly if the lost cards
    -- are the `n + 1` cards with this picture; so this cannot happen if at most `n` cards are lost
    (∀ S ⊆ L, S.ncard ≤ n + 1 → ∀ x, (∀ r ∈ L \ S, x ∉ r) ↔ S = {l ∈ L | x ∈ l}) ∧
    (∀ x, {l ∈ L | x ∈ l}.ncard = n + 1) ∧
    ∀ S ⊆ L, S.ncard ≤ n → ∀ x, ∃ r ∈ L \ S, x ∈ r := by
  have fin := h.finite
  have gone : ∀ S ⊆ L, S.ncard ≤ n + 1 → ∀ x, (∀ r ∈ L \ S, x ∉ r) ↔ S = {l ∈ L | x ∈ l} := by
    intro S hS c x
    constructor
    · intro k
      have sub : {l ∈ L | x ∈ l} ⊆ S := fun l hl => by
        by_contra s
        exact k l ⟨hl.1, s⟩ hl.2
      exact (Set.eq_of_subset_of_ncard_le sub (c.trans (h.occ_full x).ge) (Set.toFinite _)).symm
    · rintro e r hr xr
      exact hr.2 (e ▸ ⟨hr.1, xr⟩)
  refine ⟨⟨h.card_lines, fun l => h.card_line, ?_⟩, fun S hS p => ?_, fun a ha b hb ab => ?_,
    fun S hS x y xy => ?_, fun S hS x => ⟨h.once_iff hS x, fun l hl xl => h.painted_eq hS hl xl⟩,
    fun S hS c => ⟨fun l => h.own_picture hS c, h.recover hS c⟩, fun L' n' h' S hS S' hS' c c' e => ?_,
    gone, h.occ_full, fun S hS c x => ?_⟩
  · rintro rfl
    exact ⟨h.card_lines, fun l => h.card_line⟩
  · have := h.occ_add hS p
    omega
  · obtain ⟨q, hq, e1, e2, dis, ca, cb, c2, -, c3⟩ := h.two_lost ha hb ab
    have mem : ∀ x, x ∈ a ∧ x ∈ b ↔ x = q := fun x => Set.ext_iff.1 hq x
    have hS : ({a, b} : Set (Set P)) ⊆ L := by rintro _ (rfl | rfl); exacts [ha, hb]
    have on : ∀ x, occ (L \ {a, b}) x = n → (x ∈ a ∨ x ∈ b) ∧ x ≠ q := fun x hx => by
      have k : x ∈ (a \ {q}) ∪ (b \ {q}) := e2 ▸ hx
      rcases k with k | k
      exacts [⟨Or.inl k.1, k.2⟩, ⟨Or.inr k.1, k.2⟩]
    refine ⟨q, hq, e1, c2, c3, ?_, e2, dis, ca, cb, fun x y hx hy xy => ?_, fun x hx => ?_⟩
    · rintro rfl
      refine ⟨?_, e1, c2, c3⟩
      rw [Set.ncard_sdiff hS (Set.toFinite _), h.card_lines, Set.ncard_pair ab]
      norm_num
    · constructor
      · intro k
        obtain ⟨l, hl, xl, yl⟩ := h.line xy
        rcases (h.apart_iff xy hl xl yl).1 k with rfl | rfl
        exacts [Or.inl ⟨xl, yl⟩, Or.inr ⟨xl, yl⟩]
      · rintro (⟨k, k'⟩ | ⟨k, k'⟩)
        · exact (h.apart_iff xy ha k k').2 (Or.inl rfl)
        · exact (h.apart_iff xy hb k k').2 (Or.inr rfl)
    · have go : ∀ l ∈ ({a, b} : Set (Set P)), q ∈ l →
          (∀ y ∈ l, y ≠ q → occ (L \ {a, b}) y = n) → x ∈ l →
          insert q {y | occ (L \ {a, b}) y = n ∧ (y = x ∨ Apart (L \ {a, b}) x y)} = l := by
        intro l hl ql all xl
        have e := h.painted_eq hS hl xl hx
        ext y
        constructor
        · rintro (rfl | k)
          exacts [ql, e ▸ k.2]
        · intro yl
          by_cases yq : y = q
          · exact Or.inl yq
          · exact Or.inr ⟨all y yl yq, (Set.ext_iff.1 e y).2 yl⟩
      have qq := (mem q).2 rfl
      exact ⟨go a (Or.inl rfl) qq.1 fun y ya yq => (Set.ext_iff.1 e2 y).2 (Or.inl ⟨ya, yq⟩),
        go b (Or.inr rfl) qq.2 fun y yb yq => (Set.ext_iff.1 e2 y).2 (Or.inr ⟨yb, yq⟩)⟩
  · obtain ⟨l, hl, xl, yl⟩ := h.line xy
    exact ⟨⟨l, ⟨hl, xl, yl⟩, fun m hm => h.one_line xy hm.1 hl hm.2.1 hm.2.2 xl yl⟩,
      fun m hm => h.apart_iff xy hm⟩
  · obtain rfl := h.order_eq h'
    have s : S = S' := by rw [h.recover hS c, h'.recover hS' c', e]
    subst s
    exact ⟨rfl, by rw [← Set.sdiff_union_of_subset hS, e, Set.sdiff_union_of_subset hS']⟩
  · by_contra! k
    have := (gone S hS (by omega) x).1 k
    have o : {l ∈ L | x ∈ l}.ncard = n + 1 := h.occ_full x
    rw [← this] at o
    omega

end Arche.Developments.OnePicture.Claim6
