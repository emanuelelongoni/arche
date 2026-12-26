import Arche.Lessons.GeneralMatchings.Berge
import Mathlib.Tactic

/-!
The game with a coin on the vertices of a finite graph.

A position of the game is the way of the coin so far, written as a list with the present place of
the coin first. The empty list is the beginning, when no coin lies on the graph.
-/

namespace Arche.Lessons.Next.N7Pairs.Coin
open SimpleGraph Arche.Lessons.GeneralMatchings.Shared Arche.Lessons.GeneralMatchings.Berge

variable {V : Type*} {G M : SimpleGraph V} {l : List V} {v w x : V}

/-! ### The game -/

/-- The allowed moves. The first one puts the coin on any vertex. Every other one takes it along an
edge to a vertex where it has not been before. -/
def IsMove (G : SimpleGraph V) : List V → V → Prop
  | [], _ => True
  | v :: l, w => G.Adj v w ∧ w ∉ v :: l

/-- The positions that can be reached from the beginning by allowed moves. -/
inductive Play (G : SimpleGraph V) : List V → Prop
  | start : Play G []
  | move {l : List V} {w : V} : Play G l → IsMove G l w → Play G (w :: l)

/-- The player whose turn it is can always win: there is a move after which the other player cannot
move, or after each of whose replies the player can always win again. Who cannot move loses. As the
definition is inductive, the win comes after finitely many moves. -/
inductive CanWin (G : SimpleGraph V) : List V → Prop
  | intro {l : List V} (w : V) : IsMove G l w → (∀ u, IsMove G (w :: l) u → CanWin G (u :: w :: l)) →
      CanWin G l

/-- The player whose turn it is not can always win. -/
def OtherCanWin (G : SimpleGraph V) (l : List V) : Prop := ∀ u, IsMove G l u → CanWin G (u :: l)

/-- The two players cannot both have a way to win. -/
lemma not_both (h : CanWin G l) : ¬ OtherCanWin G l := by
  induction h with
  | intro w hw _ ih =>
    intro h'
    obtain ⟨u, hu, h2⟩ := h' w hw
    exact ih u hu h2

/-- Each vertex is visited at most once. -/
lemma Play.nodup (h : Play G l) : l.Nodup := by
  induction h with
  | start => exact List.nodup_nil
  | @move l w _ hw ih =>
    refine List.nodup_cons.2 ⟨?_, ih⟩
    cases l with
    | nil => simp
    | cons v l => exact hw.2

/-- So the game ends. -/
lemma Play.length_le [Finite V] (h : Play G l) : l.length ≤ Nat.card V := by
  classical
  have := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card]
  exact h.nodup.length_le_card

/-- Since the game ends, a player wins who always has a move. Here `I` describes the positions in
which it is this player's turn, and `s` is the strategy. -/
lemma canWin_of [Finite V] (I : List V → Prop) (s : List V → V)
    (h1 : ∀ l, Play G l → I l → IsMove G l (s l))
    (h2 : ∀ l, Play G l → I l → ∀ u, IsMove G (s l :: l) u → I (u :: s l :: l))
    (hl : Play G l) (hI : I l) : CanWin G l := by
  induction hn : Nat.card V + 1 - l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    have a := h1 l hl hI
    refine .intro (s l) a fun u hu => ?_
    have hp := (hl.move a).move hu
    have := hp.length_le
    simp only [List.length_cons] at this
    exact ih _ (by simp only [List.length_cons]; omega) hp (h2 l hl hI u hu) rfl

/-! ### Moving to the partner -/

open Classical in
/-- The strategy: go to the partner in `M` of the vertex on which the coin lies. -/
noncomputable def toPartner (M : SimpleGraph V) (d : V) : List V → V
  | [] => d
  | v :: _ => if h : Covers M v then h.choose else d

lemma toPartner_adj {d : V} (h : Covers M v) : M.Adj v (toPartner M d (v :: l)) := by
  simp only [toPartner, dite_eq_left h]; exact h.choose_spec

/-- Step 1 of `comb.pairs.coin-game.proof`. When the second player has to move, the vertices
visited before the present one are the ends of some edges of `M`. -/
lemma second [Finite V] (hM : IsPerfect G M) : OtherCanWin G [] := by
  intro v hv
  refine canWin_of (I := fun l => ∃ x l', l = x :: l' ∧ ∀ y ∈ l', ∀ z, M.Adj y z → z ∈ l')
    (toPartner M v) ?_ ?_ (Play.start.move hv) ⟨v, [], rfl, by simp⟩
  · rintro _ hl ⟨x, l', rfl, h⟩
    have a := toPartner_adj (d := v) (l := l') (hM.2 x)
    refine ⟨hM.1.le a, fun hm => ?_⟩
    rcases List.mem_cons.1 hm with e | hm
    · exact a.ne e.symm
    -- If the partner of `x` had been visited, then `x` would have been visited.
    · exact (List.nodup_cons.1 hl.nodup).1 (h _ hm _ a.symm)
  · rintro _ hl ⟨x, l', rfl, h⟩ u -
    have a := toPartner_adj (d := v) (l := l') (hM.2 x)
    refine ⟨u, _, rfl, fun y hy z hz => ?_⟩
    simp only [List.mem_cons] at hy ⊢
    rcases hy with rfl | rfl | hy
    · exact .inr (.inl (hM.1.unique hz a.symm))
    · exact .inl (hM.1.unique hz a)
    · exact .inr (.inr (h y hy z hz))

/-- Seen from the present place of the coin backwards, exactly every second edge of the way belongs
to `M`, beginning with the second one. -/
def Alternates (M : SimpleGraph V) : List V → Prop
  | a :: b :: c :: l => ¬ M.Adj a b ∧ M.Adj b c ∧ Alternates M (c :: l)
  | [a, b] => ¬ M.Adj a b
  | _ => True

/-- After a move to the partner and any reply the way alternates again. -/
lemma Alternates.reply (hM : IsMatching G M) (h : Alternates M (x :: l)) (a : M.Adj x w)
    (hv : v ∉ x :: l) : Alternates M (v :: w :: x :: l) :=
  ⟨fun e => hv (List.mem_cons.2 (.inl (hM.unique e.symm a.symm))), a.symm, h⟩

lemma alternates_edge {d : V} : ∀ {l : List V}, Alternates M l → ∀ i, i + 1 < l.length →
    (M.Adj (l.getD i d) (l.getD (i + 1) d) ↔ Odd i)
  | [], _, i, hi => by simp at hi
  | [a], _, i, hi => by simp at hi
  | [a, b], h, i, hi => by
    obtain rfl : i = 0 := by simpa using hi
    simpa [Alternates] using h
  | a :: b :: c :: l, h, 0, _ => by simpa using h.1
  | a :: b :: c :: l, h, 1, _ => by simpa using h.2.1
  | a :: b :: c :: l, h, i + 2, hi => by
    have := alternates_edge (d := d) h.2.2 i (by simpa using hi)
    simpa [Nat.odd_add] using this

lemma Play.step {d : V} (h : Play G l) : ∀ i, i + 1 < l.length →
    G.Adj (l.getD i d) (l.getD (i + 1) d) := by
  induction h with
  | start => intro i hi; simp at hi
  | @move l w _ hw ih =>
    intro i hi
    cases l with
    | nil => simp at hi
    | cons v l =>
      cases i with
      | zero => simpa using hw.1.symm
      | succ i => simpa using ih i (by simpa using hi)

/-- If the way alternates and begins and ends in vertices that `M` misses, it is an augmenting path
for `M`. -/
lemma augmenting {d : V} (hp : Play G l) (h : Alternates M l) (h2 : 2 ≤ l.length)
    (h0 : ¬ Covers M (l.getD 0 d)) (h1 : ¬ Covers M (l.getD (l.length - 1) d)) :
    IsAugmenting G M (l.length - 1) fun i => l.getD i d where
  pos := by omega
  inj i hi j hj e := by
    have hi' : i < l.length := by omega
    have hj' : j < l.length := by omega
    simp only [List.getD, List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hj',
      Option.getD_some] at e
    exact (hp.nodup.getElem_inj_iff).1 e
  step i hi := hp.step i (by omega)
  first := h0
  last := h1
  second i hi := alternates_edge h i (by omega)

/-- Step 2 of `comb.pairs.coin-game.proof`, and Step 3 of `x.comb.pairs.fixed-start.solution`. If a
maximum matching misses `v`, then the player who put the coin on `v` can always win. -/
lemma from_missed [Finite V] (hM : IsMaximum G M) (hv : ¬ Covers M v) : OtherCanWin G [v] := by
  intro u hu
  have hB := (berge hM.1).1 hM
  let I : List V → Prop := fun l => Alternates M l ∧ 2 ≤ l.length ∧ l.getD (l.length - 1) v = v ∧
    ∃ x l', l = x :: l' ∧ ∀ y ∈ l', ∀ z, M.Adj y z → z ∈ l'
  -- The place of the coin has a partner.
  have cov : ∀ x l', Play G (x :: l') → I (x :: l') → Covers M x := by
    intro x l' hp hI
    by_contra h
    exact hB ⟨_, _, augmenting (d := v) hp hI.1 hI.2.1 (by simpa using h) (by rw [hI.2.2.1]; exact hv)⟩
  refine canWin_of I (toPartner M v) ?_ ?_ ((Play.start.move trivial).move hu)
    ⟨fun e => hv ⟨_, e.symm⟩, by simp, by simp, u, [v], rfl, ?_⟩
  · rintro _ hl hI
    obtain ⟨x, l', rfl, h⟩ := hI.2.2.2
    have a := toPartner_adj (d := v) (l := l') (cov x l' hl hI)
    refine ⟨hM.1.le a, fun hm => ?_⟩
    rcases List.mem_cons.1 hm with e | hm
    · exact a.ne e.symm
    · exact (List.nodup_cons.1 hl.nodup).1 (h _ hm _ a.symm)
  · rintro _ hl hI u hu
    obtain ⟨x, l', rfl, h⟩ := hI.2.2.2
    have a := toPartner_adj (d := v) (l := l') (cov x l' hl hI)
    refine ⟨hI.1.reply hM.1 a fun hm => hu.2 (List.mem_cons_of_mem _ hm), by simp, ?_, u, _, rfl,
      fun y hy z hz => ?_⟩
    · have := hI.2.2.1; simpa using this
    · simp only [List.mem_cons] at hy ⊢
      rcases hy with rfl | rfl | hy
      · exact .inr (.inl (hM.1.unique hz a.symm))
      · exact .inl (hM.1.unique hz a)
      · exact .inr (.inr (h y hy z hz))
  · intro y hy z hz
    obtain rfl := List.mem_singleton.1 hy
    exact (hv ⟨z, hz⟩).elim

/-- **`comb.pairs.coin-game.proof`**. The game ends after at most as many moves as there are
vertices. With a perfect matching the second player can always win, and without one the first. -/
theorem coinGame [Finite V] (G : SimpleGraph V) :
    (∀ l, Play G l → l.length ≤ Nat.card V) ∧
    ((∃ M, IsPerfect G M) → OtherCanWin G []) ∧
    ((¬ ∃ M, IsPerfect G M) → CanWin G []) := by
  refine ⟨fun l h => h.length_le, fun ⟨M, hM⟩ => second hM, fun h => ?_⟩
  obtain ⟨M, hM, -⟩ := exists_maximum G
  obtain ⟨v, hv⟩ : ∃ v, ¬ Covers M v := by
    by_contra! hc
    exact h ⟨M, hM.1, hc⟩
  exact .intro v trivial (from_missed hM hv)

/-! ### The knight -/

/-- The distance of two rows or of two columns. -/
def far {n : ℕ} (i j : Fin n) : ℕ := ((i : ℤ) - j).natAbs

/-- The moves of a knight on the board with `8 × 8` squares. -/
def knight : SimpleGraph (Fin 8 × Fin 8) where
  Adj p q := (far p.1 q.1 = 2 ∧ far p.2 q.2 = 1) ∨ (far p.1 q.1 = 1 ∧ far p.2 q.2 = 2)
  symm := ⟨fun p q h => by unfold far at *; omega⟩
  loopless := ⟨fun p h => by unfold far at *; omega⟩

/-- The square with the numbers `(i, j)` in the rectangle `(a, b)`, one of eight. -/
def square (r : Fin 4 × Fin 2) (s : Fin 2 × Fin 4) : Fin 8 × Fin 8 :=
  (⟨2 * r.1 + s.1, by omega⟩, ⟨4 * r.2 + s.2, by omega⟩)

/-- `(0, j)` and `(1, j + 2)` for `j = 0, 1`, and `(0, j)` and `(1, j - 2)` for `j = 2, 3`. -/
def jump (s : Fin 2 × Fin 4) : Fin 2 × Fin 4 := (s.1 + 1, s.2 + 2)

lemma square_bijective : Function.Bijective fun p : (Fin 4 × Fin 2) × (Fin 2 × Fin 4) =>
    square p.1 p.2 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨a, b⟩, ⟨i, j⟩⟩ ⟨⟨a', b'⟩, ⟨i', j'⟩⟩ h
    simp only [square, Prod.mk.injEq, Fin.ext_iff] at h ⊢
    omega
  · rintro ⟨x, y⟩
    refine ⟨((⟨x / 2, by omega⟩, ⟨y / 4, by omega⟩), (⟨x % 2, by omega⟩, ⟨y % 4, by omega⟩)), ?_⟩
    simp only [square, Prod.mk.injEq, Fin.ext_iff]
    omega

lemma jump_knight (r : Fin 4 × Fin 2) (s : Fin 2 × Fin 4) :
    knight.Adj (square r s) (square r (jump s)) := by
  have : ∀ s : Fin 2 × Fin 4, far s.1 (jump s).1 = 1 ∧ far s.2 (jump s).2 = 2 := by decide
  have := this s
  refine .inr ?_
  simp only [square, far] at this ⊢
  omega

/-- The pairs of the eight rectangles are a perfect matching. -/
lemma knight_perfect : ∃ M, IsPerfect knight M := by
  have jj : ∀ s, jump (jump s) = s := by decide
  let M : SimpleGraph (Fin 8 × Fin 8) :=
    { Adj := fun p q => ∃ r s, p = square r s ∧ q = square r (jump s)
      symm := ⟨by rintro _ _ ⟨r, s, rfl, rfl⟩; exact ⟨r, jump s, rfl, by rw [jj]⟩⟩
      loopless := ⟨by rintro _ ⟨r, s, h, h'⟩; exact (jump_knight r s).ne (h.symm.trans h')⟩ }
  refine ⟨M, ⟨?_, ?_⟩, fun p => ?_⟩
  · rintro _ _ ⟨r, s, rfl, rfl⟩; exact jump_knight r s
  · rintro _ _ _ ⟨r, s, rfl, rfl⟩ ⟨r', s', h, rfl⟩
    have := @square_bijective.1 (r, s) (r', s') h
    cases this; rfl
  · obtain ⟨⟨r, s⟩, rfl⟩ := square_bijective.2 p
    exact ⟨_, r, s, rfl, rfl⟩

/-! ### A prescribed start -/

/-- The exchange in Step 2 of `x.comb.pairs.fixed-start.solution`. The way has an odd number of
vertices and alternates. If `M` misses the last vertex `v k`, the edges `v 0 v 1`, `v 2 v 3`, … are
replaced by `v 1 v 2`, `v 3 v 4`, …, one after the other from the end. The new matching misses the
start and has as many edges. -/
lemma exchange [Finite V] {d : V} : ∀ (l : List V) (M : SimpleGraph V), IsMatching G M →
    Play G l → Alternates M l → Odd l.length → ¬ Covers M (l.getD 0 d) →
    ∃ N, IsMatching G N ∧ size N = size M ∧ ¬ Covers N (l.getD (l.length - 1) d)
  | [], _, _, _, _, ho, _ => by simp at ho
  | [a], M, hM, _, _, _, h0 => ⟨M, hM, rfl, by simpa using h0⟩
  | [a, b], _, _, _, _, ho, _ => by simp [Nat.odd_iff] at ho
  | a :: b :: c :: l, M, hM, hp, ha, ho, h0 => by
    replace h0 : ¬ Covers M a := by simpa using h0
    obtain ⟨-, hbc, hal⟩ := ha
    have hn := hp.nodup
    have hab : G.Adj b a := by cases hp with | move _ h => exact h.1
    have hp' : Play G (c :: l) := by
      cases hp with | move h _ => cases h with | move h _ => exact h
    simp only [List.nodup_cons, List.mem_cons, not_or] at hn
    obtain ⟨⟨nab, nac, nal⟩, ⟨nbc, nbl⟩, -⟩ := hn
    have hD := drop_matching (x := b) (y := c) hM
    have cb : ¬ Covers (drop M b c) b := fun h => ((drop_covers hM hbc).1 h).2.1 rfl
    have ca : ¬ Covers (drop M b c) a := fun h => h0 ((drop_covers hM hbc).1 h).1
    have cc : ¬ Covers (drop M b c) c := fun h => ((drop_covers hM hbc).1 h).2.2 rfl
    obtain ⟨hN, hc⟩ := add_edge hD hab cb ca
    have hs := size_add_edge hD hab cb ca
    have hs' := drop_size hM hbc
    -- The rest of the way is not touched, except that `c` is missed now.
    have same : ∀ l' : List V, a ∉ l' → b ∉ l' → c ∉ l' → ∀ x ∈ l', ∀ y,
        (drop M b c ⊔ edge b a).Adj x y ↔ M.Adj x y := by
      intro l' h1 h2 h3 x hx y
      rw [sup_edge_adj hab.ne, drop_adj hM hbc]
      have e1 : x ≠ a := fun e => h1 (e ▸ hx)
      have e2 : x ≠ b := fun e => h2 (e ▸ hx)
      have e3 : x ≠ c := fun e => h3 (e ▸ hx)
      tauto
    have hal' : Alternates (drop M b c ⊔ edge b a) (c :: l) := by
      have key : ∀ l' : List V, a ∉ l' → b ∉ l' → c ∉ l' → Alternates M l' →
          Alternates (drop M b c ⊔ edge b a) l' := by
        intro l'
        induction l' using Alternates.induct with
        | case1 x y z l' ih =>
          intro h1 h2 h3 h
          refine ⟨fun e => h.1 ((same _ h1 h2 h3 x (by simp) y).1 e),
            (same _ h1 h2 h3 y (by simp) z).2 h.2.1, ih ?_ ?_ ?_ h.2.2⟩
          all_goals simp only [List.mem_cons, not_or] at h1 h2 h3 ⊢; tauto
        | case2 x y =>
          intro h1 h2 h3 h e
          exact h ((same _ h1 h2 h3 x (by simp) y).1 e)
        | case3 l' h1 h2 =>
          intro _ _ _ _
          match l', h1, h2 with
          | [], _, _ => trivial
          | [x], _, _ => trivial
          | [x, y], _, h => exact (h x y rfl).elim
          | x :: y :: z :: l', h, _ => exact (h x y z l' rfl).elim
      have hcl := (List.nodup_cons.1 hp'.nodup).1
      have cN : ¬ Covers (drop M b c ⊔ edge b a) c := by
        rw [hc]; rintro (h | h | h)
        exacts [cc h, nbc h.symm, nac h.symm]
      match l, hal, nal, nbl, hcl with
      | [], _, _, _, _ => trivial
      | [x], _, _, _, _ => exact fun e => cN ⟨_, e⟩
      | x :: y :: l, h, h1, h2, h3 =>
        refine ⟨fun e => cN ⟨_, e⟩, (same _ h1 h2 h3 x (by simp) y).2 h.2.1, key _ ?_ ?_ ?_ h.2.2⟩
        all_goals simp only [List.mem_cons, not_or] at h1 h2 h3 ⊢; tauto
    obtain ⟨N, h1, h2, h3⟩ := exchange (d := d) (c :: l) _ hN hp' hal'
      (by simp only [List.length_cons, Nat.odd_iff] at ho ⊢; omega) (by
        rw [List.getD_cons_zero, hc]; rintro (h | h | h)
        exacts [cc h, nbc h.symm, nac h.symm])
    exact ⟨N, h1, by omega, by simpa using h3⟩

/-- Step 2 of `x.comb.pairs.fixed-start.solution`. -/
lemma from_covered [Finite V] (h : ∀ M, IsMaximum G M → Covers M v) : CanWin G [v] := by
  obtain ⟨M, hM, -⟩ := exists_maximum G
  let I : List V → Prop := fun l => Alternates M l ∧ Odd l.length ∧ l.getD (l.length - 1) v = v ∧
    ∃ x l', l = x :: l' ∧ ∀ y ∈ l', ∀ z, M.Adj y z → z ∈ l'
  have cov : ∀ x l', Play G (x :: l') → I (x :: l') → Covers M x := by
    intro x l' hp hI
    by_contra hx
    obtain ⟨N, h1, h2, h3⟩ := exchange (d := v) _ M hM.1 hp hI.1 hI.2.1 (by simpa using hx)
    rw [hI.2.2.1] at h3
    exact h3 (h N ⟨h1, fun N' hN' => (hM.2 N' hN').trans h2.ge⟩)
  refine canWin_of I (toPartner M v) ?_ ?_ (Play.start.move trivial)
    ⟨trivial, by simp, by simp, v, [], rfl, by simp⟩
  · rintro _ hl hI
    obtain ⟨x, l', rfl, h⟩ := hI.2.2.2
    have a := toPartner_adj (d := v) (l := l') (cov x l' hl hI)
    refine ⟨hM.1.le a, fun hm => ?_⟩
    rcases List.mem_cons.1 hm with e | hm
    · exact a.ne e.symm
    · exact (List.nodup_cons.1 hl.nodup).1 (h _ hm _ a.symm)
  · rintro _ hl hI u hu
    obtain ⟨x, l', rfl, h⟩ := hI.2.2.2
    have a := toPartner_adj (d := v) (l := l') (cov x l' hl hI)
    have ho := hI.2.1
    refine ⟨hI.1.reply hM.1 a fun hm => hu.2 (List.mem_cons_of_mem _ hm),
      by simp only [List.length_cons, Nat.odd_iff] at ho ⊢; omega, ?_, u, _, rfl,
      fun y hy z hz => ?_⟩
    · have := hI.2.2.1; simpa using this
    · simp only [List.mem_cons] at hy ⊢
      rcases hy with rfl | rfl | hy
      · exact .inr (.inl (hM.1.unique hz a.symm))
      · exact .inl (hM.1.unique hz a)
      · exact .inr (.inr (h y hy z hz))

/-- **`x.comb.pairs.fixed-start.solution`**. (a) With the moves of a knight on the board the second
player can always win, and the first cannot. (b) The coin lies on `v`. The player who moves first
can always win exactly if every maximum matching covers `v`, and otherwise the other player can. -/
theorem fixedStart :
    (OtherCanWin knight [] ∧ ¬ CanWin knight []) ∧
    ∀ (V : Type*) [Finite V] (G : SimpleGraph V) (v : V),
      (CanWin G [v] ↔ ∀ M, IsMaximum G M → Covers M v) ∧
      ((¬ ∀ M, IsMaximum G M → Covers M v) → OtherCanWin G [v]) := by
  have ha : OtherCanWin knight [] := (coinGame knight).2.1 knight_perfect
  refine ⟨⟨ha, fun h => not_both h ha⟩, fun V _ G v => ?_⟩
  have h3 : (¬ ∀ M, IsMaximum G M → Covers M v) → OtherCanWin G [v] := by
    intro h
    push Not at h
    obtain ⟨M, hM, hv⟩ := h
    exact from_missed hM hv
  exact ⟨⟨fun h => by_contra fun hn => not_both h (h3 hn), from_covered⟩, h3⟩

end Arche.Lessons.Next.N7Pairs.Coin
