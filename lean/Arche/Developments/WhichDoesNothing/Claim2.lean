import Arche.Lessons.First.W3Maps.Groupoids

set_option autoImplicit false

namespace Arche.Developments.WhichDoesNothing.Claim2

/-!
Certificate for the claim `m2` of `dev.cat.maps.isomorphisms-torsor.which-does-nothing`, stated in the
section "A puzzle that is not a group".

The cells of a ring are the residues modulo `n`; the neighbours of `c` are `c + 1` and `c - 1`. A way to
rearrange the contents of the cells is a permutation `σ` of the cells: what lies in `c` goes to `σ c`. One
of the cells is empty, and the empty place is carried along: from `p` it goes to `σ p`. The definitions are
made for every `n`, so that the drill on a ring of five cells can use them.
-/

open CategoryTheory
open Arche.Lessons.First.W3Maps.Groupoids (Arrows connected_count card_aut)

/-- The cells of a ring with `n` cells. -/
abbrev Cell (n : ℕ) : Type := ZMod n

/-- `d` is next to `c` on the ring. -/
def Next {n : ℕ} (c d : Cell n) : Prop := d = c + 1 ∨ d = c - 1

/-- `Reach p σ q`: beginning with the empty cell at `p`, some finite sequence of moves rearranges the
contents by `σ` and leaves the empty cell at `q`. In a move the tile in a cell `r` next to the empty cell
`q` slides into `q`, then `r` is empty, and nothing else changes. -/
inductive Reach {n : ℕ} (p : Cell n) : Equiv.Perm (Cell n) → Cell n → Prop
  | stay : Reach p 1 p
  | move {σ : Equiv.Perm (Cell n)} {q r : Cell n} :
      Reach p σ q → Next q r → Reach p (Equiv.swap q r * σ) r

section Ring
variable {n : ℕ}

theorem Next.symm {c d : Cell n} (h : Next c d) : Next d c := by
  rcases h with rfl | rfl
  · exact .inr (by ring)
  · exact .inl (by ring)

/-- The empty cell is carried along. -/
theorem Reach.empty {p q : Cell n} {σ : Equiv.Perm (Cell n)} (h : Reach p σ q) : σ p = q := by
  induction h with
  | stay => rfl
  | move _ _ ih => rw [Equiv.Perm.mul_apply, ih, Equiv.swap_apply_left]

theorem Reach.trans {p q r : Cell n} {σ τ : Equiv.Perm (Cell n)} (h : Reach p σ q)
    (k : Reach q τ r) : Reach p (τ * σ) r := by
  induction k with
  | stay => rwa [one_mul]
  | move _ e ih => rw [mul_assoc]; exact ih.move e

/-- Each move can be undone, and so each sequence of moves. -/
theorem Reach.symm {p q : Cell n} {σ : Equiv.Perm (Cell n)} (h : Reach p σ q) :
    Reach q σ⁻¹ p := by
  induction h with
  | stay => rw [inv_one]; exact .stay
  | @move σ q r _ e ih =>
    have back : Reach r (Equiv.swap r q * 1) q := Reach.stay.move e.symm
    rw [mul_one, Equiv.swap_comm] at back
    rw [mul_inv_rev, Equiv.swap_inv]
    exact back.trans ih

/-- What `k` moves in the same direction do, when the empty cell goes from `p` in steps of `e`. -/
def go (e p : Cell n) : ℕ → Equiv.Perm (Cell n)
  | 0 => 1
  | k + 1 => Equiv.swap (p + k * e) (p + k * e + e) * go e p k

theorem reach_go {e : Cell n} (he : e = 1 ∨ e = -1) (p : Cell n) (k : ℕ) :
    Reach p (go e p k) (p + k * e) := by
  induction k with
  | zero => simpa [go] using Reach.stay (p := p)
  | succ k ih =>
    have : p + ((k + 1 : ℕ) : Cell n) * e = p + k * e + e := by push_cast; ring
    rw [this]
    refine ih.move ?_
    rcases he with rfl | rfl
    · exact .inl rfl
    · exact .inr (sub_eq_add_neg _ _).symm

theorem go_add (e p : Cell n) (i m : ℕ) : go e p (i + m) = go e (p + i * e) m * go e p i := by
  induction m with
  | zero => simp [go]
  | succ m ih =>
    rw [← add_assoc, go, go, ih, mul_assoc]
    have : p + ((i + m : ℕ) : Cell n) * e = p + i * e + m * e := by push_cast; ring
    rw [this]

/-- `N` moves in one direction bring everything back, from every place, and fewer moves do not. -/
structure Period (n N : ℕ) : Prop where
  pos : 0 < N
  zero : (N : Cell n) = 0
  back : ∀ p : Cell n, go 1 p N = 1 ∧ go (-1) p N = 1
  first : ∀ (p : Cell n) (m : Fin N), m.val ≠ 0 → go 1 p m ≠ 1 ∧ go (-1) p m ≠ 1

variable {N : ℕ}

/-- The empty cell can only go round, or turn back and undo what it did. So all that can be reached is
reached by moves in one direction. -/
theorem reach_iff (P : Period n N) {p q : Cell n} {σ : Equiv.Perm (Cell n)} :
    Reach p σ q ↔ ∃ k : Fin N, σ = go 1 p k ∧ q = p + k := by
  have reduce (k : ℕ) : ∃ l : Fin N, go 1 p k = go 1 p l ∧ p + (k : Cell n) = p + (l : ℕ) := by
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases h : k < N
      · exact ⟨⟨k, h⟩, rfl, rfl⟩
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp h)
        obtain ⟨l, h1, h2⟩ := ih m (by have := P.pos; omega)
        refine ⟨l, ?_, ?_⟩
        · rw [go_add, P.zero, zero_mul, add_zero, (P.back p).1, mul_one, h1]
        · rw [← h2, Nat.cast_add, P.zero, zero_add]
  constructor
  · intro h
    induction h with
    | stay => exact ⟨⟨0, P.pos⟩, rfl, by simp⟩
    | @move σ q r _ e ih =>
      obtain ⟨k, rfl, rfl⟩ := ih
      rcases e with rfl | rfl
      · obtain ⟨l, h1, h2⟩ := reduce (k + 1)
        refine ⟨l, ?_, ?_⟩
        · rw [← h1, go, mul_one]
        · rw [← h2]; push_cast; ring
      · obtain ⟨l, h1, h2⟩ := reduce (k + (N - 1))
        have cast : ((N - 1 : ℕ) : Cell n) = -1 := by
          rw [Nat.cast_sub P.pos, P.zero, Nat.cast_one, zero_sub]
        refine ⟨l, ?_, ?_⟩
        · rw [← h1]
          have whole : go 1 p (k + (N - 1) + 1) = go 1 p k := by
            rw [add_assoc, Nat.sub_add_cancel P.pos, go_add, (P.back _).1, one_mul]
          rw [go] at whole
          have place : p + ((k + (N - 1) : ℕ) : Cell n) * 1 = p + k - 1 := by
            push_cast [cast]; ring
          rw [place, sub_add_cancel] at whole
          rw [← whole, ← mul_assoc, Equiv.swap_comm, Equiv.swap_mul_self, one_mul]
        · rw [← h2, Nat.cast_add, cast]; ring
  · rintro ⟨k, rfl, rfl⟩
    simpa using reach_go (.inl rfl) p k

/-- Before everything is back, no rearrangement occurs twice. -/
theorem go_injective (P : Period n N) {e : Cell n} (he : e = 1 ∨ e = -1) (p : Cell n) :
    Function.Injective fun k : Fin N => go e p k := by
  have key (i j : Fin N) (l : i < j) : go e p i ≠ go e p j := fun h => by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp l.le)
    rw [hm, go_add] at h
    have one := mul_eq_right.mp h.symm
    have := P.first (p + i * e) ⟨m, by omega⟩ (by have := Fin.lt_def.mp l; dsimp only; omega)
    rcases he with rfl | rfl
    · exact this.1 one
    · exact this.2 one
  intro i j h
  rcases lt_trichotomy i j with l | l | l
  · exact absurd h (key i j l)
  · exact l
  · exact absurd h.symm (key j i l)

end Ring

/-! ### The frame with four cells -/

/-- A place of the empty cell in the frame with four cells. -/
@[ext] structure Place where
  cell : Cell 4

/-- The arrows from `p` to `q` are the rearrangements that can be reached by moves. The composite is first
the one, then the other. -/
instance puzzle : Groupoid Place where
  Hom p q := {σ : Equiv.Perm (Cell 4) // Reach p.cell σ q.cell}
  id _ := ⟨1, .stay⟩
  comp f g := ⟨g.1 * f.1, f.2.trans g.2⟩
  id_comp f := Subtype.ext (mul_one f.1)
  comp_id f := Subtype.ext (one_mul f.1)
  assoc f g h := Subtype.ext (mul_assoc h.1 g.1 f.1).symm
  inv f := ⟨f.1⁻¹, f.2.symm⟩
  inv_comp f := Subtype.ext (mul_inv_cancel f.1)
  comp_inv f := Subtype.ext (inv_mul_cancel f.1)

/-- The rearrangement that belongs to an arrow. -/
def way {p q : Place} (f : p ⟶ q) : Equiv.Perm (Cell 4) := f.1

theorem period : Period 4 12 := ⟨by decide, by decide, by decide, by decide⟩

theorem card_hom (p q : Place) : Nat.card (p ⟶ q) = 3 := by
  let F : {k : Fin 12 // q.cell = p.cell + (k : ℕ)} → (p ⟶ q) :=
    fun k => ⟨go 1 p.cell k.1, (reach_iff period).2 ⟨k.1, rfl, k.2⟩⟩
  have bij : Function.Bijective F := by
    refine ⟨fun k l h => Subtype.ext (go_injective period (.inl rfl) p.cell
      (congrArg Subtype.val h)), fun f => ?_⟩
    obtain ⟨k, h1, h2⟩ := (reach_iff period).1 f.2
    exact ⟨⟨k, h2⟩, Subtype.ext h1.symm⟩
  rw [← Nat.card_congr (Equiv.ofBijective F bij), Nat.card_eq_fintype_card]
  have : ∀ p q : Cell 4, Fintype.card {k : Fin 12 // q = p + (k : ℕ)} = 3 := by decide
  exact this _ _

/-- Claim `m2`. -/
theorem certificate :
    -- the arrows are the rearrangements reached by moves, composed one after the other; the empty cell
    -- goes from `p` to `q`, and an arrow is known when one knows where the three tiles go
    ((∀ (p q : Place) (σ : Equiv.Perm (Cell 4)), (∃ f : p ⟶ q, way f = σ) ↔ Reach p.cell σ q.cell) ∧
      (∀ (p q r : Place) (f : p ⟶ q) (g : q ⟶ r), way (f ≫ g) = way g * way f) ∧
      (∀ (p q : Place) (f : p ⟶ q), way f p.cell = q.cell) ∧
      ∀ (p q : Place) (f g : p ⟶ q), (∀ c, c ≠ p.cell → way f c = way g c) → f = g) ∧
    -- every arrow can be undone; there are four objects, three arrows from each to each, 48 in all
    (∀ (p q : Place) (f : p ⟶ q), IsIso f) ∧
    Nat.card Place = 4 ∧ (∀ p q : Place, Nat.card (p ⟶ q) = 3) ∧ Nat.card (Arrows Place) = 48 ∧
    -- one round, that is four moves in one direction, moves the three tiles in a circle; three rounds
    -- bring all back, and the arrows from a place to itself are the powers of the round
    ∀ p : Place, ∃ round : p ⟶ p,
      way round = Equiv.swap (p.cell + 3) p.cell * Equiv.swap (p.cell + 2) (p.cell + 3) *
        Equiv.swap (p.cell + 1) (p.cell + 2) * Equiv.swap p.cell (p.cell + 1) ∧
      way round (p.cell + 3) = p.cell + 2 ∧ way round (p.cell + 2) = p.cell + 1 ∧
      way round (p.cell + 1) = p.cell + 3 ∧ way round ^ 3 = 1 ∧
      ∀ σ : Equiv.Perm (Cell 4), (∃ f : p ⟶ p, way f = σ) ↔ σ ∈ Subgroup.zpowers (way round) := by
  have reached (p q : Place) (σ : Equiv.Perm (Cell 4)) :
      (∃ f : p ⟶ q, way f = σ) ↔ Reach p.cell σ q.cell :=
    ⟨fun ⟨f, h⟩ => h ▸ f.2, fun h => ⟨⟨σ, h⟩, rfl⟩⟩
  have places : Nat.card Place = 4 :=
    (Nat.card_congr ⟨Place.cell, Place.mk, fun _ => rfl, fun _ => rfl⟩).trans (Nat.card_zmod 4)
  refine ⟨⟨reached, fun _ _ _ _ _ => rfl, fun _ _ f => f.2.empty, fun p q f g h => ?_⟩,
    fun _ _ _ => inferInstance, places, card_hom, ?_, fun p => ?_⟩
  · refine Subtype.ext (Equiv.ext fun c => ?_)
    by_cases hc : c = p.cell
    · rw [hc, f.2.empty, g.2.empty]
    · exact h c hc
  · have : Finite Place := Nat.finite_of_card_ne_zero (by omega)
    have one : Nat.card (Aut (⟨0⟩ : Place)) = 3 := (card_aut _).trans (card_hom _ _)
    have : Finite (Aut (⟨0⟩ : Place)) := Nat.finite_of_card_ne_zero (by omega)
    have conn (p q : Place) : Nonempty (p ⟶ q) :=
      (Nat.card_pos_iff.mp (by rw [card_hom]; omega)).1
    rw [(connected_count conn ⟨0⟩).2.1, one, places]
    norm_num
  · have facts : ∀ p : Cell 4, go 1 p 4 = Equiv.swap (p + 3) p * Equiv.swap (p + 2) (p + 3) *
        Equiv.swap (p + 1) (p + 2) * Equiv.swap p (p + 1) ∧
        go 1 p 4 (p + 3) = p + 2 ∧ go 1 p 4 (p + 2) = p + 1 ∧ go 1 p 4 (p + 1) = p + 3 ∧
        go 1 p 4 ^ 3 = 1 := by decide
    have powers : ∀ (p : Cell 4) (k : Fin 12), p = p + (k : ℕ) →
        ∃ j : Fin 3, go 1 p 4 ^ (j : ℕ) = go 1 p k := by decide
    have r : Reach p.cell (go 1 p.cell 4) p.cell :=
      (reach_iff period).2 ⟨4, rfl, by
        have : ((4 : ℕ) : Cell 4) = 0 := by decide
        exact (congrArg (p.cell + ·) this).trans (add_zero _) |>.symm⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := facts p.cell
    refine ⟨⟨_, r⟩, h1, h2, h3, h4, h5, fun σ => ?_⟩
    change _ ↔ σ ∈ Subgroup.zpowers (go 1 p.cell 4)
    rw [reached]
    constructor
    · intro h
      obtain ⟨k, rfl, hk⟩ := (reach_iff period).1 h
      obtain ⟨j, hj⟩ := powers _ k hk
      exact ⟨j, by simpa using hj⟩
    · rintro ⟨z, rfl⟩
      change Reach _ (go 1 p.cell 4 ^ z) _
      have pow (m : ℕ) : Reach p.cell (go 1 p.cell 4 ^ m) p.cell := by
        induction m with
        | zero => exact .stay
        | succ m ih => rw [pow_succ']; exact ih.trans r
      cases z with
      | ofNat m => simpa using pow m
      | negSucc m => rw [zpow_negSucc]; exact (pow _).symm

end Arche.Developments.WhichDoesNothing.Claim2
