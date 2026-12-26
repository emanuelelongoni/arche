import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.GroupTheory.EckmannHilton
import Mathlib.Data.Fintype.Perm
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Tactic

/-!
Certificates for the treatise "Loops and coverings", first part: words, storeys and nets. The cords
themselves, as paths on a wall with two nails, are in `Loops2.lean`; subgroups are in `Loops3.lean`.

A letter is a pair of a nail and a sign: `(i, true)` is the letter of the nail `i`, `(i, false)` is
the same letter barred. A word is a list of letters, read from the left. For two nails, `0` is the
left one with the letter `a`, and `1` is the right one with the letter `b`.
-/

namespace Arche.Developments.Treatises.Loops

open Equiv
open FreeGroup hiding IsReduced

variable {α : Type*}

/-- A word in the letters of the nails in `α`. -/
abbrev Word (α : Type*) := List (α × Bool)

/-- The word cancels to nothing: one can take out neighbours that are opposite to each other, one
pair after another, until no letter is left. -/
def Cancels (w : Word α) : Prop := Red w []

/-- Strike the letter of the nail `i` from the word, barred or not. -/
def strike [DecidableEq α] (i : α) (w : Word α) : Word α := w.filter fun l => l.1 ≠ i

/-- The word read backwards with every letter turned round. -/
def bar (w : Word α) : Word α := (w.map fun l => (l.1, !l.2)).reverse

/-- Follow a word through the storeys. The permutation `σ i` says where one comes out when one
crosses the line of the nail `i` in the direction of its letter; the barred letter leads back. The
first letter is followed first. -/
def walk {S : Type*} (σ : α → Perm S) : Word α → S → S
  | [], x => x
  | (i, true) :: w, x => walk σ w (σ i x)
  | (i, false) :: w, x => walk σ w ((σ i).symm x)

/-- `a b ā b̄`. -/
def puzzle : Word (Fin 2) := [(0, true), (1, true), (0, false), (1, false)]

/-! ### Words that cancel -/

theorem cancels_iff_mk (w : Word α) : Cancels w ↔ FreeGroup.mk w = 1 := by
  rw [FreeGroup.one_eq_mk, Red.exact]
  constructor
  · exact fun h => ⟨[], h, Relation.ReflTransGen.refl⟩
  · rintro ⟨v, h, k⟩
    rwa [Red.nil_iff.mp k] at h

theorem cancels_iff_reduce [DecidableEq α] (w : Word α) : Cancels w ↔ reduce w = [] := by
  rw [cancels_iff_mk, ← toWord_eq_nil_iff, toWord_mk]

instance [DecidableEq α] (w : Word α) : Decidable (Cancels w) :=
  decidable_of_iff _ (cancels_iff_reduce w).symm

/-- A word in which no letter stands next to its opposite cancels only if it is empty. -/
theorem cancels_reduced {w : Word α} (h : FreeGroup.IsReduced w) : Cancels w ↔ w = [] := by
  classical rw [cancels_iff_reduce, h.reduce_eq]

theorem bar_eq (w : Word α) : bar w = invRev w := rfl

theorem walk_append {S : Type*} (σ : α → Perm S) (v w : Word α) (x : S) :
    walk σ (v ++ w) x = walk σ w (walk σ v x) := by
  induction v generalizing x with
  | nil => rfl
  | cons l v ih => obtain ⟨i, _ | _⟩ := l <;> exact ih _

/-- Letters that cancel do not matter to the storeys. -/
theorem walk_cancels {S : Type*} (σ : α → Perm S) {w : Word α} (h : Cancels w) (x : S) :
    walk σ w x = x := by
  have step (v v' : Word α) (s : Red.Step v v') : walk σ v x = walk σ v' x := by
    cases s with
    | @not u u' i b =>
      rw [walk_append, walk_append]
      cases b <;> simp [walk]
  have all (v v' : Word α) (r : Red v v') : walk σ v x = walk σ v' x := by
    induction r with
    | refl => rfl
    | tail _ s ih => exact ih.trans (step _ _ s)
  exact all w [] h

/-! ### Three storeys and one word -/

/-- The three storeys of the text, numbered `0, 1, 2` instead of `1, 2, 3`: the left line changes
between the first two, the right line between the last two. -/
def threeStoreys : Fin 2 → Perm (Fin 3) := ![swap 0 1, swap 1 2]

/-- "Begin on storey 1 and follow `a b ā b̄`: 1, 2, 3, 3, 2. It ends on storey 2. [...] So the
picture hangs. {hang} And no covering with two storeys could have shown it."

After the first, second, third and fourth letter one stands on the storeys named. The word does not
cancel. On two storeys, whatever the two lines do, this word always comes home. -/
theorem hang :
    ((List.range 5).map fun k => walk threeStoreys (puzzle.take k) 0) = [0, 1, 2, 2, 1] ∧
      walk threeStoreys puzzle 0 ≠ 0 ∧ ¬ Cancels puzzle ∧
      ∀ (τ : Fin 2 → Perm (Fin 2)) (x : Fin 2), walk τ puzzle x = x := by
  refine ⟨by decide, by decide, by decide, fun τ => ?_⟩
  have h : ∀ s t : Perm (Fin 2), ∀ x, walk ![s, t] puzzle x = x := by decide
  have e : τ = ![τ 0, τ 1] := by ext i; fin_cases i <;> rfl
  rw [e]
  exact h _ _

/-- "The red path is `a b ā b̄`. It ends four steps from where it began": in the tree of all words in
which nothing can be cancelled, the word is its own point, and it has four letters. -/
theorem four_steps : (FreeGroup.mk puzzle).toWord = puzzle ∧ (FreeGroup.mk puzzle).norm = 4 := by
  decide

/-! ### Every word -/

/-- A map that is one to one on some storeys is there equal to a permutation of all storeys. -/
theorem complete {S : Type*} [Finite S] (D : Set S) (f : S → S) (h : Set.InjOn f D) :
    ∃ σ : Perm S, ∀ x ∈ D, σ x = f x := by
  classical
  cases nonempty_fintype S
  let e : {x // x ∈ D} ≃ {y // y ∈ f '' D} := Equiv.Set.imageOfInjOn f D h
  exact ⟨e.extendSubtype, fun x hx => e.extendSubtype_apply_of_mem x hx⟩

/-- "Every word that does not cancel keeps the picture on the wall. {everyword} Let the word have `L`
letters, and no letter next to its opposite. Take `L + 1` storeys, numbered from `0` to `L`, and let
the first letter lead from `0` to `1`, the second from `1` to `2`, and so on. [...] In it the word
leads from storey `0` to storey `L`."

For any set of nails: there is one permutation of the `L + 1` storeys for each nail, such that after
`k` letters one stands on storey `k`. -/
theorem everyword (w : Word α) (red : FreeGroup.IsReduced w) :
    ∃ σ : α → Perm (Fin (w.length + 1)),
      (∀ k : Fin (w.length + 1), walk σ (w.take k) 0 = k) ∧ walk σ w 0 = Fin.last _ := by
  classical
  -- Two neighbours with the same nail have the same sign.
  have near (k : ℕ) (h : k + 1 < w.length) (e : w[k].1 = w[k + 1].1) : w[k].2 = w[k + 1].2 :=
    (List.isChain_iff_getElem.mp red) k (by omega) e
  let up (i : α) (x : Fin (w.length + 1)) : Prop := ∃ h : x.val < w.length, w[x.val] = (i, true)
  let down (i : α) (x : Fin (w.length + 1)) : Prop :=
    ∃ (k : ℕ) (h : k < w.length), x.val = k + 1 ∧ w[k] = (i, false)
  let f (i : α) (x : Fin (w.length + 1)) : Fin (w.length + 1) :=
    if h : x.val < w.length ∧ up i x then ⟨x.val + 1, by omega⟩ else ⟨x.val - 1, by omega⟩
  have fup (i x) (h : up i x) : (f i x).val = x.val + 1 := by
    have : x.val < w.length ∧ up i x := ⟨h.1, h⟩
    simp only [f, dite_eq_left this]
  have fdown (i x) (h : down i x) : (f i x).val + 1 = x.val := by
    obtain ⟨k, hk, e, l⟩ := h
    have : ¬ (x.val < w.length ∧ up i x) := by
      rintro ⟨_, h, l'⟩
      have n := near k (by omega)
      simp only [e] at l'
      rw [l, l'] at n
      simp at n
    simp only [f, dite_eq_right this]
    omega
  have inj (i) : Set.InjOn (f i) {x | up i x ∨ down i x} := by
    -- No storey is reached both from below and from above.
    have clash (x y) (hx : up i x) (hy : down i y) : f i x ≠ f i y := by
      intro e
      have a := fup i x hx
      have b := fdown i y hy
      rw [e] at a
      obtain ⟨h, l⟩ := hx
      obtain ⟨k, hk, e', l'⟩ := hy
      have n := near x.val (by omega)
      have q : k = x.val + 1 := by omega
      subst q
      rw [l, l'] at n
      simp at n
    rintro x (hx | hx) y (hy | hy) e
    · have a := fup i x hx
      have b := fup i y hy
      rw [e] at a
      exact Fin.ext (by omega)
    · exact absurd e (clash x y hx hy)
    · exact absurd e.symm (clash y x hy hx)
    · have a := fdown i x hx
      have b := fdown i y hy
      rw [e] at a
      exact Fin.ext (by omega)
  choose σ hσ using fun i => complete _ (f i) (inj i)
  have reach (k : ℕ) (hk : k ≤ w.length) : (walk σ (w.take k) 0).val = k := by
    induction k with
    | zero => simp [walk]
    | succ k ih =>
      have ih := ih (by omega)
      rw [List.take_succ_eq_append_getElem (by omega), walk_append]
      set x := walk σ (w.take k) 0
      rcases hl : w[k] with ⟨i, _ | _⟩
      · change ((σ i).symm x).val = k + 1
        let y : Fin (w.length + 1) := ⟨k + 1, by omega⟩
        have hy : down i y := ⟨k, by omega, rfl, hl⟩
        have : σ i y = x := by
          rw [hσ i y (.inr hy)]
          exact Fin.ext (by have := fdown i y hy; simp only [y] at this ⊢; omega)
        rw [← this, symm_apply_apply]
      · change (σ i x).val = k + 1
        have hx : up i x := ⟨by omega, by simp only [ih]; exact hl⟩
        rw [hσ i x (.inl hx), fup i x hx, ih]
  refine ⟨σ, fun k => Fin.ext (reach k (by omega)), Fin.ext ?_⟩
  simpa using reach w.length le_rfl

/-- "Finitely many storeys always suffice to tell one of its elements from nothing": a word that does
not cancel, even if some of its letters do, is seen by finitely many storeys; and a word that cancels
is seen by none. -/
theorem finitely_many_storeys (w : Word α) :
    ¬ Cancels w ↔ ∃ (n : ℕ) (σ : α → Perm (Fin n)) (x : Fin n), walk σ w x ≠ x := by
  classical
  constructor
  · intro h
    have ne : reduce w ≠ [] := fun e => h ((cancels_iff_reduce w).mpr e)
    obtain ⟨σ, -, hσ⟩ := everyword (reduce w) (isReduced_iff_reduce_eq.mpr reduce.idem)
    refine ⟨_, σ, 0, ?_⟩
    have same (v v' : Word α) (r : Red v v') (x) : walk σ v x = walk σ v' x := by
      have c : Cancels (v ++ bar v') := by
        rw [cancels_iff_mk, bar_eq, ← mul_mk, ← inv_mk, ← Red.exact.mpr ⟨v', r, .refl⟩,
          mul_inv_cancel]
      have d : Cancels (bar v' ++ v') := by
        rw [cancels_iff_mk, bar_eq, ← mul_mk, ← inv_mk, inv_mul_cancel]
      have := walk_cancels σ d (walk σ v x)
      rwa [walk_append, ← walk_append σ v, walk_cancels σ c, eq_comm] at this
    rw [same _ _ reduce.red, hσ]
    intro e
    have := congrArg Fin.val e
    simp only [Fin.val_last, Fin.val_zero, List.length_eq_zero_iff] at this
    exact ne this
  · rintro ⟨n, σ, x, h⟩ c
    exact h (walk_cancels σ c x)

/-! ### Pulling out nails -/

/-- "So the puzzle asks for a word that does not cancel, but does so when all the `a` are struck out,
and also when all the `b` are." -/
def Solves (w : Word (Fin 2)) : Prop := ¬ Cancels w ∧ ∀ i, Cancels (strike i w)

instance (w : Word (Fin 2)) : Decidable (Solves w) := inferInstanceAs (Decidable (_ ∧ _))

/-- "The shortest is `a b ā b̄`, or the same with letters exchanged or turned round. Without `a` it is
`b b̄`, without `b` it is `a ā`. {strike} If `a` and `b` commuted, it would be nothing."

Among all words in two letters, those that solve the puzzle have at least four letters; those with
four letters are exactly the words `x y x̄ ȳ`, where `x` and `y` are letters, barred or not, of
different nails; there are eight of them. In every group, two elements that commute make the word
`a b ā b̄` equal to one. -/
theorem strike_shortest :
    Solves puzzle ∧ strike 0 puzzle = [(1, true), (1, false)] ∧
      strike 1 puzzle = [(0, true), (0, false)] ∧
      (∀ w, Solves w → 4 ≤ w.length) ∧
      (∀ w, (Solves w ∧ w.length = 4) ↔
        ∃ i j s t, i ≠ j ∧ w = [(i, s), (j, t), (i, !s), (j, !t)]) ∧
      Set.ncard {w | Solves w ∧ w.length = 4} = 8 ∧
      ∀ (G : Type*) [Group G] (f : Fin 2 → G), Commute (f 0) (f 1) →
        FreeGroup.lift f (FreeGroup.mk puzzle) = 1 := by
  have four : ∀ p q r s : Fin 2 × Bool, Solves [p, q, r, s] ↔
      ∃ i j s' t, i ≠ j ∧ [p, q, r, s] = [(i, s'), (j, t), (i, !s'), (j, !t)] := by
    decide +kernel
  have eq (w : Word (Fin 2)) : (Solves w ∧ w.length = 4) ↔
      ∃ i j s t, i ≠ j ∧ w = [(i, s), (j, t), (i, !s), (j, !t)] := by
    constructor
    · rintro ⟨h, l⟩
      obtain ⟨p, q, r, s, rfl⟩ := List.length_eq_four.mp l
      exact (four p q r s).mp h
    · rintro ⟨i, j, s, t, n, rfl⟩
      exact ⟨(four _ _ _ _).mpr ⟨i, j, s, t, n, rfl⟩, rfl⟩
  refine ⟨by decide, by decide, by decide, fun w h => ?_, eq, ?_, fun G _ f h => ?_⟩
  · by_contra l
    match w, l with
    | [], _ => exact absurd h (by decide)
    | [p], _ => exact absurd h (by revert p; decide)
    | [p, q], _ => exact absurd h (by revert p q; decide)
    | [p, q, r], _ => exact absurd h (by revert p q r; decide +kernel)
    | _ :: _ :: _ :: _ :: _, l => simp at l
  · let W : Finset (Word (Fin 2)) := (Finset.univ : Finset (Fin 2 × Bool × Bool)).image
      fun x => [(x.1, x.2.1), (x.1 + 1, x.2.2), (x.1, !x.2.1), (x.1 + 1, !x.2.2)]
    have : {w | Solves w ∧ w.length = 4} = (W : Set (Word (Fin 2))) := by
      ext w
      rw [Set.mem_ofPred_eq, eq]
      simp only [W, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range]
      constructor
      · rintro ⟨i, j, s, t, n, rfl⟩
        have : j = i + 1 := by revert i j; decide
        exact ⟨(i, s, t), by simp [this]⟩
      · rintro ⟨⟨i, s, t⟩, rfl⟩
        exact ⟨i, i + 1, s, t, by revert i; decide, rfl⟩
    rw [this, Set.ncard_coe_finset]
    decide +kernel
  · have e : FreeGroup.mk puzzle = of 0 * of 1 * (of 0)⁻¹ * (of 1)⁻¹ := rfl
    simp [e, h.eq]

/-- The word of the text for the nails `0, 1, …, n`: one nail is served by `a`, and if `w` serves the
nails up to `n`, then `w c w̄ c̄` serves one nail more, with the letter `c`. -/
def nailWord : ℕ → Word ℕ
  | 0 => [(0, true)]
  | n + 1 => nailWord n ++ [(n + 1, true)] ++ bar (nailWord n) ++ [(n + 1, false)]

theorem strike_append [DecidableEq α] (i : α) (v w : Word α) :
    strike i (v ++ w) = strike i v ++ strike i w := List.filter_append ..

theorem strike_bar [DecidableEq α] (i : α) (w : Word α) : strike i (bar w) = bar (strike i w) := by
  simp only [strike, bar, List.filter_reverse, List.filter_map]
  rfl

theorem nailWord_letters (n : ℕ) : ∀ l ∈ nailWord n, l.1 ≤ n := by
  induction n with
  | zero => simp [nailWord]
  | succ n ih =>
    intro l h
    simp only [nailWord, bar, List.mem_append, List.mem_singleton, List.mem_reverse,
      List.mem_map] at h
    rcases h with ((h | h) | ⟨l', h, rfl⟩) | h
    · exact (ih l h).trans (Nat.le_succ n)
    · simp [h]
    · exact (ih l' h).trans (Nat.le_succ n)
    · simp [h]

theorem nailWord_ends (n : ℕ) :
    (nailWord n).head? = some (0, true) ∧ ∃ b, (nailWord n).getLast? = some (n, b) := by
  induction n with
  | zero => exact ⟨rfl, true, rfl⟩
  | succ n ih => exact ⟨by simp [nailWord, ih.1], false, by rw [nailWord, List.getLast?_append]; rfl⟩

/-- In the word for `n + 1` nails no letter stands next to its opposite. -/
theorem nailWord_reduced (n : ℕ) : FreeGroup.IsReduced (nailWord n) := by
  induction n with
  | zero => simp [nailWord, FreeGroup.IsReduced]
  | succ n ih =>
    obtain ⟨hd, b, tl⟩ := nailWord_ends n
    have back : FreeGroup.IsReduced (bar (nailWord n)) := by
      rw [bar_eq, isReduced_iff_reduce_eq, reduce_invRev, ih.reduce_eq]
    have bh : (bar (nailWord n)).head? = some (n, !b) := by
      simp [bar, List.head?_reverse, List.getLast?_map, tl]
    have bt : (bar (nailWord n)).getLast? = some (0, false) := by
      simp [bar, List.getLast?_reverse, List.head?_map, hd]
    unfold FreeGroup.IsReduced at *
    simp only [nailWord, List.isChain_append, List.getLast?_append, bt, tl, bh, List.isChain_singleton]
    refine ⟨⟨⟨ih, trivial, ?_⟩, back, ?_⟩, trivial, ?_⟩ <;> simp

/-- "For three nails, let `w = a b ā b̄`, and hang the picture by `w c w̄ c̄` [...]. In this way any
number of nails can be served. {nails}"

The nails are `0, …, n`. The word uses no other letters, it does not cancel, and it cancels when any
one letter is struck out. For two nails it is `a b ā b̄`. -/
theorem nails :
    nailWord 1 = [(0, true), (1, true), (0, false), (1, false)] ∧
      nailWord 2 = nailWord 1 ++ [(2, true)] ++ bar (nailWord 1) ++ [(2, false)] ∧
      ∀ n, (∀ l ∈ nailWord n, l.1 ≤ n) ∧ ¬ Cancels (nailWord n) ∧
        ∀ i ≤ n, Cancels (strike i (nailWord n)) := by
  refine ⟨rfl, rfl, fun n => ⟨nailWord_letters n, ?_, ?_⟩⟩
  · rw [cancels_reduced (nailWord_reduced n)]
    intro e
    have := (nailWord_ends n).1
    simp [e] at this
  · induction n with
    | zero =>
      intro i hi
      obtain rfl : i = 0 := by omega
      decide
    | succ n ih =>
      intro i hi
      rw [cancels_iff_mk]
      simp only [nailWord, strike_append, strike_bar, ← mul_mk]
      simp only [bar_eq, ← inv_mk]
      rcases Nat.lt_or_ge n i with h | h
      · obtain rfl : i = n + 1 := by omega
        have e : ∀ b, strike (n + 1) [(n + 1, b)] = [] := fun b => by simp [strike]
        rw [e, e]
        change _ * 1 * _ * 1 = 1
        simp only [mul_one, mul_inv_cancel]
      · have e : ∀ b, strike i [(n + 1, b)] = [(n + 1, b)] := fun b => by
          simp [strike]; omega
        rw [(cancels_iff_mk _).mp (ih i h), e, e]
        change 1 * of (n + 1) * 1⁻¹ * (of (n + 1))⁻¹ = 1
        simp

/-! ### Squares put together in two ways -/

/-- "Four of them in a square give the same whichever is done first,
`(x ∘ y) · (z ∘ t) = (x · z) ∘ (y · t)`, and the empty square `1` changes nothing in either way [...].
Then `x · y = x ∘ y` and `x · y = y ∘ x` {eckmann}. So the two ways are one, and it commutes."

The operations are arbitrary; nothing is assumed but what the text says. Each line of the text is
stated. -/
theorem eckmann {X : Type*} (dot ring : X → X → X) (one : X)
    (dot_one : ∀ x, dot x one = x) (one_dot : ∀ x, dot one x = x)
    (ring_one : ∀ x, ring x one = x) (one_ring : ∀ x, ring one x = x)
    (four : ∀ x y z t, dot (ring x y) (ring z t) = ring (dot x z) (dot y t)) (x y : X) :
    (dot x y = dot (ring x one) (ring one y) ∧
        dot (ring x one) (ring one y) = ring (dot x one) (dot one y) ∧
        ring (dot x one) (dot one y) = ring x y) ∧
      (dot x y = dot (ring one x) (ring y one) ∧
        dot (ring one x) (ring y one) = ring (dot one y) (dot x one) ∧
        ring (dot one y) (dot x one) = ring y x) ∧
      dot x y = ring x y ∧ dot x y = dot y x := by
  have one_way (x y : X) : dot x y = ring x y := by
    have := four x one one y
    rwa [ring_one, one_ring, dot_one, one_dot] at this
  have other (x y : X) : dot x y = ring y x := by
    have := four one x y one
    rwa [ring_one, one_ring, dot_one, one_dot] at this
  refine ⟨⟨?_, four .., ?_⟩, ⟨?_, ?_, ?_⟩, one_way x y, (other x y).trans (one_way y x).symm⟩
  · rw [ring_one, one_ring]
  · rw [dot_one, one_dot]
  · rw [ring_one, one_ring]
  · exact four ..
  · rw [dot_one, one_dot]

open scoped Topology Topology.Homotopy in
/-- "Nets commute." In any space `X`, a net is a square whose whole rim is held at one point `x`.
Four nets fit together in a square in the same way, whichever direction is done first, and up to
pulling about, with the rim held fast, two nets commute. (`transAt i` puts two squares together along
the direction `i`; `π_ 2 X x` are the nets up to homotopy.) -/
theorem nets_commute (X : Type*) [TopologicalSpace X] (x : X) :
    (∀ (i j : Fin 2), i ≠ j → ∀ a b c d : Ω^ (Fin 2) X x,
      GenLoop.transAt i (GenLoop.transAt j a b) (GenLoop.transAt j c d) =
        GenLoop.transAt j (GenLoop.transAt i a c) (GenLoop.transAt i b d)) ∧
      ∀ p q : π_ 2 X x, p * q = q * p :=
  ⟨fun _ _ h a b c d => GenLoop.transAt_distrib h a b c d, fun p q => mul_comm p q⟩

end Arche.Developments.Treatises.Loops
