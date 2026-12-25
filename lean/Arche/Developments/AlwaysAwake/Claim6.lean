import Mathlib.Data.List.Basic
import Mathlib.Tactic.Common

set_option autoImplicit false

namespace Arche.Developments.AlwaysAwake.Claim6

/-!
Certificate for the claim `m6` of `dev.logic.sentences.quantifiers.always-awake`, stated in the section
"A game".

A row of quantifiers is a list of truth values: `true` stands for `∀`, where the doubter chooses, and
`false` for `∃`, where the believer chooses. The statement `P` at the end is about the list of the chosen
elements, in the order of the choices. A strategy is a map from the list of all that was chosen before to
the next choice. Both players use such maps, and two of them determine a play.
-/

universe u

variable {M : Type u}

/-- The sentence with the quantifiers `q` in front and the statement `P` at the end is true. -/
def Truth : List Bool → (List M → Prop) → Prop
  | [], P => P []
  | true :: q, P => ∀ m, Truth q fun l => P (m :: l)
  | false :: q, P => ∃ m, Truth q fun l => P (m :: l)

/-- A strategy: what was chosen before, by both players, determines the next choice. -/
abbrev Strategy (M : Type u) := List M → M

/-- The play in which the believer follows `σ` and the doubter follows `τ`: the list of the choices.
After the first choice `m` both go on with the knowledge of `m`. See `play_spec`. -/
def play : List Bool → Strategy M → Strategy M → List M
  | [], _, _ => []
  | b :: q, σ, τ =>
    let m := bif b then τ [] else σ []
    m :: play q (fun h => σ (m :: h)) fun h => τ (m :: h)

/-- With `σ` the believer wins against everything that the doubter can do. -/
def BelieverWins (q : List Bool) (P : List M → Prop) (σ : Strategy M) : Prop :=
  ∀ τ, P (play q σ τ)

/-- With `τ` the doubter wins against everything that the believer can do. -/
def DoubterWins (q : List Bool) (P : List M → Prop) (τ : Strategy M) : Prop :=
  ∀ σ, ¬ P (play q σ τ)

theorem play_length : ∀ (q : List Bool) (σ τ : Strategy M), (play q σ τ).length = q.length
  | [], _, _ => rfl
  | _ :: q, _, _ => congrArg (· + 1) (play_length q _ _)

/-- At each quantifier the player whose turn it is applies the strategy to the choices before. -/
theorem play_spec : ∀ (q : List Bool) (σ τ : Strategy M) (i : ℕ) (b : Bool), q[i]? = some b →
    (play q σ τ)[i]? = some (if b = true then τ ((play q σ τ).take i) else σ ((play q σ τ).take i))
  | [], _, _, _, _, h => by simp at h
  | c :: q, σ, τ, 0, b, h => by
    obtain rfl : c = b := by simpa using h
    cases c <;> simp [play]
  | c :: q, σ, τ, i + 1, b, h => by
    have h' : q[i]? = some b := by simpa using h
    simpa [play] using play_spec q _ _ i b h'

/-- The denied sentence: each quantifier turns over, and the statement at the end is denied. -/
theorem deny : ∀ (q : List Bool) (P : List M → Prop),
    Truth (q.map not) (fun l => ¬ P l) ↔ ¬ Truth q P
  | [], _ => Iff.rfl
  | true :: q, _ => (exists_congr fun _ => deny q _).trans not_forall.symm
  | false :: q, _ => (forall_congr' fun _ => deny q _).trans not_exists.symm

/-- If the quantifiers turn over, the two players change their seats. -/
theorem play_swap : ∀ (q : List Bool) (σ τ : Strategy M), play (q.map not) σ τ = play q τ σ
  | [], _, _ => rfl
  | true :: q, _, _ => congrArg _ (play_swap q _ _)
  | false :: q, _, _ => congrArg _ (play_swap q _ _)

/-- A true sentence gives the believer a strategy: at `∃` choose an element that keeps the rest true, at
`∀` have a strategy ready for each choice of the doubter. -/
theorem believer [Nonempty M] : ∀ (q : List Bool) (P : List M → Prop), Truth q P →
    ∃ σ, BelieverWins q P σ
  | [], _, h => ⟨fun _ => Classical.arbitrary M, fun _ => h⟩
  | true :: q, P, h => by
    choose s hs using fun m => believer q _ (h m)
    refine ⟨fun l => match l with
      | [] => Classical.arbitrary M
      | m :: l => s m l, fun τ => hs (τ []) _⟩
  | false :: q, P, h => by
    obtain ⟨m, hm⟩ := h
    obtain ⟨s, hs⟩ := believer q _ hm
    exact ⟨fun l => match l with
      | [] => m
      | _ :: l => s l, fun τ => hs _⟩

/-- To win as believer in the denied game is to win as doubter in the game. -/
theorem wins_swap (q : List Bool) (P : List M → Prop) (σ : Strategy M) :
    BelieverWins (q.map not) (fun l => ¬ P l) σ ↔ DoubterWins q P σ :=
  forall_congr' fun τ => by rw [play_swap]

theorem not_both (q : List Bool) (P : List M → Prop) :
    ¬ ((∃ σ, BelieverWins q P σ) ∧ ∃ τ, DoubterWins q P τ) :=
  fun ⟨⟨σ, hσ⟩, τ, hτ⟩ => hτ σ (hσ τ)

theorem doubter [Nonempty M] (q : List Bool) (P : List M → Prop) (h : ¬ Truth q P) :
    ∃ τ, DoubterWins q P τ :=
  (believer _ _ ((deny q P).2 h)).imp fun τ => (wins_swap q P τ).1

/-- The claim `m6`. -/
theorem certificate (M : Type u) [Nonempty M] :
    -- the rules: the play has one choice for each quantifier, and there the doubter (at `∀`) or the
    -- believer (at `∃`) applies the strategy to the list of the choices before
    (∀ (q : List Bool) (σ τ : Strategy M), (play q σ τ).length = q.length ∧
      ∀ (i : ℕ) (b : Bool), q[i]? = some b → (play q σ τ)[i]? =
        some (if b = true then τ ((play q σ τ).take i) else σ ((play q σ τ).take i))) ∧
    (∀ (q : List Bool) (P : List M → Prop),
      -- the sentence is true exactly if the believer has a winning strategy
      (Truth q P ↔ ∃ σ, BelieverWins q P σ) ∧
      -- it is false exactly if the doubter has one
      (¬ Truth q P ↔ ∃ τ, DoubterWins q P τ) ∧
      -- one of the two can make sure to win, and not both
      ((∃ σ, BelieverWins q P σ) ∨ ∃ τ, DoubterWins q P τ) ∧
      (¬ ((∃ σ, BelieverWins q P σ) ∧ ∃ τ, DoubterWins q P τ)) ∧
      -- the denied sentence, and its game: the same plays with exchanged seats, so that a strategy wins
      -- for one player exactly if it wins for the other in the game of the denied sentence
      (Truth (q.map not) (fun l => ¬ P l) ↔ ¬ Truth q P) ∧
      (∀ σ τ : Strategy M, play (q.map not) σ τ = play q τ σ) ∧
      (∀ σ, BelieverWins (q.map not) (fun l => ¬ P l) σ ↔ DoubterWins q P σ) ∧
      ∀ τ, DoubterWins (q.map not) (fun l => ¬ P l) τ ↔ BelieverWins q P τ) ∧
    -- the two sentences of the reading: the answer may depend on `y`, or is given before `y`
    ∀ W : M → M → Prop,
      (Truth [true, false] (fun l => ∃ y x, l = [y, x] ∧ W x y) ↔ ∀ y, ∃ x, W x y) ∧
      (Truth [false, true] (fun l => ∃ x y, l = [x, y] ∧ W x y) ↔ ∃ x, ∀ y, W x y) ∧
      (∀ σ, BelieverWins [true, false] (fun l => ∃ y x, l = [y, x] ∧ W x y) σ ↔ ∀ y, W (σ [y]) y) ∧
      ∀ σ, BelieverWins [false, true] (fun l => ∃ x y, l = [x, y] ∧ W x y) σ ↔ ∀ y, W (σ []) y := by
  refine ⟨fun q σ τ => ⟨play_length q σ τ, play_spec q σ τ⟩, fun q P => ?_, fun W => ?_⟩
  · have hb : Truth q P ↔ ∃ σ, BelieverWins q P σ :=
      ⟨believer q P, fun h => by_contra fun hn => not_both q P ⟨h, doubter q P hn⟩⟩
    have hd : ¬ Truth q P ↔ ∃ τ, DoubterWins q P τ :=
      ⟨doubter q P, fun h ht => not_both q P ⟨believer q P ht, h⟩⟩
    refine ⟨hb, hd, (em (Truth q P)).imp hb.1 hd.1, not_both q P, deny q P, play_swap q,
      wins_swap q P, fun τ => forall_congr' fun σ => ?_⟩
    rw [play_swap, not_not]
  · refine ⟨by simp [Truth], by simp [Truth], fun σ => ⟨fun h y => ?_, fun h τ => ?_⟩,
      fun σ => ⟨fun h y => ?_, fun h τ => ?_⟩⟩
    · simpa [play] using h fun _ => y
    · simpa [play] using h (τ [])
    · simpa [play] using h fun _ => y
    · simpa [play] using h (τ [σ []])

end Arche.Developments.AlwaysAwake.Claim6
