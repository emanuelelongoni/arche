import Arche.Developments.OpenPlaces.Claim2

set_option autoImplicit false

namespace Arche.Developments.OpenPlaces.Claim1
open Arche.Lessons.UniversalAlgebra.Free Arche.Lessons.First.W2Laws.Reading
open Arche.Developments.OpenPlaces.Claim2 (openAfter opens stairs)
universe u x

/-!
Certificate for the claim `m1` of `dev.alg.laws.unique-reading.open-places`, stated in the opening and
in "Places that are still open".

The keys of the calculator are `+` and `·` with two places and every number of `K` as a key without
places. `stairs 1 w` lists the numbers of open places after each symbol of the word `w`, if one place
is open at the start.
-/

/-- The keys of the calculator. -/
inductive Key (K : Type u) | plus | times | num (c : K)

/-- `+` and `·` have two places, and a number has none. -/
def Key.places {K : Type u} : Key K → ℕ
  | .plus => 2
  | .times => 2
  | .num _ => 0

/-- The signature of the calculator. -/
abbrev calculator (K : Type u) : Signature.{u} := ⟨Key K, Key.places⟩

variable {K : Type u} {X : Type x}

/-- The letter `+`. -/
def plus : Letter (calculator K) X := .inl .plus
/-- The letter `·`. -/
def times : Letter (calculator K) X := .inl .times
/-- The number `c` as a letter. -/
def num (c : K) : Letter (calculator K) X := .inl (.num c)

/-- The calculator calculates with the numbers of `K`. -/
def numbers (K : Type u) [Add K] [Mul K] : Alg.{u, u} (calculator K) where
  carrier := K
  op
  | .plus, a => (a (0 : Fin 2) + a (1 : Fin 2) : K)
  | .times, a => (a (0 : Fin 2) * a (1 : Fin 2) : K)
  | .num c, _ => c

/-- The term `s + t`. -/
def tAdd (s t : Term (calculator K) X) : Term (calculator K) X := .app Key.plus ![s, t]
/-- The term `s · t`. -/
def tMul (s t : Term (calculator K) X) : Term (calculator K) X := .app Key.times ![s, t]
/-- The number `c` as a term. -/
def tNum (c : K) : Term (calculator K) X := .app (Key.num c) Fin.elim0

theorem word_tAdd (s t : Term (calculator K) X) :
    (word (tAdd s t)).1 = plus :: ((word s).1 ++ (word t).1) := by
  change plus :: [(word s).1, (word t).1].flatten = _
  simp

theorem word_tMul (s t : Term (calculator K) X) :
    (word (tMul s t)).1 = times :: ((word s).1 ++ (word t).1) := by
  change times :: [(word s).1, (word t).1].flatten = _
  simp

theorem word_tNum (c : K) : (word (tNum c : Term (calculator K) X)).1 = [num c] := rfl

/-- The word `w` is the word of exactly one term, and the value of this term is `n`. -/
def Shows (w : List (Letter (calculator ℤ) Empty)) (n : ℤ) : Prop :=
  (∃! t : Term (calculator ℤ) Empty, (word t).1 = w) ∧
    ∀ t : Term (calculator ℤ) Empty, (word t).1 = w →
      value (A := numbers ℤ) (fun z => z.elim) t = n

theorem shows_of {w : List (Letter (calculator ℤ) Empty)} {n : ℤ} (t : Term (calculator ℤ) Empty)
    (h : (word t).1 = w) (hn : value (A := numbers ℤ) (fun z => z.elim) t = n) : Shows w n := by
  have only : ∀ t' : Term (calculator ℤ) Empty, (word t').1 = w → t' = t := fun t' h' =>
    word_injective (Subtype.ext (h'.trans h.symm))
  exact ⟨⟨t, h, only⟩, fun t' h' => by rw [only t' h', hn]⟩

/-- The claim `m1`. -/
theorem certificate :
    -- `· + 2 3 4`: the open places and the value
    (stairs 1 ([times, plus, num 2, num 3, num 4] : List (Letter (calculator ℤ) Empty)) =
        [2, 3, 2, 1, 0] ∧
      Shows [times, plus, num 2, num 3, num 4] 20) ∧
    -- `+ 2 · 3 4`
    (stairs 1 ([plus, num 2, times, num 3, num 4] : List (Letter (calculator ℤ) Empty)) =
        [2, 1, 2, 1, 0] ∧
      Shows [plus, num 2, times, num 3, num 4] 14) ∧
    -- `+ · 2 + 3 4 · 5 6`
    (stairs 1 ([plus, times, num 2, plus, num 3, num 4, times, num 5, num 6] :
        List (Letter (calculator ℤ) Empty)) = [2, 3, 2, 3, 2, 1, 2, 1, 0] ∧
      Shows [plus, times, num 2, plus, num 3, num 4, times, num 5, num 6] 44) := by
  refine ⟨⟨rfl, shows_of (tMul (tAdd (tNum 2) (tNum 3)) (tNum 4)) ?_ ?_⟩,
    ⟨rfl, shows_of (tAdd (tNum 2) (tMul (tNum 3) (tNum 4))) ?_ ?_⟩,
    ⟨rfl, shows_of (tAdd (tMul (tNum 2) (tAdd (tNum 3) (tNum 4))) (tMul (tNum 5) (tNum 6)))
      ?_ ?_⟩⟩
  · simp [word_tAdd, word_tMul, word_tNum]
  · change ((2 + 3) * 4 : ℤ) = 20
    norm_num
  · simp [word_tAdd, word_tMul, word_tNum]
  · change (2 + 3 * 4 : ℤ) = 14
    norm_num
  · simp [word_tAdd, word_tMul, word_tNum]
  · change (2 * (3 + 4) + 5 * 6 : ℤ) = 44
    norm_num

end Arche.Developments.OpenPlaces.Claim1
