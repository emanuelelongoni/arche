import Arche.Developments.OpenPlaces.Claim2
import Arche.Developments.OpenPlaces.Claim3
import Arche.Lessons.First.W2Laws.Values
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option autoImplicit false

namespace Arche.Drills.Items.OpenPlaces
open Arche.Lessons.UniversalAlgebra.Free
open Arche.Lessons.First.W2Laws.Reading (Letter IsTerm word flatten_inj)
open Arche.Lessons.First.W2Laws.Shared (gen)
open Arche.Lessons.First.W2Laws.Values (occ subset_gen gen_le countable_gen countable_terms)
open Arche.Developments.OpenPlaces.Claim2 (opens stairs Passes isTerm_iff)
open Arche.Developments.OpenPlaces.Claim3 (binary Branch valueAtOne)

/-!
Certificates for the drills of
`library/drills/dev.alg.laws.unique-reading.open-places.yaml`.

A signature is a set of symbols with their numbers of places. A word is a list of letters, which are
symbols or variables, and `IsTerm w` says that `w` is a complete formula with each symbol written
before its arguments. `stairs 1 w` lists the numbers of open places after each letter of `w`, if one
place is open at the start. `word t` is the word of the tree `t`, and `value a t` is its value.
-/

universe u

/-! ### Count the open places -/

/-- The symbols `+` and `-`. -/
inductive Sign | plus | minus

/-- `+` has two places, and the change of sign has one. -/
abbrev signs : Signature := ⟨Sign, fun | .plus => 2 | .minus => 1⟩

/-- The letter `+`. -/
def plus : Letter signs (Fin 2) := .inl .plus
/-- The letter `-`. -/
def minus : Letter signs (Fin 2) := .inl .minus
/-- The variable `x`. -/
def x : Letter signs (Fin 2) := .inr 0
/-- The variable `y`. -/
def y : Letter signs (Fin 2) := .inr 1

/-- Drill `dev.alg.laws.unique-reading.open-places/which-words-are-terms`. The words 0, 2 and 4 are
complete formulas, and the words 1, 3 and 5 are not. The open places are those of the explanation:
`- + x` ends with one open place, and in the words 3 and 5 no place is open any more before the end,
where a formula, `x` or `+ x y`, is over already. -/
theorem which_words_are_terms :
    (IsTerm [plus, minus, x, y] ∧ ¬ IsTerm [minus, plus, x] ∧ IsTerm [plus, x, minus, y] ∧
      ¬ IsTerm [x, plus, y] ∧ IsTerm [minus, minus, x] ∧ ¬ IsTerm [plus, x, y, minus]) ∧
    (stairs 1 [plus, minus, x, y] = [2, 2, 1, 0] ∧ stairs 1 [plus, x, minus, y] = [2, 1, 1, 0] ∧
      stairs 1 [minus, minus, x] = [1, 1, 0]) ∧
    stairs 1 [minus, plus, x] = [1, 2, 1] ∧
    (stairs 1 [x, plus, y] = [0, 1, 0] ∧ IsTerm [x]) ∧
    (stairs 1 [plus, x, y, minus] = [2, 1, 0, 0] ∧ IsTerm [plus, x, y]) := by
  simp only [isTerm_iff]
  refine ⟨?_, ⟨rfl, rfl, rfl⟩, rfl, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩⟩ <;>
    simp [Passes, opens, plus, minus, x, y]

/-- The symbols `f`, `g` and `c`. -/
inductive Fgc | f | g | c

/-- `f` has three places, `g` has one, and `c` has none. -/
abbrev fgc : Signature := ⟨Fgc, fun | .f => 3 | .g => 1 | .c => 0⟩

/-- The letter `f`. -/
def f : Letter fgc (Fin 2) := .inl .f
/-- The letter `g`. -/
def g : Letter fgc (Fin 2) := .inl .g
/-- The letter `c`. -/
def c : Letter fgc (Fin 2) := .inl .c
/-- The variable `x` beside `f`, `g` and `c`. -/
def x' : Letter fgc (Fin 2) := .inr 0
/-- The variable `y` beside `f`, `g` and `c`. -/
def y' : Letter fgc (Fin 2) := .inr 1

/-- Drill `dev.alg.laws.unique-reading.open-places/cut-into-arguments`. The word is a formula, and there
is only one way to cut it into `f` and three formulas: `g x`, `f c y x` and `g g y`. They have `2`,
`4` and `3` symbols. Two places are open for the first time after the third letter of the word, and
one place for the first time after the seventh. -/
theorem cut_into_arguments :
    IsTerm [f, g, x', f, c, y', x', g, g, y'] ∧
    (∀ w₁ w₂ w₃ : List (Letter fgc (Fin 2)),
      (IsTerm w₁ ∧ IsTerm w₂ ∧ IsTerm w₃ ∧
        [f, g, x', f, c, y', x', g, g, y'] = f :: (w₁ ++ w₂ ++ w₃)) ↔
      w₁ = [g, x'] ∧ w₂ = [f, c, y', x'] ∧ w₃ = [g, g, y']) ∧
    ([g, x'].length = 2 ∧ [f, c, y', x'].length = 4 ∧ [g, g, y'].length = 3) ∧
    stairs 1 [f, g, x', f, c, y', x', g, g, y'] = [3, 3, 2, 4, 3, 2, 1, 1, 1, 0] := by
  have h1 : IsTerm [g, x'] := by rw [isTerm_iff]; simp [Passes, opens, g, x']
  have h2 : IsTerm [f, c, y', x'] := by rw [isTerm_iff]; simp [Passes, opens, f, c, x', y']
  have h3 : IsTerm [g, g, y'] := by rw [isTerm_iff]; simp [Passes, opens, g, y']
  refine ⟨?_, fun w₁ w₂ w₃ => ⟨?_, ?_⟩, ⟨rfl, rfl, rfl⟩, rfl⟩
  · rw [isTerm_iff]
    simp [Passes, opens, f, g, c, x', y']
  · rintro ⟨k1, k2, k3, e⟩
    have e' : [g, x'] ++ [f, c, y', x'] ++ [g, g, y'] = w₁ ++ w₂ ++ w₃ := (List.cons.inj e).2
    have := flatten_inj 3 ![w₁, w₂, w₃] ![[g, x'], [f, c, y', x'], [g, g, y']]
      (by intro i; fin_cases i <;> assumption) (by intro i; fin_cases i <;> assumption)
      (by simpa [List.ofFn_succ] using e'.symm)
    exact ⟨congrFun this 0, congrFun this 1, congrFun this 2⟩
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨h1, h2, h3, rfl⟩

/-! ### Values in different algebras -/

/-- The symbols `∧` and `∨`. -/
inductive Gate | meet | join

/-- Both have two places. -/
abbrev gates : Signature := binary Gate

/-- The algebra on `0, 1, 2, …` with the operation `m` for `∧` and `j` for `∨`. -/
def onNat (m j : ℕ → ℕ → ℕ) : Alg gates where
  carrier := ℕ
  op
  | .meet, a => m (a 0) (a 1)
  | .join, a => j (a 0) (a 1)

/-- The value in this algebra. -/
def natValue (m j : ℕ → ℕ → ℕ) (a : Fin 3 → ℕ) (t : Term gates (Fin 3)) : ℕ :=
  value (A := onNat m j) a t

/-- The tree of `y ∨ z`. The variables `x`, `y`, `z` are `0`, `1`, `2`. -/
def yz : Term gates (Fin 3) := .app Gate.join ![.var 1, .var 2]
/-- The tree of `x ∧ (y ∨ z)`. -/
def xyz : Term gates (Fin 3) := .app Gate.meet ![.var 0, yz]

/-- Drill `dev.alg.laws.unique-reading.open-places/one-term-three-values`. The word `∧ x ∨ y z` is that
of the tree `x ∧ (y ∨ z)` and of no other one. Its values are `6`, `9` and `5`, with the steps of the
explanation, and `5` is the number of its symbols. -/
theorem one_term_three_values :
    (∀ t : Term gates (Fin 3),
      (word t).1 = [.inl .meet, .inr 0, .inl .join, .inr 1, .inr 2] ↔ t = xyz) ∧
    (natValue Nat.gcd Nat.lcm ![12, 2, 9] xyz = 6 ∧ natValue min max ![12, 2, 9] xyz = 9 ∧
      natValue (fun a b => a + b + 1) (fun a b => a + b + 1) ![1, 1, 1] xyz = 5) ∧
    (natValue Nat.gcd Nat.lcm ![12, 2, 9] yz = 18 ∧ Nat.gcd 12 18 = 6) ∧
    (natValue min max ![12, 2, 9] yz = 9 ∧ min 12 9 = 9) ∧
    (natValue (fun a b => a + b + 1) (fun a b => a + b + 1) ![1, 1, 1] yz = 3 ∧ 1 + 3 + 1 = 5) ∧
    (word xyz).1.length = 5 := by
  have h : (word xyz).1 = [.inl .meet, .inr 0, .inl .join, .inr 1, .inr 2] := rfl
  refine ⟨fun t => ⟨fun e => ?_, fun e => e ▸ h⟩, ⟨by decide, by decide, by decide⟩,
    ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, by rw [h]; rfl⟩
  exact Arche.Lessons.First.W2Laws.Reading.word_injective (Subtype.ext (e.trans h.symm))

/-- Formulas with the symbol `+` alone and the variables `X`. -/
abbrev Sums (X : Type u) := Term (binary Unit) X

variable {X : Type u}

/-- The formula `s + t`. -/
def sum (s t : Sums X) : Sums X := .app (σ := binary Unit) () ![s, t]

/-- What `P` says of a sum can always be found if one knows only what it says of the two parts: it is
given by a rule `r`. -/
def FromParts {Y : Type} (P : Sums X → Y) : Prop := ∃ r : Y → Y → Y, ∀ s t, P (sum s t) = r (P s) (P t)

/-- The number of symbols of the word. -/
def symbols (t : Sums X) : ℕ := (word t).1.length
/-- The height of the tree, where a variable has the height `1`. -/
def height (t : Sums X) : ℕ := valueAtOne (fun a b => max a b + 1) t
/-- The number of places at which a variable stands. -/
def leaves (t : Sums X) : ℕ := (word t).1.countP Sum.isRight
/-- The number of different variables. -/
noncomputable def different (t : Sums X) : ℕ := (occ t).ncard

theorem word_sum (s t : Sums X) : (word (sum s t)).1 = .inl () :: ((word s).1 ++ (word t).1) := by
  change Sum.inl () :: [(word s).1, (word t).1].flatten = _
  simp

theorem occ_sum (s t : Sums X) : occ (sum s t) = occ s ∪ occ t := by
  ext z
  simp only [sum, occ, Set.mem_iUnion, Set.mem_union]
  exact Fin.exists_fin_two

/-- Drill `dev.alg.laws.unique-reading.open-places/found-from-the-parts`. Every formula is a variable or
a sum of two formulas. Options 0, 1, 2 and 4 are found from the parts, by the rules of the
explanation. Option 3 is not, as soon as there are two variables `x` and `y`: the parts of `x + x` and
of `x + y` have one variable each, but `x + x` has one and `x + y` has two. -/
theorem found_from_the_parts (X : Type u) (x y : X) (hxy : x ≠ y) :
    (∀ t : Sums X, (∃ z, t = .var z) ∨ ∃ s s', t = sum s s') ∧
    (FromParts (symbols (X := X)) ∧ FromParts (height (X := X)) ∧ FromParts (leaves (X := X)) ∧
      ¬ FromParts (different (X := X)) ∧ FromParts (fun t : Sums X => x ∈ occ t)) ∧
    ((∀ s t : Sums X, symbols (sum s t) = symbols s + symbols t + 1) ∧
      (∀ s t : Sums X, height (sum s t) = max (height s) (height t) + 1) ∧
      (∀ t : Sums X, IsGreatest {n | Branch t n} (height t)) ∧
      (∀ s t : Sums X, leaves (sum s t) = leaves s + leaves t) ∧
      ∀ s t : Sums X, x ∈ occ (sum s t) ↔ x ∈ occ s ∨ x ∈ occ t) ∧
    (different (.var x : Sums X) = 1 ∧ different (.var y : Sums X) = 1 ∧
      different (sum (.var x) (.var x)) = 1 ∧ different (sum (.var x) (.var y)) = 2) := by
  have h0 : ∀ s t : Sums X, symbols (sum s t) = symbols s + symbols t + 1 := fun s t => by
    simp [symbols, word_sum]
  have h1 : ∀ s t : Sums X, height (sum s t) = max (height s) (height t) + 1 := fun s t => by
    change ((max (valueAtOne _ s) (valueAtOne _ t) + 1 : ℕ+) : ℕ) = _
    rw [PNat.add_coe, PNat.one_coe]
    congr 1
  have h2 : ∀ s t : Sums X, leaves (sum s t) = leaves s + leaves t := fun s t => by
    simp [leaves, word_sum]
  have h4 : ∀ s t : Sums X, x ∈ occ (sum s t) ↔ x ∈ occ s ∨ x ∈ occ t := fun s t => by
    rw [occ_sum]; rfl
  have d1 : ∀ z : X, different (.var z : Sums X) = 1 := fun z => Set.ncard_singleton z
  have dx : different (sum (.var x) (.var x)) = 1 := by
    rw [different, occ_sum, Set.union_self]
    exact d1 x
  have dy : different (sum (.var x) (.var y)) = 2 := by
    rw [different, occ_sum]
    exact Set.ncard_pair hxy
  refine ⟨?_, ⟨⟨fun a b => a + b + 1, h0⟩, ⟨fun a b => max a b + 1, h1⟩, ⟨fun a b => a + b, h2⟩, ?_,
      ⟨fun a b => a ∨ b, fun s t => propext (h4 s t)⟩⟩,
    ⟨h0, h1, fun t => (Arche.Developments.OpenPlaces.Claim3.certificate Unit X t).2.1, h2, h4⟩,
    d1 x, d1 y, dx, dy⟩
  · rintro (z | ⟨⟨⟩, t⟩)
    · exact .inl ⟨z, rfl⟩
    · refine .inr ⟨t 0, t 1, congrArg (Term.app (σ := binary Unit) ()) ?_⟩
      funext i
      fin_cases i <;> rfl
  · rintro ⟨r, hr⟩
    have a := hr (.var x) (.var x)
    have b := hr (.var x) (.var y)
    rw [d1, dx] at a
    rw [d1, d1, dy] at b
    omega

/-! ### What can be reached -/

/-- All numbers that can be written down, if one begins with those of `S`: the smallest set that
contains `S` and with any two numbers their greatest common divisor and least common multiple. -/
def written (S : Set ℕ) : Set ℕ := (gen (A := onNat Nat.gcd Nat.lcm) S).set

theorem written_start {S : Set ℕ} {a : ℕ} (h : a ∈ S) : a ∈ written S :=
  subset_gen (A := onNat Nat.gcd Nat.lcm) S h

theorem written_gcd {S : Set ℕ} {a b : ℕ} (ha : a ∈ written S) (hb : b ∈ written S) :
    Nat.gcd a b ∈ written S :=
  (gen (A := onNat Nat.gcd Nat.lcm) S).closed Gate.meet ![a, b] (Fin.forall_fin_two.mpr ⟨ha, hb⟩)

theorem written_lcm {S : Set ℕ} {a b : ℕ} (ha : a ∈ written S) (hb : b ∈ written S) :
    Nat.lcm a b ∈ written S :=
  (gen (A := onNat Nat.gcd Nat.lcm) S).closed Gate.join ![a, b] (Fin.forall_fin_two.mpr ⟨ha, hb⟩)

theorem written_le {S U : Set ℕ} (h : S ⊆ U)
    (hU : ∀ a ∈ U, ∀ b ∈ U, Nat.gcd a b ∈ U ∧ Nat.lcm a b ∈ U) : written S ⊆ U :=
  gen_le (A := onNat Nat.gcd Nat.lcm) ⟨U, by
    rintro (_ | _) a h
    · exact (hU _ (h 0) _ (h 1)).1
    · exact (hU _ (h 0) _ (h 1)).2⟩ h

/-- For numbers `2^i 3^j` one takes the smaller or the larger of the exponents, separately for `2` and
for `3`. -/
theorem exponents (i j k l : ℕ) :
    Nat.gcd (2 ^ i * 3 ^ j) (2 ^ k * 3 ^ l) = 2 ^ min i k * 3 ^ min j l ∧
    Nat.lcm (2 ^ i * 3 ^ j) (2 ^ k * 3 ^ l) = 2 ^ max i k * 3 ^ max j l := by
  have key : ∀ i k j l : ℕ, i ≤ k →
      Nat.gcd (2 ^ i * 3 ^ j) (2 ^ k * 3 ^ l) = 2 ^ min i k * 3 ^ min j l := by
    intro i k j l h
    rw [min_eq_left h]
    rcases le_total j l with h' | h'
    · rw [min_eq_left h']
      exact Nat.gcd_eq_left (mul_dvd_mul (pow_dvd_pow 2 h) (pow_dvd_pow 3 h'))
    · rw [min_eq_right h']
      obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le h
      obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le h'
      have co : Nat.gcd (3 ^ b) (2 ^ a) = 1 := Nat.Coprime.pow b a (by decide)
      rw [show 2 ^ i * 3 ^ (l + b) = 2 ^ i * 3 ^ l * 3 ^ b by ring,
        show 2 ^ (i + a) * 3 ^ l = 2 ^ i * 3 ^ l * 2 ^ a by ring, Nat.gcd_mul_left, co, mul_one]
  have hg : Nat.gcd (2 ^ i * 3 ^ j) (2 ^ k * 3 ^ l) = 2 ^ min i k * 3 ^ min j l := by
    rcases le_total i k with h | h
    · exact key i k j l h
    · rw [Nat.gcd_comm, key k i l j h, min_comm k, min_comm l]
  refine ⟨hg, ?_⟩
  have hm := Nat.gcd_mul_lcm (2 ^ i * 3 ^ j) (2 ^ k * 3 ^ l)
  rw [hg] at hm
  refine Nat.eq_of_mul_eq_mul_left (by positivity) (hm.trans ?_)
  calc 2 ^ i * 3 ^ j * (2 ^ k * 3 ^ l) = 2 ^ (i + k) * 3 ^ (j + l) := by ring
    _ = 2 ^ (min i k + max i k) * 3 ^ (min j l + max j l) := by rw [min_add_max, min_add_max]
    _ = _ := by ring

/-- Drill `dev.alg.laws.unique-reading.open-places/closed-under-gcd-and-lcm`. All the numbers that can be
written down are listed, and there are `3`, `4` and `9` of them. For `4`, `6`, `9` they are the numbers
`2^i 3^j` with `i, j ≤ 2`, and the six new ones are the greatest common divisors and the least common
multiples of two of the given ones. -/
theorem closed_under_gcd_and_lcm :
    ((written {3, 6, 12}).ncard = 3 ∧ (written {4, 6}).ncard = 4 ∧ (written {4, 6, 9}).ncard = 9) ∧
    (written {3, 6, 12} = {3, 6, 12} ∧ 3 ∣ 6 ∧ 6 ∣ 12) ∧
    (written {4, 6} = {4, 6, 2, 12} ∧ Nat.gcd 4 6 = 2 ∧ Nat.lcm 4 6 = 12) ∧
    (written {4, 6, 9} = {4, 6, 9, 2, 1, 3, 12, 36, 18} ∧
      written {4, 6, 9} = {n | ∃ i ≤ 2, ∃ j ≤ 2, n = 2 ^ i * 3 ^ j} ∧
      (4 = 2 ^ 2 ∧ 6 = 2 * 3 ∧ 9 = 3 ^ 2) ∧
      (Nat.gcd 4 6 = 2 ∧ Nat.gcd 4 9 = 1 ∧ Nat.gcd 6 9 = 3) ∧
      (Nat.lcm 4 6 = 12 ∧ Nat.lcm 4 9 = 36 ∧ Nat.lcm 6 9 = 18)) ∧
    (∀ i j k l : ℕ, Nat.gcd (2 ^ i * 3 ^ j) (2 ^ k * 3 ^ l) = 2 ^ min i k * 3 ^ min j l ∧
      Nat.lcm (2 ^ i * 3 ^ j) (2 ^ k * 3 ^ l) = 2 ^ max i k * 3 ^ max j l) := by
  have e1 : written {3, 6, 12} = (({3, 6, 12} : Finset ℕ) : Set ℕ) := by
    refine Set.Subset.antisymm (written_le (by simp) ?_) ?_
    · simp only [Finset.mem_coe]
      decide
    · intro n hn
      exact written_start (by simpa using hn)
  have e2 : written {4, 6} = (({4, 6, 2, 12} : Finset ℕ) : Set ℕ) := by
    have h4 : 4 ∈ written {4, 6} := written_start (by simp)
    have h6 : 6 ∈ written {4, 6} := written_start (by simp)
    refine Set.Subset.antisymm (written_le (by intro n; simp; tauto) ?_) ?_
    · simp only [Finset.mem_coe]
      decide
    · intro n hn
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hn
      rcases hn with rfl | rfl | rfl | rfl
      · exact h4
      · exact h6
      · exact written_gcd h4 h6
      · exact written_lcm h4 h6
  have e3 : written {4, 6, 9} = (({4, 6, 9, 2, 1, 3, 12, 36, 18} : Finset ℕ) : Set ℕ) := by
    have h4 : 4 ∈ written {4, 6, 9} := written_start (by simp)
    have h6 : 6 ∈ written {4, 6, 9} := written_start (by simp)
    have h9 : 9 ∈ written {4, 6, 9} := written_start (by simp)
    refine Set.Subset.antisymm (written_le (by intro n; simp; tauto) ?_) ?_
    · simp only [Finset.mem_coe]
      decide
    · intro n hn
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hn
      rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h4
      · exact h6
      · exact h9
      · exact written_gcd h4 h6
      · exact written_gcd h4 h9
      · exact written_gcd h6 h9
      · exact written_lcm h4 h6
      · exact written_lcm h4 h9
      · exact written_lcm h6 h9
  refine ⟨⟨?_, ?_, ?_⟩, ⟨by simpa using e1, by decide, by decide⟩,
    ⟨by simpa using e2, by decide, by decide⟩, ⟨by simpa using e3, ?_, ⟨rfl, rfl, rfl⟩,
      ⟨by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide⟩⟩, exponents⟩
  · rw [e1, Set.ncard_coe_finset]; rfl
  · rw [e2, Set.ncard_coe_finset]; rfl
  · rw [e3, Set.ncard_coe_finset]; rfl
  · rw [e3]
    ext n
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_ofPred_eq]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      exacts [⟨2, by simp, 0, by simp, rfl⟩, ⟨1, by simp, 1, by simp, rfl⟩,
        ⟨0, by simp, 2, by simp, rfl⟩, ⟨1, by simp, 0, by simp, rfl⟩, ⟨0, by simp, 0, by simp, rfl⟩,
        ⟨0, by simp, 1, by simp, rfl⟩, ⟨2, by simp, 1, by simp, rfl⟩, ⟨2, by simp, 2, by simp, rfl⟩,
        ⟨1, by simp, 2, by simp, rfl⟩]
    · rintro ⟨i, hi, j, hj, rfl⟩
      interval_cases i <;> interval_cases j <;> simp

/-- The keys of the calculator: `+`, `·`, change of sign, `sin`, `x ↦ e^x`, and every rational
number. -/
inductive Key | add | mul | neg | sin | exp | rat (q : ℚ)

/-- The numbers of places of the keys. -/
def Key.places : Key → ℕ
  | .add => 2
  | .mul => 2
  | .neg => 1
  | .sin => 1
  | .exp => 1
  | .rat _ => 0

/-- What the keys do with real numbers. -/
noncomputable def calculator : Alg ⟨Key, Key.places⟩ where
  carrier := ℝ
  op
  | .add, a => (a (0 : Fin 2) + a (1 : Fin 2) : ℝ)
  | .mul, a => (a (0 : Fin 2) * a (1 : Fin 2) : ℝ)
  | .neg, a => (-(a (0 : Fin 1)) : ℝ)
  | .sin, a => Real.sin (a (0 : Fin 1))
  | .exp, a => Real.exp (a (0 : Fin 1))
  | .rat q, _ => (q : ℝ)

/-- The real numbers that can be reached from `r` with finitely many keys: the values at `r` of all
formulas in one variable. -/
noncomputable def reached (r : ℝ) : Set ℝ :=
  Set.range fun t : Term ⟨Key, Key.places⟩ Unit => (value (A := calculator) (fun _ => r) t : ℝ)

theorem countable_key : Countable Key := by
  let e : Key → Option (Option (Option (Option (Option ℚ)))) := fun
    | .add => none
    | .mul => some none
    | .neg => some (some none)
    | .sin => some (some (some none))
    | .exp => some (some (some (some none)))
    | .rat q => some (some (some (some (some q))))
  refine Function.Injective.countable (f := e) fun a b h => ?_
  cases a <;> cases b <;> simp_all [e]

/-- Drill `dev.alg.laws.unique-reading.open-places/one-number-for-all`. No real number `r` is such that
every real number can be reached from it. There are countably many keys and countably many formulas, so
only countably many numbers are reached from `r`, and the real numbers are not countable. So for each
`r` some number cannot be reached. The reached numbers are the smallest set that contains `r` and is
closed under the keys. -/
theorem one_number_for_all :
    (¬ ∃ r : ℝ, ∀ z : ℝ, z ∈ reached r) ∧
    (Countable Key ∧ Countable (Term ⟨Key, Key.places⟩ Unit) ∧ (∀ r, (reached r).Countable) ∧
      ¬ (Set.univ : Set ℝ).Countable) ∧
    (∀ r : ℝ, ∃ z : ℝ, z ∉ reached r) ∧
    ∀ r : ℝ, (gen (A := calculator) ({r} : Set ℝ)).set = reached r := by
  have hk := countable_key
  have ht : Countable (Term ⟨Key, Key.places⟩ Unit) := countable_terms (σ := ⟨Key, Key.places⟩) Unit
  have hr : ∀ r, (reached r).Countable := fun r => Set.countable_range _
  have hn : ∀ r : ℝ, ∃ z : ℝ, z ∉ reached r := by
    intro r
    by_contra h
    push Not at h
    exact Cardinal.not_countable_real ((hr r).mono fun z _ => h z)
  refine ⟨fun ⟨r, h⟩ => (hn r).elim fun z hz => hz (h z), ⟨hk, ht, hr, Cardinal.not_countable_real⟩,
    hn, fun r => Set.Subset.antisymm ?_ ?_⟩
  · refine gen_le (A := calculator) (evaluation (A := calculator) fun _ : Unit => r).range ?_
    rintro _ rfl
    exact ⟨.var (), rfl⟩
  · rintro _ ⟨t, rfl⟩
    exact Arche.Lessons.First.W2Laws.Values.value_mem (gen (A := calculator) ({r} : Set ℝ)) _
      (fun _ => subset_gen (A := calculator) _ rfl) t

end Arche.Drills.Items.OpenPlaces
