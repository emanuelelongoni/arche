import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.AlwaysAwake

/-!
Certificates for the drills of
`library/drills/dev.logic.sentences.quantifiers.always-awake.yaml`.

The options are written with the quantifiers of Lean, in the order of the drill. "Is a denial of `S`"
means "is equivalent to `¬ S`". A quantifier over the numbers `1, …, n` is a quantifier over
`Finset.Icc 1 n`.
-/

/-- From "one for all" follows "one for each", for any two sets and any statement. -/
theorem swap {X Y : Type*} {W : X → Y → Prop} (h : ∃ x, ∀ y, W x y) : ∀ y, ∃ x, W x y :=
  let ⟨x, hx⟩ := h
  fun y => ⟨x, hx y⟩

/-! ### Which of them is true? -/

/-- Drill `dev.logic.sentences.quantifiers.always-awake/sum-is-five`. Over `1, 2, 3, 4` the options
0, 2 and 3 are true, 1 and 4 are false. Then the reasons: `5 - x` is again one of the four and is the
only `y` with `x + y = 5`; no `y` serves for both `x = 1` and `x = 2`; `1` and `4` are a pair for
option 3, and `x = y = 1` is a counterexample to option 4. -/
theorem sum_is_five :
    ((∀ x ∈ Finset.Icc 1 4, ∃ y ∈ Finset.Icc 1 4, x + y = 5) ∧
      (¬ ∃ y ∈ Finset.Icc 1 4, ∀ x ∈ Finset.Icc 1 4, x + y = 5) ∧
      (∀ y ∈ Finset.Icc 1 4, ∃ x ∈ Finset.Icc 1 4, x + y = 5) ∧
      (∃ x ∈ Finset.Icc 1 4, ∃ y ∈ Finset.Icc 1 4, x + y = 5) ∧
      ¬ ∀ x ∈ Finset.Icc 1 4, ∀ y ∈ Finset.Icc 1 4, x + y = 5) ∧
    (∀ x ∈ Finset.Icc 1 4, 5 - x ∈ Finset.Icc 1 4 ∧
      ∀ y ∈ Finset.Icc 1 4, x + y = 5 ↔ y = 5 - x) ∧
    (¬ ∃ y : ℕ, 1 + y = 5 ∧ 2 + y = 5) ∧
    1 + 4 = 5 ∧ 1 + 1 ≠ 5 := by
  refine ⟨by decide, by decide, ?_, by norm_num, by norm_num⟩
  rintro ⟨y, h₁, h₂⟩
  omega

/-- Drill `dev.logic.sentences.quantifiers.always-awake/at-most`. In the natural numbers the options 0,
2 and 3 are true and 1 is false. Then the reasons: `y = x` serves in option 0; a `y` as in option 1
would be a largest number, and every `y` has the larger number `y + 1`; `x = 0` serves for every `y`;
and option 2 implies option 3, for any statement in place of `x ≤ y`. -/
theorem at_most :
    ((∀ x : ℕ, ∃ y : ℕ, x ≤ y) ∧
      (¬ ∃ y : ℕ, ∀ x : ℕ, x ≤ y) ∧
      (∃ x : ℕ, ∀ y : ℕ, x ≤ y) ∧
      ∀ y : ℕ, ∃ x : ℕ, x ≤ y) ∧
    (∀ x : ℕ, x ≤ x) ∧ (∀ y : ℕ, y < y + 1) ∧ (∀ y : ℕ, 0 ≤ y) ∧
    ∀ W : ℕ → ℕ → Prop, (∃ x, ∀ y, W x y) → ∀ y, ∃ x, W x y := by
  refine ⟨⟨fun x => ⟨x, le_rfl⟩, ?_, ⟨0, Nat.zero_le⟩, fun y => ⟨0, y.zero_le⟩⟩, fun _ => le_rfl,
    Nat.lt_succ_self, Nat.zero_le, fun _ => swap⟩
  rintro ⟨y, h⟩
  have := h (y + 1)
  omega

/-! ### Find the map -/

/-- The map `g` gives for every real `y` a suitable `x = g y`: one with `x > y` and `x > 0`. -/
def Serves (g : ℝ → ℝ) : Prop := ∀ y, g y > y ∧ g y > 0

/-- Drill `dev.logic.sentences.quantifiers.always-awake/which-map-serves`. The sentence is true, the
maps 1 and 2 serve for every `y`, and 0, 3 and 4 do not. Then the calculations of the explanation. -/
theorem which_map_serves :
    (∀ y : ℝ, ∃ x : ℝ, x > y ∧ x > 0) ∧
    (¬ Serves (fun y => y + 1) ∧
      Serves (fun y => |y| + 1) ∧
      Serves (fun y => y ^ 2 + 1) ∧
      ¬ Serves (fun y => 2 * y) ∧
      ¬ Serves (fun _ => 10)) ∧
    (∀ y : ℝ, y ^ 2 + 1 - y = (y - 1 / 2) ^ 2 + 3 / 4 ∧ (y - 1 / 2) ^ 2 + 3 / 4 > 0) ∧
    ((-5 : ℝ) + 1 = -4 ∧ ¬ (-4 : ℝ) > 0 ∧ 2 * (-5 : ℝ) = -10 ∧ ¬ (-10 : ℝ) > 0 ∧
      ¬ (10 : ℝ) > 10) := by
  have h₁ : Serves (fun y => |y| + 1) := fun y =>
    ⟨by linarith [le_abs_self y], by linarith [abs_nonneg y]⟩
  refine ⟨fun y => ⟨_, h₁ y⟩, ⟨fun h => ?_, h₁, fun y => ⟨?_, ?_⟩, fun h => ?_, fun h => ?_⟩,
    fun y => ⟨by ring, by positivity⟩, by norm_num⟩
  · have := (h (-5)).2
    norm_num at this
  · nlinarith [sq_nonneg (y - 1 / 2)]
  · positivity
  · have := (h (-5)).2
    norm_num at this
  · have := (h 10).1
    norm_num at this

/-- Drill `dev.logic.sentences.quantifiers.always-awake/one-serves-all`. For all five statements
`∀ y, ∃ x` is true. For 0, 2 and 4 also `∃ x, ∀ y` is true, and for 1 and 3 it is false. Then the
reasons: `x = 0` serves for every `y` in 0, 2 and 4, and in 1 `x` must be `-y`. -/
theorem one_serves_all :
    ((∀ y : ℝ, ∃ x : ℝ, x * y = 0) ∧ (∀ y : ℝ, ∃ x : ℝ, x + y = 0) ∧
      (∀ y : ℝ, ∃ x : ℝ, x ≤ y ^ 2) ∧ (∀ y : ℝ, ∃ x : ℝ, x > y) ∧
      ∀ y : ℝ, ∃ x : ℝ, x + y = y) ∧
    ((∃ x : ℝ, ∀ y : ℝ, x * y = 0) ∧ (¬ ∃ x : ℝ, ∀ y : ℝ, x + y = 0) ∧
      (∃ x : ℝ, ∀ y : ℝ, x ≤ y ^ 2) ∧ (¬ ∃ x : ℝ, ∀ y : ℝ, x > y) ∧
      ∃ x : ℝ, ∀ y : ℝ, x + y = y) ∧
    (∀ y : ℝ, 0 * y = 0 ∧ 0 ≤ y ^ 2 ∧ 0 + y = y) ∧
    ∀ x y : ℝ, x + y = 0 ↔ x = -y := by
  have h₀ : ∃ x : ℝ, ∀ y : ℝ, x * y = 0 := ⟨0, zero_mul⟩
  have h₂ : ∃ x : ℝ, ∀ y : ℝ, x ≤ y ^ 2 := ⟨0, sq_nonneg⟩
  have h₄ : ∃ x : ℝ, ∀ y : ℝ, x + y = y := ⟨0, zero_add⟩
  refine ⟨⟨swap h₀, fun y => ⟨-y, neg_add_cancel y⟩, swap h₂, fun y => ⟨y + 1, lt_add_one y⟩,
    swap h₄⟩, ⟨h₀, ?_, h₂, ?_, h₄⟩, fun y => ⟨zero_mul y, sq_nonneg y, zero_add y⟩,
    fun x y => eq_neg_iff_add_eq_zero.symm⟩
  · rintro ⟨x, h⟩
    linarith [h 1, h 2]
  · rintro ⟨x, h⟩
    exact lt_irrefl x (h x)

/-! ### Say the opposite -/

/-- Drill `dev.logic.sentences.quantifiers.always-awake/deny-from-some-place-on`. For every sequence
option 1 says the same as the denial. Each other option differs from the denial for some sequence.
Moreover options 0 and 3 imply the denial and so say too much, option 3 says that no number is `0`,
and option 2 is false for every sequence, since there is no `n < 0`. -/
theorem deny_from_some_place_on :
    (∀ a : ℕ → ℝ, (¬ ∃ N, ∀ n ≥ N, a n = 0) ↔ ∀ N, ∃ n ≥ N, a n ≠ 0) ∧
    (¬ ∀ a : ℕ → ℝ, (¬ ∃ N, ∀ n ≥ N, a n = 0) ↔ ∃ N, ∀ n ≥ N, a n ≠ 0) ∧
    (¬ ∀ a : ℕ → ℝ, (¬ ∃ N, ∀ n ≥ N, a n = 0) ↔ ∀ N, ∃ n < N, a n ≠ 0) ∧
    (¬ ∀ a : ℕ → ℝ, (¬ ∃ N, ∀ n ≥ N, a n = 0) ↔ ∀ N, ∀ n ≥ N, a n ≠ 0) ∧
    (∀ a : ℕ → ℝ, (∃ N, ∀ n ≥ N, a n ≠ 0) → ¬ ∃ N, ∀ n ≥ N, a n = 0) ∧
    (∀ a : ℕ → ℝ, (∀ N, ∀ n ≥ N, a n ≠ 0) → ¬ ∃ N, ∀ n ≥ N, a n = 0) ∧
    (∀ a : ℕ → ℝ, (∀ N, ∀ n ≥ N, a n ≠ 0) ↔ ∀ n, a n ≠ 0) ∧
    ∀ a : ℕ → ℝ, ¬ ∀ N, ∃ n < N, a n ≠ 0 := by
  -- the sequence `0, 1, 0, 1, …`
  let b : ℕ → ℝ := fun n => if n % 2 = 0 then 0 else 1
  have hb0 : ∀ N, b (2 * N) = 0 := fun N => by simp [b]
  have hb1 : ∀ N, b (2 * N + 1) = 1 := fun N => by simp [b, Nat.add_mod]
  have hb : ¬ ∃ N, ∀ n ≥ N, b n = 0 := by
    rintro ⟨N, h⟩
    have := h (2 * N + 1) (by omega)
    rw [hb1] at this
    exact one_ne_zero this
  have h2 : ∀ a : ℕ → ℝ, ¬ ∀ N, ∃ n < N, a n ≠ 0 := fun a h =>
    let ⟨n, hn, _⟩ := h 0
    n.not_lt_zero hn
  have h0 : ∀ a : ℕ → ℝ, (∃ N, ∀ n ≥ N, a n ≠ 0) → ¬ ∃ N, ∀ n ≥ N, a n = 0 := by
    rintro a ⟨N, h⟩ ⟨K, h'⟩
    exact h (max N K) (le_max_left _ _) (h' _ (le_max_right _ _))
  refine ⟨fun a => by push Not; rfl, fun h => ?_, fun h => h2 b ((h b).1 hb), fun h => ?_, h0,
    fun a h => h0 a ⟨0, h 0⟩, fun a => ⟨fun h n => h 0 n n.zero_le, fun h _ n _ => h n⟩, h2⟩
  · obtain ⟨N, hN⟩ := (h b).1 hb
    exact hN (2 * N) (by omega) (hb0 N)
  · exact (h b).1 hb 0 (2 * 0) (Nat.zero_le _) (hb0 0)

section Villages

variable {V : Type*} {P : V → Type*}

/-- "In every village there is somebody who knows everybody in the village." `V` is the set of the
villages, `P v` the set of the people of the village `v`, and `K v p q` says that `p` knows `q`. -/
def Claim (K : ∀ v, P v → P v → Prop) : Prop := ∀ v, ∃ p, ∀ q, K v p q

/-- Option 0: "In no village does anybody know everybody." -/
def InNoVillage (K : ∀ v, P v → P v → Prop) : Prop := ∀ v, ¬ ∃ p, ∀ q, K v p q

/-- Option 1: "There is a village in which nobody knows anybody." -/
def Strangers (K : ∀ v, P v → P v → Prop) : Prop := ∃ v, ¬ ∃ p q, K v p q

/-- Option 2: "There is a village in which everybody has somebody whom they do not know." -/
def EachMissesOne (K : ∀ v, P v → P v → Prop) : Prop := ∃ v, ∀ p, ∃ q, ¬ K v p q

/-- Option 3: "There is a village in which nobody is known by everybody." -/
def NobodyKnownByAll (K : ∀ v, P v → P v → Prop) : Prop := ∃ v, ¬ ∃ q, ∀ p, K v p q

end Villages

/-- Option 1 with "anybody else" in place of "anybody", for those who say that everybody knows
themselves. -/
def StrangersElse {V : Type*} {P : V → Type*} (K : ∀ v, P v → P v → Prop) : Prop :=
  ∃ v, ¬ ∃ p q, p ≠ q ∧ K v p q

/-- Drill `dev.logic.sentences.quantifiers.always-awake/deny-in-words`. For all villages and every
relation "knows" option 2 says the same as the denial. Options 0 (if there is a village) and 1 imply
the denial. The same holds for option 1 with "anybody else", if everybody knows themselves and each
village has at least two people. None of these is needed: there are villages, where everybody knows
themselves, for which the claim is false and all of them are false. Option 3 neither implies the denial
nor follows from it: in one village with three people nobody is known by everybody and somebody knows
everybody, and in another it is the other way round. -/
theorem deny_in_words :
    (∀ (V : Type*) (P : V → Type*) (K : ∀ v, P v → P v → Prop),
      (¬ Claim K ↔ EachMissesOne K) ∧
      (Nonempty V → InNoVillage K → ¬ Claim K) ∧
      (Strangers K → ¬ Claim K) ∧
      ((∀ v, Nontrivial (P v)) → StrangersElse K → ¬ Claim K)) ∧
    (∃ K : Fin 2 → Fin 3 → Fin 3 → Prop, (∀ v p, K v p p) ∧
      ¬ Claim K ∧ ¬ InNoVillage K ∧ ¬ Strangers K ∧ ¬ StrangersElse K) ∧
    (∃ K : Fin 1 → Fin 3 → Fin 3 → Prop, (∀ v p, K v p p) ∧
      NobodyKnownByAll K ∧ Claim K) ∧
    ∃ K : Fin 1 → Fin 3 → Fin 3 → Prop, (∀ v p, K v p p) ∧
      ¬ NobodyKnownByAll K ∧ ¬ Claim K := by
  refine ⟨fun V P K => ⟨by simp [Claim, EachMissesOne], ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rintro ⟨v⟩ h hc
    exact h v (hc v)
  · rintro ⟨v, h⟩ hc
    obtain ⟨p, hp⟩ := hc v
    exact h ⟨p, p, hp p⟩
  · rintro hn ⟨v, h⟩ hc
    obtain ⟨p, hp⟩ := hc v
    have := hn v
    obtain ⟨q, hq⟩ := exists_ne p
    exact h ⟨p, q, hq.symm, hp q⟩
  -- in village 0 everybody knows everybody, in village 1 `p` knows `p` and `p + 1`
  · refine ⟨fun v p q => v = 0 ∨ p = q ∨ q = p + 1, ?_⟩
    unfold Claim InNoVillage Strangers StrangersElse
    decide
  -- person 0 knows everybody, the others only themselves
  · refine ⟨fun _ p q => p = 0 ∨ p = q, ?_⟩
    unfold Claim NobodyKnownByAll
    decide
  -- everybody knows person 0 and themselves, and nobody else
  · refine ⟨fun _ p q => q = 0 ∨ p = q, ?_⟩
    unfold Claim NobodyKnownByAll
    decide

/-! ### Who can make sure to win? -/

/-- The numbers `1, 2, 3` from which both players choose. -/
abbrev S : Finset ℕ := Finset.Icc 1 3

/-- Drill `dev.logic.sentences.quantifiers.always-awake/sums-of-choices`. A player can make sure to win
if there is a plan that wins against all moves of the other: a plan gives a number of `S` for each
choice of the player, and it may use the moves made before. First part: the believer has such a plan in
the games 0 and 3 and has none in 1 and 2. Second part: in 1 and 2 the doubter has one. Third part: the
sentences 0 and 3 are true, 1 and 2 are false. Fourth part, the reasons: `4 - x` is one of `1, 2, 3`
and answers `x`; in game 2 at most one `z` fits; and in game 3 the believer must begin with `x = 2`. -/
theorem sums_of_choices :
    ((∃ s : ℕ → ℕ, ∀ x ∈ S, s x ∈ S ∧ x + s x = 4) ∧
      (¬ ∃ y ∈ S, ∀ x ∈ S, x + y = 4) ∧
      (¬ ∃ s : ℕ → ℕ, ∀ x ∈ S, s x ∈ S ∧ ∀ z ∈ S, x + s x + z = 6) ∧
      ∃ x ∈ S, ∃ s : ℕ → ℕ, ∀ y ∈ S, s y ∈ S ∧ x + y + s y = 6) ∧
    ((∃ t : ℕ → ℕ, ∀ y ∈ S, t y ∈ S ∧ t y + y ≠ 4) ∧
      ∃ x ∈ S, ∃ t : ℕ → ℕ, ∀ y ∈ S, t y ∈ S ∧ x + y + t y ≠ 6) ∧
    ((∀ x ∈ S, ∃ y ∈ S, x + y = 4) ∧
      (¬ ∃ y ∈ S, ∀ x ∈ S, x + y = 4) ∧
      (¬ ∀ x ∈ S, ∃ y ∈ S, ∀ z ∈ S, x + y + z = 6) ∧
      ∃ x ∈ S, ∀ y ∈ S, ∃ z ∈ S, x + y + z = 6) ∧
    (∀ x ∈ S, 4 - x ∈ S ∧ x + (4 - x) = 4 ∧ 2 + x + (4 - x) = 6) ∧
    (∀ x y z z' : ℕ, x + y + z = 6 → x + y + z' = 6 → z = z') ∧
    ∀ x ∈ S, (∀ y ∈ S, ∃ z ∈ S, x + y + z = 6) ↔ x = 2 := by
  refine ⟨⟨⟨fun x => 4 - x, by decide⟩, by decide, ?_, 2, by decide, fun y => 4 - y, by decide⟩,
    ⟨⟨fun y => if y = 1 then 1 else 3, by decide⟩, 1, by decide, fun _ => 1, by decide⟩,
    by decide, by decide, fun x y z z' h h' => by omega, by decide⟩
  rintro ⟨s, h⟩
  have h' := (h 1 (by decide)).2
  have h₁ := h' 1 (by decide)
  have h₂ := h' 2 (by decide)
  omega

end Arche.Drills.Items.AlwaysAwake
