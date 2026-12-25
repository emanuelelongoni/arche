import Arche.Lessons.First.W1Sentences.Syntax
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# Quantifiers, their order, and what one relation sign can say

Certificates for `logic.sentences.quantifiers.proof`, `logic.sentences.false-swap.witness`,
`logic.sentences.false-substitution.witness` and `x.logic.sentences.orders.solution`, with the formulas and
the truth of `Syntax.lean`.
-/

namespace Arche.Lessons.First.W1Sentences.Quantifiers

open Arche.Lessons.First.W1Sentences.Syntax Function

universe u v w

section Quantifiers

variable {L : Language.{u, v}} {M : Type w} (S : Str L M) (a : ℕ → M) (x y : ℕ) (φ : Formula L)

/-- Step 1, `¬∀`. -/
theorem not_all : (Formula.all x φ).not.Holds S a ↔ (Formula.ex x φ.not).Holds S a := by
  constructor
  · intro h
    by_contra hne
    refine h fun m => ?_
    by_contra hm
    exact hne ⟨m, hm⟩
  · rintro ⟨m, hm⟩ h
    exact hm (h m)

/-- Step 1, `¬∃`. -/
theorem not_ex : (Formula.ex x φ).not.Holds S a ↔ (Formula.all x φ.not).Holds S a :=
  ⟨fun h m hm => h ⟨m, hm⟩, fun h ⟨m, hm⟩ => h m hm⟩

/-- Step 2: one for all gives for all one. The variables may be the same. -/
theorem ex_all [Nonempty M] (h : (Formula.ex x (.all y φ)).Holds S a) :
    (Formula.all y (.ex x φ)).Holds S a := by
  obtain ⟨m₀, h⟩ := h
  intro m
  by_cases hxy : x = y
  · subst hxy
    obtain ⟨n⟩ := ‹Nonempty M›
    have hn := h n
    rw [update_idem] at hn
    exact ⟨n, by rw [update_idem]; exact hn⟩
  · exact ⟨m₀, by rw [update_comm (Ne.symm hxy)]; exact h m⟩

/-- Step 3: the map. -/
theorem all_ex_iff : (Formula.all y (.ex x φ)).Holds S a ↔
    ∃ g : M → M, ∀ m, φ.Holds S (update (update a y m) x (g m)) := by
  constructor
  · intro h
    have hne : ∀ m, {n | φ.Holds S (update (update a y m) x n)}.Nonempty := h
    exact ⟨fun m => Classical.choose (hne m), fun m => Classical.choose_spec (hne m)⟩
  · rintro ⟨g, hg⟩ m
    exact ⟨g m, hg m⟩

/-- Step 4: the constant map. -/
theorem ex_all_iff [Nonempty M] (hxy : x ≠ y) : (Formula.ex x (.all y φ)).Holds S a ↔
    ∃ g : M → M, (∃ n, ∀ m, g m = n) ∧ ∀ m, φ.Holds S (update (update a y m) x (g m)) := by
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨fun _ => n, ⟨n, fun _ => rfl⟩, fun m => by
      rw [update_comm (Ne.symm hxy)]; exact hn m⟩
  · rintro ⟨g, ⟨n, hn⟩, hg⟩
    refine ⟨n, fun m => ?_⟩
    have := hg m
    rw [hn, update_comm (Ne.symm hxy)] at this
    exact this

/-- A formula with a row of quantifiers in front; `true` stands for `∀`, `false` for `∃`. -/
def prefixed : List (Bool × ℕ) → Formula L → Formula L
  | [], φ => φ
  | (true, x) :: l, φ => .all x (prefixed l φ)
  | (false, x) :: l, φ => .ex x (prefixed l φ)

/-- *How to deny*: exchange the quantifiers from the left to the right and deny what remains. -/
theorem deny : ∀ (l : List (Bool × ℕ)) (a : ℕ → M), (prefixed l φ).not.Holds S a ↔
    (prefixed (l.map fun q => (!q.1, q.2)) φ.not).Holds S a
  | [], _ => Iff.rfl
  | (true, x) :: l, a => (not_all S a x _).trans (exists_congr fun _ => deny l _)
  | (false, x) :: l, a => (not_ex S a x _).trans (forall_congr' fun _ => deny l _)

/-- *Quantifiers with a condition*, "not for every": the denial of `ψ → φ` is `ψ ∧ ¬ φ`. -/
theorem not_all_cond (ψ : Formula L) : (Formula.all x (ψ.imp φ)).not.Holds S a ↔
    (Formula.ex x (ψ.and φ.not)).Holds S a :=
  (not_all S a x _).trans (exists_congr fun _ => Classical.not_imp)

/-- *Quantifiers with a condition*, "there is no". -/
theorem not_ex_cond (ψ : Formula L) : (Formula.ex x (ψ.and φ)).not.Holds S a ↔
    (Formula.all x (ψ.imp φ.not)).Holds S a :=
  (not_ex S a x _).trans (forall_congr' fun _ => not_and)

end Quantifiers

/-- **logic.sentences.quantifiers.proof.** Parts (a), (b), (c), the rule for a row of quantifiers, and
the example of a bounded map, and the denial of quantifiers with a condition `ψ`. The variables may agree in (b) and are different in (c). -/
theorem quantifiers {L : Language.{u, v}} {M : Type w} [Nonempty M] (S : Str L M) (a : ℕ → M)
    (φ : Formula L) :
    -- (a)
    (∀ x, ((Formula.all x φ).not.Holds S a ↔ (Formula.ex x φ.not).Holds S a) ∧
      ((Formula.ex x φ).not.Holds S a ↔ (Formula.all x φ.not).Holds S a)) ∧
    -- (b)
    (∀ x y, (Formula.ex x (.all y φ)).Holds S a → (Formula.all y (.ex x φ)).Holds S a) ∧
    -- (c)
    (∀ x y, x ≠ y →
      ((Formula.all y (.ex x φ)).Holds S a ↔
        ∃ g : M → M, ∀ m, φ.Holds S (update (update a y m) x (g m))) ∧
      ((Formula.ex x (.all y φ)).Holds S a ↔
        ∃ g : M → M, (∃ n, ∀ m, g m = n) ∧ ∀ m, φ.Holds S (update (update a y m) x (g m)))) ∧
    -- how to deny
    (∀ l : List (Bool × ℕ), (prefixed l φ).not.Holds S a ↔
      (prefixed (l.map fun q => (!q.1, q.2)) φ.not).Holds S a) ∧
    (∀ f : ℝ → ℝ, (¬ ∃ b, ∀ x, |f x| ≤ b) ↔ ∀ b, ∃ x, |f x| > b) ∧
    -- quantifiers with a condition
    (∀ (x : ℕ) (ψ : Formula L),
      ((Formula.all x (ψ.imp φ)).not.Holds S a ↔ (Formula.ex x (ψ.and φ.not)).Holds S a) ∧
      ((Formula.ex x (ψ.and φ)).not.Holds S a ↔ (Formula.all x (ψ.imp φ.not)).Holds S a)) :=
  ⟨fun x => ⟨not_all S a x φ, not_ex S a x φ⟩, fun x y => ex_all S a x y φ,
    fun x y h => ⟨all_ex_iff S a x y φ, ex_all_iff S a x y φ h⟩, fun l => deny S φ l a,
    fun f => by simp only [not_exists, not_forall, not_le, gt_iff_lt],
    fun x ψ => ⟨not_all_cond S a x φ ψ, not_ex_cond S a x φ ψ⟩⟩

/-! ### The language with one binary relation symbol -/

/-- The relation symbols of the language: one with two places. -/
inductive LtSymbol : ℕ → Type
  | lt : LtSymbol 2

/-- The language with the one relation symbol `<`. -/
def ordLang : Language.{0, 0} := ⟨fun _ => Empty, LtSymbol⟩

/-- A set with an order as a structure for this language. -/
def ordStr (M : Type w) [LT M] : Str ordLang M where
  fn := fun f => nomatch f
  rel := fun R => match R with
    | .lt => {p | p 0 < p 1}

/-- The formula `x < y` for two variables. -/
def lt (x y : ℕ) : Formula ordLang := .rel (k := 2) LtSymbol.lt ![.var x, .var y]

/-- The formula `x = y` for two variables. -/
def same {L : Language.{u, v}} (x y : ℕ) : Formula L := .eq (.var x) (.var y)

@[simp] theorem holds_lt {M : Type w} [LT M] (a : ℕ → M) (x y : ℕ) :
    (lt x y).Holds (ordStr M) a ↔ a x < a y := Iff.rfl

@[simp] theorem holds_same {L : Language.{u, v}} {M : Type w} (S : Str L M) (a : ℕ → M) (x y : ℕ) :
    (same x y).Holds S a ↔ a x = a y := Iff.rfl

theorem free_lt (x y : ℕ) : (lt x y).free = {x, y} := by
  ext z
  simp only [lt, Formula.free, Set.mem_ofPred_eq, Fin.exists_fin_two]
  rfl

theorem free_same {L : Language.{u, v}} (x y : ℕ) : (same x y : Formula L).free = {x, y} := rfl

/-! ### For each there is one, and one for all -/

/-- **logic.sentences.false-swap.witness.** The claim is false; the two sentences in `ℕ`, with `x` and
`y` the variables `0` and `1`; the map `y ↦ y + 1`, and no constant map; `x²` is continuous and not
uniformly continuous, with the definitions written out as in the text; what the denial of uniform
continuity says for every map, and that `ε = 1` will do for `x²`. -/
theorem false_swap :
    (¬ ∀ (L : Language.{0, 0}) (M : Type) (_ : Nonempty M) (S : Str L M) (φ : Formula L) (x y : ℕ)
      (a : ℕ → M), (Formula.all y (.ex x φ)).Holds S a → (Formula.ex x (.all y φ)).Holds S a) ∧
    ((Formula.all 1 (.ex 0 (lt 1 0))).free = ∅ ∧ (Formula.ex 0 (.all 1 (lt 1 0))).free = ∅ ∧
      ∀ a, (Formula.all 1 (.ex 0 (lt 1 0))).Holds (ordStr ℕ) a ∧
        ¬ (Formula.ex 0 (.all 1 (lt 1 0))).Holds (ordStr ℕ) a) ∧
    ((∀ y : ℕ, y < y + 1) ∧ ¬ ∃ g : ℕ → ℕ, (∃ n, ∀ y, g y = n) ∧ ∀ y, y < g y) ∧
    (∀ x : ℝ, ∀ ε > 0, ∃ δ > 0, ∀ y : ℝ, |x - y| < δ → |x ^ 2 - y ^ 2| < ε) ∧
    (¬ ∀ ε > 0, ∃ δ > 0, ∀ x y : ℝ, |x - y| < δ → |x ^ 2 - y ^ 2| < ε) ∧
    -- what was denied
    (∀ f : ℝ → ℝ, (¬ ∀ ε > 0, ∃ δ > 0, ∀ x y : ℝ, |x - y| < δ → |f x - f y| < ε) ↔
      ∃ ε > 0, ∀ δ > 0, ∃ x y : ℝ, |x - y| < δ ∧ |f x - f y| ≥ ε) ∧
    ∀ δ > 0, ∃ x y : ℝ, |x - y| < δ ∧ |x ^ 2 - y ^ 2| ≥ 1 := by
  have ex : ∀ a, (Formula.all 1 (.ex 0 (lt 1 0))).Holds (ordStr ℕ) a ∧
      ¬ (Formula.ex 0 (.all 1 (lt 1 0))).Holds (ordStr ℕ) a := by
    refine fun a => ⟨fun m => ⟨m + 1, ?_⟩, ?_⟩
    · simp
    · rintro ⟨m, hm⟩
      have := hm m
      simp at this
  have one : ∀ δ > 0, ∃ x y : ℝ, |x - y| < δ ∧ |x ^ 2 - y ^ 2| ≥ 1 := by
    -- `x = 1/δ` and `y = x + δ/2`
    intro δ hδ
    refine ⟨1 / δ, 1 / δ + δ / 2, ?_, ?_⟩
    · rw [sub_add_cancel_left, abs_neg, abs_of_pos (by positivity)]; linarith
    · have e : (1 / δ) ^ 2 - (1 / δ + δ / 2) ^ 2 = -(δ * (1 / δ) + δ ^ 2 / 4) := by ring
      have e' : δ * (1 / δ) = 1 := by field_simp
      rw [e, e', abs_neg, abs_of_pos (by positivity)]
      have : 0 < δ ^ 2 := by positivity
      linarith
  refine ⟨fun h => ?_, ⟨?_, ?_, ex⟩, ⟨fun y => Nat.lt_succ_self y, ?_⟩, fun x ε hε => ?_, fun h => ?_,
    fun f => ?_, one⟩
  · exact (ex fun _ => 0).2 (h _ ℕ ⟨0⟩ _ _ _ _ _ (ex fun _ => 0).1)
  · ext z; simp only [Formula.free, free_lt]; simp
  · ext z; simp only [Formula.free, free_lt]; simp
  · rintro ⟨g, ⟨n, hn⟩, hg⟩
    have := hg n
    rw [hn] at this
    exact lt_irrefl _ this
  · -- `|x² - y²| = |x - y| |x + y|`, and `|x + y| ≤ 2|x| + 1` if `|x - y| < 1`
    have hc : 0 < 2 * |x| + 1 := by positivity
    refine ⟨min 1 (ε / (2 * |x| + 1)), by positivity, fun y hy => ?_⟩
    have h1 : |x - y| < 1 := hy.trans_le (min_le_left _ _)
    have h2 : |x - y| < ε / (2 * |x| + 1) := hy.trans_le (min_le_right _ _)
    have h3 : |x + y| ≤ 2 * |x| + 1 := by
      have e : x + y = 2 * x - (x - y) := by ring
      calc |x + y| ≤ |2 * x| + |x - y| := by rw [e]; exact abs_sub _ _
        _ ≤ 2 * |x| + 1 := by rw [abs_mul, abs_two]; linarith
    calc |x ^ 2 - y ^ 2| = |x - y| * |x + y| := by rw [← abs_mul]; congr 1; ring
      _ ≤ |x - y| * (2 * |x| + 1) := by gcongr
      _ < ε := (lt_div_iff₀ hc).1 h2
  · obtain ⟨δ, hδ, h⟩ := h 1 one_pos
    obtain ⟨x, y, h1, h2⟩ := one δ hδ
    exact absurd (h x y h1) (not_lt.2 h2)
  · simp only [not_forall, not_exists, not_and, not_lt, exists_prop, ge_iff_le, gt_iff_lt]

/-! ### A caught variable -/

/-- The language without symbols. -/
def noSymbols : Language.{0, 0} := ⟨fun _ => Empty, fun _ => Empty⟩

/-- `{0, 1}` as a structure for the language without symbols. -/
def two : Str noSymbols (Fin 2) := ⟨fun f => (nomatch f), fun R => (nomatch R)⟩

/-- `∃ y, ¬ y = x`, for two variables `y` and `x`. -/
def other (y x : ℕ) : Formula noSymbols := .ex y (same y x).not

/-- **logic.sentences.false-substitution.witness.** With `x`, `y`, `z` the variables `0`, `1`, `2`: the
claim is false; the example; `y` is not free for `x`; the integrals; the bound variable renamed. -/
theorem false_substitution :
    (¬ ∀ (L : Language.{0, 0}) (M : Type) (_ : Nonempty M) (S : Str L M) (φ : Formula L) (x : ℕ),
      (∀ a, (Formula.all x φ).Holds S a) → ∀ (t : Term L) (a : ℕ → M), (φ.subst x t).Holds S a) ∧
    -- the example
    ((∀ a, (Formula.all 0 (other 1 0)).Holds two a) ∧
      (other 1 0).subst 0 (.var 1) = .ex 1 (same 1 1).not ∧
      ∀ a, ¬ ((other 1 0).subst 0 (.var 1)).Holds two a) ∧
    ¬ (other 1 0).FreeFor 0 (.var 1) ∧
    -- the integrals
    ((∀ x : ℝ, ∫ y in (0 : ℝ)..1, (x + y) = x + 1 / 2) ∧ ∫ y in (0 : ℝ)..1, (y + y) = 1) ∧
    -- the way out
    ((∀ a, (other 2 0).Holds two a ↔ (other 1 0).Holds two a) ∧
      (other 2 0).FreeFor 0 (.var 1) ∧ (other 2 0).subst 0 (.var 1) = other 2 1 ∧
      ∀ a, (other 2 1).Holds two a) := by
  have key : ∀ (y x : ℕ), y ≠ x → ∀ a, (other y x).Holds two a := by
    intro y x hyx a
    have h2 : ∀ m : Fin 2, ∃ n : Fin 2, n ≠ m := by decide
    obtain ⟨n, hn⟩ := h2 (a x)
    refine ⟨n, fun h => hn ?_⟩
    simpa [hyx.symm] using h
  have h1 : ∀ a, (Formula.all 0 (other 1 0)).Holds two a := fun a m => key 1 0 (by decide) _
  have h2 : (other 1 0).subst 0 (.var 1) = .ex 1 (same 1 1).not := rfl
  have h3 : ∀ a, ¬ ((other 1 0).subst 0 (.var 1)).Holds two a := by
    rintro a ⟨m, hm⟩
    exact hm rfl
  refine ⟨fun h => h3 (fun _ => 0) (h _ _ ⟨0⟩ _ _ _ h1 _ _), ⟨h1, h2, h3⟩, fun h => ?_,
    ⟨fun x => ?_, ?_⟩, fun a => ⟨fun _ => key 1 0 (by decide) a, fun _ => key 2 0 (by decide) a⟩,
    ?_, rfl, key 2 1 (by decide)⟩
  · refine (h ?_).1 rfl
    simp [same, Formula.not, Formula.free, Term.vars]
  · rw [intervalIntegral.integral_add (by simp) (by simp)]
    simp
  · rw [intervalIntegral.integral_add (by simp) (by simp)]
    simp
    norm_num
  · intro _
    exact ⟨by simp [Term.vars], trivial, trivial⟩

/-! ### Next, between and first

The variables `x, y, z, w, u` are `0, 1, 2, 3, 4`. -/

/-- `N(x, y)`, "`y` is next after `x`", with the bound variable `b`: `x < y ∧ ¬ ∃ b (x < b ∧ b < y)`. -/
def next (b x y : ℕ) : Formula ordLang := (lt x y).and (Formula.ex b ((lt x b).and (lt b y))).not

/-- `∃ x ∀ y (x = y ∨ x < y)`. -/
def hasLeast : Formula ordLang := .ex 0 (.all 1 ((same 0 1).or (lt 0 1)))

/-- `∀ x ∃ y N(x, y)`. -/
def hasNext : Formula ordLang := .all 0 (.ex 1 (next 4 0 1))

/-- `∀ x ∀ y (x < y → ∃ z (x < z ∧ z < y))`. -/
def isDense : Formula ordLang :=
  .all 0 (.all 1 ((lt 0 1).imp (.ex 2 ((lt 0 2).and (lt 2 1)))))

/-- `∃ y ∃ z (¬ ∃ w w < z ∧ N(z, y) ∧ N(y, x))`, where `N` has the bound variable `b`. -/
def isTwo (b : ℕ) : Formula ordLang :=
  .ex 1 (.ex 2 (((Formula.ex 3 (lt 3 2)).not.and (next b 2 1)).and (next b 1 0)))

/-- `∃ x ∃ y (¬ x = y ∧ ∀ z (z = x ∨ z = y))`. -/
def exactlyTwo {L : Language.{u, v}} : Formula L :=
  .ex 0 (.ex 1 ((same 0 1).not.and (.all 2 ((same 2 0).or (same 2 1)))))

/-- `∃ x ∃ y ∃ z (¬ x = y ∧ ¬ x = z ∧ ¬ y = z)`. -/
def atLeastThree {L : Language.{u, v}} : Formula L :=
  .ex 0 (.ex 1 (.ex 2 (((same 0 1).not.and (same 0 2).not).and (same 1 2).not)))

theorem holds_not {L : Language.{u, v}} {M : Type w} (S : Str L M) (a : ℕ → M) (φ : Formula L) :
    φ.not.Holds S a ↔ ¬ φ.Holds S a := Iff.rfl

section Meaning

variable {M : Type w} [LinearOrder M] (a : ℕ → M)

/-- `N` says "larger with nothing in between", if the bound variable is a new one. -/
theorem holds_next {b x y : ℕ} (hx : x ≠ b) (hy : y ≠ b) :
    (next b x y).Holds (ordStr M) a ↔ a x < a y ∧ ¬ ∃ c, a x < c ∧ c < a y := by
  simp [next, Formula.Holds, holds_not, hx, hy]

theorem holds_hasLeast : hasLeast.Holds (ordStr M) a ↔ ∃ x : M, ∀ y, x ≤ y := by
  simp [hasLeast, Formula.Holds, le_iff_eq_or_lt]

theorem holds_hasNext : hasNext.Holds (ordStr M) a ↔
    ∀ x : M, ∃ y, x < y ∧ ¬ ∃ c, x < c ∧ c < y := by
  simp only [hasNext, Formula.Holds, holds_next _ (show 0 ≠ 4 by decide) (show 1 ≠ 4 by decide)]
  simp

/-- The sentence speaks of `x < y`; in a linear order this is enough for any two different elements. -/
theorem holds_isDense : isDense.Holds (ordStr M) a ↔
    ∀ x y : M, x ≠ y → ∃ z, (x < z ∧ z < y) ∨ (y < z ∧ z < x) := by
  have h : isDense.Holds (ordStr M) a ↔ ∀ x y : M, x < y → ∃ z, x < z ∧ z < y := by
    simp [isDense, Formula.Holds]
  rw [h]
  constructor
  · intro h x y hxy
    rcases lt_or_gt_of_ne hxy with h' | h'
    · obtain ⟨z, hz⟩ := h x y h'
      exact ⟨z, .inl hz⟩
    · obtain ⟨z, hz⟩ := h y x h'
      exact ⟨z, .inr hz⟩
  · intro h x y hxy
    obtain ⟨z, hz | hz⟩ := h x y hxy.ne
    · exact ⟨z, hz⟩
    · exact absurd (hz.1.trans hz.2) hxy.not_gt

end Meaning

/-- Step 1: the table. -/
theorem table :
    ((∀ a, hasLeast.Holds (ordStr ℕ) a) ∧ (∀ a, ¬ hasLeast.Holds (ordStr ℤ) a) ∧
      ∀ a, ¬ hasLeast.Holds (ordStr ℚ) a) ∧
    ((∀ a, hasNext.Holds (ordStr ℕ) a) ∧ (∀ a, hasNext.Holds (ordStr ℤ) a) ∧
      ∀ a, ¬ hasNext.Holds (ordStr ℚ) a) ∧
    ((∀ a, ¬ isDense.Holds (ordStr ℕ) a) ∧ (∀ a, ¬ isDense.Holds (ordStr ℤ) a) ∧
      ∀ a, isDense.Holds (ordStr ℚ) a) := by
  have mid : ∀ x y : ℚ, x < y → x < (x + y) / 2 ∧ (x + y) / 2 < y := fun x y h =>
    ⟨by linarith, by linarith⟩
  simp only [holds_hasLeast, holds_hasNext, holds_isDense]
  refine ⟨⟨fun _ => ⟨0, Nat.zero_le⟩, fun _ ⟨x, h⟩ => ?_, fun _ ⟨x, h⟩ => ?_⟩,
    ⟨fun _ x => ⟨x + 1, ?_⟩, fun _ x => ⟨x + 1, ?_⟩, fun _ h => ?_⟩,
    ⟨fun _ h => ?_, fun _ h => ?_, fun _ x y hxy => ?_⟩⟩
  · have := h (x - 1); omega
  · have := h (x - 1); linarith
  · exact ⟨by omega, fun ⟨c, h1, h2⟩ => by omega⟩
  · exact ⟨by omega, fun ⟨c, h1, h2⟩ => by omega⟩
  · obtain ⟨y, h1, h2⟩ := h 0
    exact h2 ⟨_, mid 0 y h1⟩
  · obtain ⟨z, hz⟩ := h 0 1 (by decide); omega
  · obtain ⟨z, hz⟩ := h 0 1 (by decide); omega
  · rcases lt_or_gt_of_ne hxy with h | h
    · exact ⟨_, .inl (mid x y h)⟩
    · exact ⟨_, .inr (mid y x h)⟩

/-- In `ℕ`, "next after `m`" is `m + 1`. -/
theorem next_nat (m n : ℕ) : (m < n ∧ ¬ ∃ c, m < c ∧ c < n) ↔ n = m + 1 := by
  constructor
  · rintro ⟨h, h'⟩
    by_contra hne
    exact h' ⟨m + 1, by omega, by omega⟩
  · rintro rfl
    exact ⟨by omega, fun ⟨c, h1, h2⟩ => by omega⟩

/-- Step 2: the number two, if `N` is used with a bound variable `u` that is not in use. -/
theorem holds_isTwo (a : ℕ → ℕ) : (isTwo 4).Holds (ordStr ℕ) a ↔ a 0 = 2 := by
  have h : (isTwo 4).Holds (ordStr ℕ) a ↔ ∃ y z, ((¬ ∃ w, w < z) ∧ (z < y ∧ ¬ ∃ c, z < c ∧ c < y)) ∧
      (y < a 0 ∧ ¬ ∃ c, y < c ∧ c < a 0) := Iff.rfl
  simp only [h, next_nat]
  constructor
  · rintro ⟨y, z, ⟨hz, hy⟩, hx⟩
    have : z = 0 := by
      by_contra h
      exact hz ⟨0, by omega⟩
    omega
  · intro h
    exact ⟨1, 0, ⟨fun ⟨m, hm⟩ => by omega, rfl⟩, by omega⟩

/-- `N(z, y)` is `N(x, y)` with `z` inserted for `x`. With the bound variable `u` nothing is caught. With
the bound variable `z` the inner part becomes `¬ ∃ z (z < z ∧ z < y)`, which is always true. -/
theorem inserted :
    (next 4 0 1).subst 0 (.var 2) = next 4 2 1 ∧
      (next 2 0 1).subst 0 (.var 2) = (lt 2 1).and (Formula.ex 2 ((lt 2 2).and (lt 2 1))).not ∧
      ∀ a, (Formula.ex 2 ((lt 2 2).and (lt 2 1))).not.Holds (ordStr ℕ) a := by
  have h : ∀ x y : ℕ, (lt x y).subst 0 (.var 2) =
      lt (if x = 0 then 2 else x) (if y = 0 then 2 else y) := by
    intro x y
    simp only [lt, Formula.subst]
    congr 1
    funext i
    fin_cases i <;> simp [Term.subst] <;> split <;> rfl
  refine ⟨?_, ?_, fun a ⟨m, hm, _⟩ => lt_irrefl m hm⟩ <;>
    simp [next, Formula.subst, Formula.not, h]

/-- What the remark in (c) avoids. If the bound variable of `N` were `z`, it
would catch the `z` of `N(z, y)`, and the formula would be true for every number from `2` on. -/
theorem holds_isTwo_caught (a : ℕ → ℕ) : (isTwo 2).Holds (ordStr ℕ) a ↔ 2 ≤ a 0 := by
  have h : (isTwo 2).Holds (ordStr ℕ) a ↔ ∃ y z, ((¬ ∃ w, w < z) ∧ (z < y ∧ ¬ ∃ c, c < c ∧ c < y)) ∧
      (y < a 0 ∧ ¬ ∃ c, y < c ∧ c < a 0) := Iff.rfl
  simp only [h, next_nat]
  constructor
  · rintro ⟨y, z, ⟨-, hy, -⟩, hx⟩
    omega
  · intro h
    exact ⟨a 0 - 1, 0, ⟨fun ⟨m, hm⟩ => by omega, by omega, fun ⟨c, h1, _⟩ => by omega⟩, by omega⟩

/-- Step 3, exactly two elements, in every structure for every language. -/
theorem holds_exactlyTwo {L : Language.{u, v}} {M : Type w} (S : Str L M) (a : ℕ → M) :
    exactlyTwo.Holds S a ↔ Nat.card M = 2 := by
  have h : exactlyTwo.Holds S a ↔ ∃ x y : M, x ≠ y ∧ ∀ z, z = x ∨ z = y := by
    simp [exactlyTwo, Formula.Holds, holds_not]
  rw [h, Nat.card_eq_two_iff]
  refine exists_congr fun x => exists_congr fun y => and_congr_right fun _ => ?_
  simp [Set.eq_univ_iff_forall]

/-- Step 3, at least three elements: `{0, 1, 2}` can be mapped injectively. -/
theorem holds_atLeastThree {L : Language.{u, v}} {M : Type w} (S : Str L M) (a : ℕ → M) :
    atLeastThree.Holds S a ↔ ∃ f : Fin 3 → M, Injective f := by
  have h : atLeastThree.Holds S a ↔ ∃ x y z : M, (x ≠ y ∧ x ≠ z) ∧ y ≠ z := by
    simp [atLeastThree, Formula.Holds, holds_not]
  rw [h]
  constructor
  · rintro ⟨x, y, z, ⟨h1, h2⟩, h3⟩
    refine ⟨![x, y, z], fun i j hij => ?_⟩
    fin_cases i <;> fin_cases j <;> simp_all
  · rintro ⟨f, hf⟩
    exact ⟨f 0, f 1, f 2, ⟨hf.ne (by decide), hf.ne (by decide)⟩, hf.ne (by decide)⟩

/-- **x.logic.sentences.orders.solution.** (a) The three formulas are sentences and say in every linear
order what they should; (b) the table for `ℕ`, `ℤ`, `ℚ`; (c) a formula with the one free variable `x`
that is true in `ℕ` exactly for `2`, and why its bound variable is `u`; (d) two sentences that count, in every structure. -/
theorem orders :
    -- (a)
    ((hasLeast.free = ∅ ∧ hasNext.free = ∅ ∧ isDense.free = ∅) ∧
      ∀ (M : Type w) [LinearOrder M] (a : ℕ → M),
        (hasLeast.Holds (ordStr M) a ↔ ∃ x : M, ∀ y, x ≤ y) ∧
        (hasNext.Holds (ordStr M) a ↔ ∀ x : M, ∃ y, x < y ∧ ¬ ∃ c, x < c ∧ c < y) ∧
        (isDense.Holds (ordStr M) a ↔
          ∀ x y : M, x ≠ y → ∃ z, (x < z ∧ z < y) ∨ (y < z ∧ z < x))) ∧
    -- (b)
    (((∀ a, hasLeast.Holds (ordStr ℕ) a) ∧ (∀ a, ¬ hasLeast.Holds (ordStr ℤ) a) ∧
        ∀ a, ¬ hasLeast.Holds (ordStr ℚ) a) ∧
      ((∀ a, hasNext.Holds (ordStr ℕ) a) ∧ (∀ a, hasNext.Holds (ordStr ℤ) a) ∧
        ∀ a, ¬ hasNext.Holds (ordStr ℚ) a) ∧
      ((∀ a, ¬ isDense.Holds (ordStr ℕ) a) ∧ (∀ a, ¬ isDense.Holds (ordStr ℤ) a) ∧
        ∀ a, isDense.Holds (ordStr ℚ) a)) ∧
    -- (c)
    ((isTwo 4).free = {0} ∧ (∀ a, (isTwo 4).Holds (ordStr ℕ) a ↔ a 0 = 2) ∧
      (next 4 0 1).subst 0 (.var 2) = next 4 2 1 ∧
      (next 2 0 1).subst 0 (.var 2) = (lt 2 1).and (Formula.ex 2 ((lt 2 2).and (lt 2 1))).not ∧
      ∀ a, (Formula.ex 2 ((lt 2 2).and (lt 2 1))).not.Holds (ordStr ℕ) a) ∧
    -- (d)
    (∀ L : Language.{u, v}, (exactlyTwo : Formula L).free = ∅ ∧ (atLeastThree : Formula L).free = ∅ ∧
      ∀ (M : Type w) (S : Str L M) (a : ℕ → M),
        (exactlyTwo.Holds S a ↔ Nat.card M = 2) ∧
        (atLeastThree.Holds S a ↔ ∃ f : Fin 3 → M, Injective f)) := by
  refine ⟨⟨⟨?_, ?_, ?_⟩, fun M _ a => ⟨holds_hasLeast a, holds_hasNext a, holds_isDense a⟩⟩, table,
    ⟨?_, holds_isTwo, inserted⟩, fun L => ⟨?_, ?_, fun M S a => ⟨holds_exactlyTwo S a, holds_atLeastThree S a⟩⟩⟩
  all_goals
    ext n
    simp only [hasLeast, hasNext, isDense, isTwo, exactlyTwo, atLeastThree, next, Formula.not,
      Formula.free, free_lt, free_same, Set.mem_sdiff, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff, Set.mem_empty_iff_false]
    rcases n with _ | _ | _ | _ | _ | n <;> simp

end Arche.Lessons.First.W1Sentences.Quantifiers
