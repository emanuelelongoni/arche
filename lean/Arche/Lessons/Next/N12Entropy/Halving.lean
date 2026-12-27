import Arche.Lessons.CodesAndInformation.Huffman

/-!
# Always halving the weight is not the best plan

The results are natural numbers in a finite set `s`, with the weights `p`. Prefix codes and best
prefix codes are those of `Arche.Lessons.CodesAndInformation.Huffman`.
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N12Entropy.Halving
open Finset
open CodesAndInformation.Huffman (Word Code Weights Prefix avg Best merged huffman)
open scoped Classical

/-! ## Plans of questions -/

/-- A plan: name a result, or ask whether the result lies in `A` and go on with the first plan after
the answer yes and with the second one after the answer no. -/
inductive Plan
  | stop (i : ℕ) : Plan
  | ask (A : Finset ℕ) (yes no : Plan) : Plan

/-- The answers that are given if the result is `x`; yes is `true`. -/
def answers : Plan → ℕ → Word
  | .stop _, _ => []
  | .ask A yes no, x => if x ∈ A then true :: answers yes x else false :: answers no x

/-- The result that is named at the end. -/
def named : Plan → ℕ → ℕ
  | .stop i, _ => i
  | .ask A yes no, x => if x ∈ A then named yes x else named no x

/-- The plan finds each result in `s`. -/
def Finds (s : Finset ℕ) (t : Plan) : Prop := ∀ x ∈ s, named t x = x

/-- The average number of questions. -/
def questions (s : Finset ℕ) (p : Weights) (t : Plan) : ℝ := avg s p (answers t)

/-- The chance of a set of results. -/
def weight (p : Weights) (s : Finset ℕ) : ℝ := ∑ i ∈ s, p i

/-- The plan names the result as soon as only one is possible. As long as at least two results are
possible, its question divides them into two sets whose chances are as nearly equal as possible. -/
def Halves (p : Weights) : Finset ℕ → Plan → Prop
  | s, .stop i => s = {i}
  | s, .ask A yes no => 2 ≤ #s ∧
      (∀ B, |weight p (s ∩ A) - weight p (s \ A)| ≤ |weight p (s ∩ B) - weight p (s \ B)|) ∧
      Halves p (s ∩ A) yes ∧ Halves p (s \ A) no

/-- If the answers for `x` begin those for `y`, then the same result is named. -/
lemma named_of_prefix (t : Plan) (x y : ℕ) (h : answers t x <+: answers t y) :
    named t x = named t y := by
  induction t with
  | stop i => rfl
  | ask A yes no ihy ihn =>
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;>
      simp only [answers, named, hx, hy, ite_true, ite_false, List.cons_prefix_cons] at h ⊢
    · exact ihy h.2
    · simp at h
    · simp at h
    · exact ihn h.2

/-- The answers of a plan that finds the result form a prefix code. -/
lemma prefix_of_finds {s : Finset ℕ} {t : Plan} (h : Finds s t) : Prefix s (answers t) :=
  fun x hx y hy e => ((h x hx).symm.trans (named_of_prefix t x y e)).trans (h y hy)

lemma halves_finds {p : Weights} (t : Plan) (s : Finset ℕ) (h : Halves p s t) : Finds s t := by
  induction t generalizing s with
  | stop i =>
    rintro x hx
    rw [show s = {i} from h, mem_singleton] at hx
    exact hx.symm
  | ask A yes no ihy ihn =>
    obtain ⟨-, -, hy, hn⟩ := h
    intro x hx
    by_cases a : x ∈ A
    · simpa [named, a] using ihy _ hy x (mem_inter.mpr ⟨hx, a⟩)
    · simpa [named, a] using ihn _ hn x (mem_sdiff.mpr ⟨hx, a⟩)

/-! ## The four results -/

/-- The four results. -/
def cards : Finset ℕ := {0, 1, 2, 3}

/-- The chances `4/10, 3/10, 2/10, 1/10`. -/
def chance : Weights := fun i => if i = 0 then 4 / 10 else if i = 1 then 3 / 10 else
  if i = 2 then 2 / 10 else 1 / 10

lemma chance_pos (i : ℕ) : 0 < chance i := by unfold chance; split_ifs <;> norm_num

/-- Dividing the ten cards into five and five is possible in one way only. -/
lemma only_way (S : Finset ℕ) (hS : S ⊆ cards) (h : weight chance S = 1 / 2) :
    S = {0, 3} ∨ S = {1, 2} := by
  have m : S ∈ cards.powerset := mem_powerset.mpr hS
  have e : cards.powerset = {∅, {0}, {1}, {2}, {3}, {0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3},
    {0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}, {0, 1, 2, 3}} := by decide
  rw [e] at m
  simp only [mem_insert, mem_singleton] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl <;> first
    | exact Or.inl rfl
    | exact Or.inr rfl
    | (exfalso; norm_num [weight, chance] at h)

lemma total : weight chance cards = 1 := by norm_num [weight, cards, chance]

/-- When one result is left, a halving plan asks nothing more. -/
lemma one_left {p : Weights} {t : Plan} {a : ℕ} (h : Halves p {a} t) (x : ℕ) :
    answers t x = [] := by
  cases t with
  | stop i => rfl
  | ask A yes no => exact absurd h.1 (by simp)

/-- When two results are left, one more question is needed. -/
lemma two_left {p : Weights} (hp : ∀ i, 0 < p i) {t : Plan} {a b : ℕ} (ab : a ≠ b)
    (h : Halves p {a, b} t) (x : ℕ) : (answers t x).length = 1 := by
  cases t with
  | stop i =>
    have c := congrArg card (show ({a, b} : Finset ℕ) = {i} from h)
    rw [card_pair ab, card_singleton] at c
    omega
  | ask A yes no =>
    obtain ⟨-, best, hy, hn⟩ := h
    have pa := hp a
    have pb := hp b
    have key := best {a}
    have e1 : ({a, b} : Finset ℕ) ∩ {a} = {a} := by ext y; simp
    have e2 : ({a, b} : Finset ℕ) \ {a} = {b} := by ext y; simp; grind
    have small : |p a - p b| < p a + p b := abs_lt.mpr ⟨by linarith, by linarith⟩
    simp only [weight, e1, e2, sum_singleton] at key
    by_cases ha : a ∈ A <;> by_cases hb : b ∈ A
    · have f1 : ({a, b} : Finset ℕ) ∩ A = {a, b} := by ext y; simp; grind
      have f2 : ({a, b} : Finset ℕ) \ A = ∅ := by ext y; simp; grind
      rw [f1, f2, sum_pair ab, sum_empty, sub_zero, abs_of_pos (by linarith)] at key
      linarith
    · have f1 : ({a, b} : Finset ℕ) ∩ A = {a} := by ext y; simp; grind
      have f2 : ({a, b} : Finset ℕ) \ A = {b} := by ext y; simp; grind
      rw [f1] at hy
      rw [f2] at hn
      by_cases c : x ∈ A <;> simp [answers, c, one_left hy, one_left hn]
    · have f1 : ({a, b} : Finset ℕ) ∩ A = {b} := by ext y; simp; grind
      have f2 : ({a, b} : Finset ℕ) \ A = {a} := by ext y; simp; grind
      rw [f1] at hy
      rw [f2] at hn
      by_cases c : x ∈ A <;> simp [answers, c, one_left hy, one_left hn]
    · have f1 : ({a, b} : Finset ℕ) ∩ A = ∅ := by ext y; simp; grind
      have f2 : ({a, b} : Finset ℕ) \ A = {a, b} := by ext y; simp; grind
      rw [f1, f2, sum_pair ab, sum_empty, zero_sub, abs_neg, abs_of_pos (by linarith)] at key
      linarith

/-- Each halving plan always needs two questions. -/
lemma always_two (t : Plan) (h : Halves chance cards t) (x : ℕ) :
    (answers t x).length = 2 := by
  cases t with
  | stop i =>
    have c := congrArg card (show cards = {i} from h)
    rw [card_singleton] at c
    exact absurd c (by decide)
  | ask A yes no =>
    obtain ⟨-, best, hy, hn⟩ := h
    have key := best {0, 3}
    have e1 : cards ∩ {0, 3} = {0, 3} := by decide
    have e2 : cards \ {0, 3} = {1, 2} := by decide
    have z : weight chance ({0, 3} : Finset ℕ) - weight chance {1, 2} = 0 := by
      norm_num [weight, chance]
    rw [e1, e2, z, abs_zero] at key
    have eq := sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm key (abs_nonneg _)))
    have sum : weight chance (cards \ A) + weight chance (cards ∩ A) = 1 := by
      rw [← total, weight, weight, weight, ← sdiff_inter_self_left cards A,
        sum_sdiff inter_subset_left]
    have half : weight chance (cards ∩ A) = 1 / 2 := by linarith
    have half' : weight chance (cards \ A) = 1 / 2 := by linarith
    have pairs {S : Finset ℕ} (hS : S ⊆ cards) (w : weight chance S = 1 / 2) {u : Plan}
        (hu : Halves chance S u) : (answers u x).length = 1 := by
      rcases only_way S hS w with rfl | rfl
      · exact two_left chance_pos (by norm_num) hu x
      · exact two_left chance_pos (by norm_num) hu x
    by_cases c : x ∈ A
    · simp [answers, c, pairs inter_subset_left half hy]
    · simp [answers, c, pairs sdiff_subset half' hn]

/-- A plan that halves: `4` with `1` and `3` with `2`. -/
def halving : Plan :=
  .ask {0, 3} (.ask {0} (.stop 0) (.stop 3)) (.ask {1} (.stop 1) (.stop 2))

/-- For two results every question that separates them is as good as possible. -/
lemma pair_halves {p : Weights} (hp : ∀ i, 0 < p i) {a b : ℕ} (ab : a ≠ b) :
    Halves p {a, b} (.ask {a} (.stop a) (.stop b)) := by
  have e1 : ({a, b} : Finset ℕ) ∩ {a} = {a} := by ext y; simp
  have e2 : ({a, b} : Finset ℕ) \ {a} = {b} := by ext y; simp; grind
  refine ⟨(card_pair ab).ge, fun B => ?_, e1, e2⟩
  have pa := hp a
  have pb := hp b
  have small : |p a - p b| ≤ p a + p b := abs_le.mpr ⟨by linarith, by linarith⟩
  simp only [weight, e1, e2, sum_singleton]
  by_cases ha : a ∈ B <;> by_cases hb : b ∈ B
  · have f1 : ({a, b} : Finset ℕ) ∩ B = {a, b} := by ext y; simp; grind
    have f2 : ({a, b} : Finset ℕ) \ B = ∅ := by ext y; simp; grind
    rw [f1, f2, sum_pair ab, sum_empty, sub_zero, abs_of_pos (a := p a + p b) (by linarith)]
    exact small
  · have f1 : ({a, b} : Finset ℕ) ∩ B = {a} := by ext y; simp; grind
    have f2 : ({a, b} : Finset ℕ) \ B = {b} := by ext y; simp; grind
    rw [f1, f2, sum_singleton, sum_singleton]
  · have f1 : ({a, b} : Finset ℕ) ∩ B = {b} := by ext y; simp; grind
    have f2 : ({a, b} : Finset ℕ) \ B = {a} := by ext y; simp; grind
    rw [f1, f2, sum_singleton, sum_singleton, abs_sub_comm]
  · have f1 : ({a, b} : Finset ℕ) ∩ B = ∅ := by ext y; simp; grind
    have f2 : ({a, b} : Finset ℕ) \ B = {a, b} := by ext y; simp; grind
    rw [f1, f2, sum_pair ab, sum_empty, zero_sub, abs_neg, abs_of_pos (a := p a + p b) (by linarith)]
    exact small

lemma halving_halves : Halves chance cards halving := by
  have e1 : cards ∩ {0, 3} = {0, 3} := by decide
  have e2 : cards \ {0, 3} = {1, 2} := by decide
  refine ⟨by decide, fun B => ?_, ?_, ?_⟩
  · have z : weight chance ({0, 3} : Finset ℕ) - weight chance {1, 2} = 0 := by
      norm_num [weight, chance]
    rw [e1, e2, z, abs_zero]
    exact abs_nonneg _
  · rw [e1]; exact pair_halves chance_pos (by norm_num)
  · rw [e2]; exact pair_halves chance_pos (by norm_num)

/-- The second plan: is it the first result, is it the second, which of the last two is it? -/
def oneByOne : Plan := .ask {0} (.stop 0) (.ask {1} (.stop 1) (.ask {2} (.stop 2) (.stop 3)))

/-! ## The best plan, by Huffman's three joins -/

/-- The least average length is `r`. -/
def Least (s : Finset ℕ) (p : Weights) (r : ℝ) : Prop := ∃ w, Best s p w ∧ avg s p w = r

lemma join {s : Finset ℕ} {p : Weights} {a b : ℕ} {r : ℝ} (pos : ∀ i ∈ s, 0 < p i)
    (ha : a ∈ s) (hb : b ∈ s) (ne : a ≠ b) (small : ∀ i ∈ s, p b ≤ p i)
    (next : ∀ i ∈ s, i ≠ b → p a ≤ p i) (h : Least (s.erase b) (merged p a b) r) :
    Least s p (r + (p a + p b)) := by
  obtain ⟨u, hu, e⟩ := h
  obtain ⟨best, c⟩ := huffman pos ha hb ne small next hu
  exact ⟨_, best, by rw [c, e]⟩

/-- Join `1` and `2`, then `3` and `3`, then `6` and `4`: this gives `(3 + 6 + 10) / 10`. -/
lemma least : Least cards chance (3 / 10 + 6 / 10 + 10 / 10) := by
  let p₁ := merged chance 2 3
  let p₂ := merged p₁ 1 2
  let p₃ := merged p₂ 1 0
  have v₁ : p₁ 0 = 4 / 10 ∧ p₁ 1 = 3 / 10 ∧ p₁ 2 = 3 / 10 := by
    norm_num [p₁, merged, chance]
  have v₂ : p₂ 0 = 4 / 10 ∧ p₂ 1 = 6 / 10 := by
    norm_num [p₂, p₁, merged, chance]
  have s₃ : Least {1} p₃ 0 := by
    refine ⟨fun _ => [], ⟨by simp [Prefix], fun u _ => ?_⟩, by simp [avg]⟩
    have : 0 < p₃ 1 := by norm_num [p₃, p₂, p₁, merged, chance]
    simp only [avg, sum_singleton, List.length_nil, Nat.cast_zero, mul_zero]
    positivity
  have s₂ : Least {0, 1} p₂ (10 / 10) := by
    have h := join (s := {0, 1}) (p := p₂) (a := 1) (b := 0) (r := 0) (by simp [v₂])
      (by decide) (by decide) (by decide) (by simp [v₂]; norm_num) (by simp [v₂])
      (by rw [show ({0, 1} : Finset ℕ).erase 0 = {1} by decide]; exact s₃)
    convert h using 1
    rw [v₂.1, v₂.2]; norm_num
  have s₁ : Least {0, 1, 2} p₁ (6 / 10 + 10 / 10) := by
    have h := join (s := {0, 1, 2}) (p := p₁) (a := 1) (b := 2) (by simp [v₁])
      (by decide) (by decide) (by decide) (by simp [v₁]; norm_num) (by simp [v₁]; norm_num)
      (by rw [show ({0, 1, 2} : Finset ℕ).erase 2 = {0, 1} by decide]; exact s₂)
    convert h using 1
    rw [v₁.2.1, v₁.2.2]; norm_num
  have h := join (s := cards) (p := chance) (a := 2) (b := 3) (fun i _ => chance_pos i)
    (by decide) (by decide) (by decide) (by norm_num [cards, chance]) (by norm_num [cards, chance])
    (by rw [show cards.erase 3 = {0, 1, 2} by decide]; exact s₁)
  convert h using 1
  norm_num [chance]

/-- Certifies `prob.codes.false-halving.witness`. The only way to divide the four results into two
sets of the chance `1/2` is `{0, 3}` and `{1, 2}`; each plan that always halves as equally as
possible finds the result and always needs two questions, and there is such a plan. The second plan
finds the result with `1, 2, 3, 3` questions, on average `19/10`, and no plan does better, by
Huffman's code. So the claim is false. -/
theorem false_halving :
    ((∀ i ∈ cards, 0 < chance i) ∧ weight chance cards = 1) ∧
    (∀ S ⊆ cards, weight chance S = 1 / 2 ↔ S = {0, 3} ∨ S = {1, 2}) ∧
    (∀ t, Halves chance cards t → Finds cards t ∧ (∀ x ∈ cards, (answers t x).length = 2) ∧
      questions cards chance t = 2) ∧
    Halves chance cards halving ∧
    (Finds cards oneByOne ∧ (answers oneByOne 0).length = 1 ∧ (answers oneByOne 1).length = 2 ∧
      (answers oneByOne 2).length = 3 ∧ (answers oneByOne 3).length = 3 ∧
      questions cards chance oneByOne = 19 / 10) ∧
    (∀ t, Finds cards t → 19 / 10 ≤ questions cards chance t) ∧
    ¬ ∀ (s : Finset ℕ) (p : Weights), (∀ i ∈ s, 0 < p i) → weight p s = 1 →
      ∀ t, Halves p s t → ∀ u, Finds s u → questions s p t ≤ questions s p u := by
  have two (t : Plan) (h : Halves chance cards t) : questions cards chance t = 2 := by
    have : questions cards chance t = ∑ i ∈ cards, chance i * (2 : ℕ) := by
      unfold questions avg
      exact sum_congr rfl fun i _ => by rw [always_two t h i]
    rw [this, ← sum_mul]
    exact (congrArg (· * ((2 : ℕ) : ℝ)) total).trans (by norm_num)
  have finds : Finds cards oneByOne := by unfold Finds; decide
  have mean : questions cards chance oneByOne = 19 / 10 := by
    norm_num [questions, avg, cards, chance, answers, oneByOne]
  refine ⟨⟨fun i _ => chance_pos i, total⟩, fun S hS => ⟨only_way S hS, ?_⟩,
    fun t h => ⟨halves_finds t _ h, fun x _ => always_two t h x, two t h⟩, halving_halves,
    ⟨finds, by decide, by decide, by decide, by decide, mean⟩, fun t h => ?_, fun claim => ?_⟩
  · rintro (rfl | rfl) <;> norm_num [weight, chance]
  · obtain ⟨w, best, e⟩ := least
    have := best.2 _ (prefix_of_finds h)
    rw [e] at this
    exact le_trans (by norm_num) this
  · have := claim cards chance (fun i _ => chance_pos i) total _ halving_halves _ finds
    rw [two _ halving_halves, mean] at this
    norm_num at this

end Arche.Lessons.Next.N12Entropy.Halving
