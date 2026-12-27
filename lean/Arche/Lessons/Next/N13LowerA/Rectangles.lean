import Arche.Lessons.LowerBounds.Khrapchenko

/-! Khrapchenko's bound by walking down the formula: every literal receives a rectangle. -/

namespace Arche.Lessons.Next.N13LowerA.Rectangles

open Finset Arche.Lessons.LowerBounds Arche.Lessons.LowerBounds.Formula
open Arche.Lessons.LowerBounds.Khrapchenko (pairs mem_pairs parity odds evens)

variable {n : ℕ}

/-- The places of the literals in a formula, so that repeated literals are counted. -/
def Place : Form n → Type
  | .lit _ _ => Unit
  | .and φ ψ => Place φ ⊕ Place ψ
  | .or φ ψ => Place φ ⊕ Place ψ

instance instFintypePlace : (φ : Form n) → Fintype (Place φ)
  | .lit _ _ => inferInstanceAs (Fintype Unit)
  | .and φ ψ =>
    letI := instFintypePlace φ
    letI := instFintypePlace ψ
    inferInstanceAs (Fintype (Place φ ⊕ Place ψ))
  | .or φ ψ =>
    letI := instFintypePlace φ
    letI := instFintypePlace ψ
    inferInstanceAs (Fintype (Place φ ⊕ Place ψ))

theorem card_place (φ : Form n) : Fintype.card (Place φ) = φ.size := by
  induction φ with
  | lit i c => exact Fintype.card_unit
  | and φ ψ h₁ h₂ => rw [Form.size, ← h₁, ← h₂]; exact Fintype.card_sum
  | or φ ψ h₁ h₂ => rw [Form.size, ← h₁, ← h₂]; exact Fintype.card_sum

/-- The literal at a place: its variable, and `true` if it is not negated. -/
def literal : (φ : Form n) → Place φ → Fin n × Bool
  | .lit i c => fun _ => (i, c)
  | .and φ ψ => Sum.elim (literal φ) (literal ψ)
  | .or φ ψ => Sum.elim (literal φ) (literal ψ)

/-- The walk of the pair `(a, b)` from the whole formula to a literal. At an "or" go to the first
part if it is `1` at `a`; at an "and" go to the first part if it is `0` at `b`. -/
def walk : (φ : Form n) → (Fin n → Bool) → (Fin n → Bool) → Place φ
  | .lit _ _ => fun _ _ => ()
  | .and φ ψ => fun a b => if φ.eval b = false then .inl (walk φ a b) else .inr (walk ψ a b)
  | .or φ ψ => fun a b => if φ.eval a = true then .inl (walk φ a b) else .inr (walk ψ a b)

/-- Step 1. At each part that is reached the value at `a` is `1` and at `b` it is `0`. So this holds
for the literal at the end. -/
theorem step1 (φ : Form n) (a b : Fin n → Bool) (ha : φ.eval a = true) (hb : φ.eval b = false) :
    (Form.lit (literal φ (walk φ a b)).1 (literal φ (walk φ a b)).2).eval a = true ∧
      (Form.lit (literal φ (walk φ a b)).1 (literal φ (walk φ a b)).2).eval b = false := by
  induction φ with
  | lit i c => exact ⟨ha, hb⟩
  | and φ ψ h₁ h₂ =>
    simp only [Form.eval, Bool.and_eq_true, Bool.and_eq_false_iff] at ha hb
    by_cases h : φ.eval b = false
    · simp only [walk, h]; exact h₁ ha.1 h
    · simp only [walk, h]; exact h₂ ha.2 (hb.resolve_left h)
  | or φ ψ h₁ h₂ =>
    simp only [Form.eval, Bool.or_eq_true, Bool.or_eq_false_iff] at ha hb
    by_cases h : φ.eval a = true
    · simp only [walk, h]; exact h₁ h hb.1
    · simp only [walk, h]; exact h₂ (ha.resolve_left h) hb.2

/-- Step 2. The pairs in `A × B` that arrive at a literal form a set `A' × B'`. -/
theorem step2 (φ : Form n) : ∀ (A B : Finset (Fin n → Bool)) (l : Place φ),
    ∃ A' ⊆ A, ∃ B' ⊆ B, ∀ a b, (a ∈ A ∧ b ∈ B) ∧ walk φ a b = l ↔ a ∈ A' ∧ b ∈ B' := by
  induction φ with
  | lit i c => exact fun A B l => ⟨A, subset_rfl, B, subset_rfl, fun a b => and_iff_left rfl⟩
  | and φ ψ h₁ h₂ =>
    -- the choice depends only on `b`, and the second factor is divided
    rintro A B (l | l)
    · obtain ⟨A', hA, B', hB, h⟩ := h₁ A (B.filter fun b => φ.eval b = false) l
      refine ⟨A', hA, B', hB.trans (filter_subset _ _), fun a b => ?_⟩
      rw [← h, mem_filter]
      by_cases hb : φ.eval b = false
      · simp only [walk, hb, and_true]
        exact and_congr_right fun _ => Sum.inl_injective.eq_iff
      · simp [walk, hb]
    · obtain ⟨A', hA, B', hB, h⟩ := h₂ A (B.filter fun b => ¬ φ.eval b = false) l
      refine ⟨A', hA, B', hB.trans (filter_subset _ _), fun a b => ?_⟩
      rw [← h, mem_filter]
      by_cases hb : φ.eval b = false
      · simp [walk, hb]
      · have hw : walk (φ.and ψ) a b = .inr (walk ψ a b) := ite_eq_right hb
        rw [hw]
        exact ⟨fun h => ⟨⟨h.1.1, h.1.2, hb⟩, Sum.inr_injective h.2⟩,
          fun h => ⟨⟨h.1.1, h.1.2.1⟩, congrArg Sum.inr h.2⟩⟩
  | or φ ψ h₁ h₂ =>
    -- the choice depends only on `a`, and the first factor is divided
    rintro A B (l | l)
    · obtain ⟨A', hA, B', hB, h⟩ := h₁ (A.filter fun a => φ.eval a = true) B l
      refine ⟨A', hA.trans (filter_subset _ _), B', hB, fun a b => ?_⟩
      rw [← h, mem_filter]
      by_cases ha : φ.eval a = true
      · simp only [walk, ha, and_true]
        exact and_congr_right fun _ => Sum.inl_injective.eq_iff
      · simp [walk, ha]
    · obtain ⟨A', hA, B', hB, h⟩ := h₂ (A.filter fun a => ¬ φ.eval a = true) B l
      refine ⟨A', hA.trans (filter_subset _ _), B', hB, fun a b => ?_⟩
      rw [← h, mem_filter]
      by_cases ha : φ.eval a = true
      · simp [walk, ha]
      · have hw : walk (φ.or ψ) a b = .inr (walk ψ a b) := ite_eq_right ha
        rw [hw]
        exact ⟨fun h => ⟨⟨⟨h.1.1, ha⟩, h.1.2⟩, Sum.inr_injective h.2⟩,
          fun h => ⟨⟨h.1.1.1, h.1.2⟩, congrArg Sum.inr h.2⟩⟩

/-- Step 3. Of the pairs in `H` at most `√(|A'| |B'|)` lie in the rectangle `A' × B'` of a literal:
the two inputs differ in the place of the literal and nowhere else, so that `a` determines `b` and
`b` determines `a`. -/
theorem step3 (φ : Form n) (A B : Finset (Fin n → Bool)) (hA : ∀ a ∈ A, φ.eval a = true)
    (hB : ∀ b ∈ B, φ.eval b = false) (l : Place φ) (A' B' : Finset (Fin n → Bool))
    (h : ∀ a b, (a ∈ A ∧ b ∈ B) ∧ walk φ a b = l ↔ a ∈ A' ∧ b ∈ B') :
    ((pairs A' B').card : ℝ) ≤ √((A'.card : ℝ) * B'.card) := by
  have hne : ∀ a ∈ A', ∀ b ∈ B', a (literal φ l).1 ≠ b (literal φ l).1 := by
    intro a ha b hb e
    obtain ⟨⟨h1, h2⟩, h3⟩ := (h a b).2 ⟨ha, hb⟩
    obtain ⟨h4, h5⟩ := step1 φ a b (hA a h1) (hB b h2)
    rw [h3] at h4 h5
    simp only [Form.eval, e] at h4 h5
    rw [h4] at h5
    exact absurd h5 (by decide)
  obtain ⟨h1, h2⟩ := Khrapchenko.literal _ A' B' hne
  refine Real.le_sqrt_of_sq_le ?_
  rw [sq]
  exact_mod_cast Nat.mul_le_mul h1 h2

/-- Step 4. With `ℓ` literals `|H| ^ 2 ≤ ℓ |A| |B|`. -/
theorem step4 (φ : Form n) (A B : Finset (Fin n → Bool)) (hA : ∀ a ∈ A, φ.eval a = true)
    (hB : ∀ b ∈ B, φ.eval b = false) :
    ((pairs A B).card : ℝ) ^ 2 ≤ φ.size * (A.card * B.card) := by
  classical
  choose A' _ B' _ h using step2 φ A B
  -- each pair arrives at exactly one literal
  have hsum : ∑ l, ((A' l).card : ℝ) * (B' l).card = A.card * B.card := by
    have : ∑ l, (A' l ×ˢ B' l).card = (A ×ˢ B).card := by
      rw [card_eq_sum_card_fiberwise (f := fun s => walk φ s.1 s.2) (t := univ)
        fun _ _ => mem_univ _]
      refine sum_congr rfl fun l _ => congrArg card ?_
      ext s
      rw [mem_filter, mem_product, mem_product, h l]
    simp only [card_product] at this
    exact_mod_cast this
  have hH : ((pairs A B).card : ℝ) = ∑ l, ((pairs (A' l) (B' l)).card : ℝ) := by
    rw [card_eq_sum_card_fiberwise (f := fun s => walk φ s.1 s.2) (t := univ)
        fun _ _ => mem_univ _]
    push_cast
    refine sum_congr rfl fun l _ => congrArg (Nat.cast ∘ card) ?_
    ext s
    rw [mem_filter, mem_pairs, mem_pairs, ← h l]
    tauto
  have cs : ((pairs A B).card : ℝ) ≤ √(φ.size * (A.card * B.card)) :=
    calc ((pairs A B).card : ℝ) = ∑ l, ((pairs (A' l) (B' l)).card : ℝ) := hH
      _ ≤ ∑ l, √1 * √(((A' l).card : ℝ) * (B' l).card) := by
        refine sum_le_sum fun l _ => ?_
        rw [Real.sqrt_one, one_mul]
        exact step3 φ A B hA hB l _ _ (h l)
      _ ≤ √(∑ _l : Place φ, (1 : ℝ)) * √(∑ l, ((A' l).card : ℝ) * (B' l).card) :=
        Real.sum_sqrt_mul_sqrt_le _ (fun _ => zero_le_one) fun _ => by positivity
      _ = √(φ.size * (A.card * B.card)) := by
        rw [hsum, sum_const, nsmul_eq_mul, mul_one, card_univ, card_place,
          ← Real.sqrt_mul (by positivity)]
  calc ((pairs A B).card : ℝ) ^ 2 ≤ √(φ.size * (A.card * B.card)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) cs 2
    _ = _ := Real.sq_sqrt (by positivity)

/-- `logic.lower-bounds.formula.proof-by-rectangles`. If `f` is `1` on `A` and `0` on `B`, a formula
for `f` has at least `|H| ^ 2 / (|A| |B|)` literals, where `H` consists of the pairs in `A × B` that
differ in exactly one place. A formula for the parity of `n ≥ 1` bits has at least `n ^ 2`
literals, and this is attained if `n` is a power of `2`. -/
theorem formula_by_rectangles :
    (∀ (n : ℕ) (f : (Fin n → Bool) → Bool) (A B : Finset (Fin n → Bool)), A.Nonempty →
      B.Nonempty → (∀ a ∈ A, f a = true) → (∀ b ∈ B, f b = false) → ∀ φ : Form n, φ.Computes f →
      (((A ×ˢ B).filter fun s => hammingDist s.1 s.2 = 1).card : ℝ) ^ 2 / (A.card * B.card) ≤
        φ.size) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ φ : Form n, φ.Computes (parity n) → n ^ 2 ≤ φ.size) ∧
    ∀ m : ℕ, ∃ φ : Form (2 ^ m), φ.Computes (parity (2 ^ m)) ∧ φ.size = (2 ^ m) ^ 2 := by
  refine ⟨fun n f A B hA hB h1 h0 φ hφ => ?_, fun n hn φ hφ => ?_, Khrapchenko.step_three⟩
  · have hA' : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
    have hB' : (0 : ℝ) < B.card := by exact_mod_cast hB.card_pos
    rw [div_le_iff₀ (mul_pos hA' hB')]
    exact step4 φ A B (fun a ha => (hφ a).trans (h1 a ha)) fun b hb => (hφ b).trans (h0 b hb)
  · -- Step 5: the inputs with an odd number of ones and the others
    obtain ⟨h1, h2⟩ := Khrapchenko.card_odds_evens hn
    have h := step4 φ (odds n) (evens n) (fun a ha => (hφ a).trans (mem_filter.1 ha).2)
      fun b hb => (hφ b).trans (mem_filter.1 hb).2
    rw [Khrapchenko.card_pairs_parity hn, h1, h2] at h
    have h' : (n * 2 ^ (n - 1)) ^ 2 ≤ φ.size * (2 ^ (n - 1) * 2 ^ (n - 1)) := by exact_mod_cast h
    rw [mul_pow, sq (2 ^ (n - 1))] at h'
    exact Nat.le_of_mul_le_mul_right h' (by positivity)

end Arche.Lessons.Next.N13LowerA.Rectangles
