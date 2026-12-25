import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Arche.Developments.NobodyInTheMiddle.Claim5

/-!
Certificate for the claim `m5` of `dev.set.numbers.least.nobody-in-the-middle`, stated in the problem
"A bar of chocolate". The pieces on the table are a multiset of pairs `(a, b)`: a rectangle of
`a` times `b` squares.
-/

/-- `Cut p q r`: the rectangle `p` is broken along a line into the rectangles `q` and `r`. -/
inductive Cut : ℕ × ℕ → ℕ × ℕ → ℕ × ℕ → Prop
  | first (a₁ a₂ b : ℕ) : 1 ≤ a₁ → 1 ≤ a₂ → Cut (a₁ + a₂, b) (a₁, b) (a₂, b)
  | second (a b₁ b₂ : ℕ) : 1 ≤ b₁ → 1 ≤ b₂ → Cut (a, b₁ + b₂) (a, b₁) (a, b₂)

/-- One break: one of the pieces is taken and broken, the others stay. -/
def Break (s t : Multiset (ℕ × ℕ)) : Prop :=
  ∃ p q r u, Cut p q r ∧ s = p ::ₘ u ∧ t = q ::ₘ r ::ₘ u

/-- `Breaks n s t`: from the pieces `s` one comes to the pieces `t` with `n` breaks. -/
inductive Breaks : ℕ → Multiset (ℕ × ℕ) → Multiset (ℕ × ℕ) → Prop
  | none (s : Multiset (ℕ × ℕ)) : Breaks 0 s s
  | more {n : ℕ} {s t u : Multiset (ℕ × ℕ)} : Break s t → Breaks n t u → Breaks (n + 1) s u

/-- The number of squares in all pieces together. -/
def squares (s : Multiset (ℕ × ℕ)) : ℕ := (s.map fun p => p.1 * p.2).sum

theorem break_card {s t : Multiset (ℕ × ℕ)} (h : Break s t) : t.card = s.card + 1 := by
  obtain ⟨p, q, r, u, -, rfl, rfl⟩ := h
  simp only [Multiset.card_cons]

theorem break_squares {s t : Multiset (ℕ × ℕ)} (h : Break s t) : squares t = squares s := by
  obtain ⟨p, q, r, u, hc, rfl, rfl⟩ := h
  cases hc <;> simp only [squares, Multiset.map_cons, Multiset.sum_cons] <;> ring

theorem breaks_card {n : ℕ} {s t : Multiset (ℕ × ℕ)} (h : Breaks n s t) :
    t.card = s.card + n := by
  induction h with
  | none s => rfl
  | more hb _ ih => rw [ih, break_card hb]; ring

theorem breaks_squares {n : ℕ} {s t : Multiset (ℕ × ℕ)} (h : Breaks n s t) :
    squares t = squares s := by
  induction h with
  | none s => rfl
  | more hb _ ih => rw [ih, break_squares hb]

/-- If all pieces are single squares, there are as many squares as pieces. -/
theorem squares_single {t : Multiset (ℕ × ℕ)} (h : ∀ p ∈ t, p = (1, 1)) : squares t = t.card := by
  rw [Multiset.eq_replicate_of_mem h]
  simp [squares]

/-- A rectangle that is not a single square can be broken. -/
theorem exists_cut {p : ℕ × ℕ} (h1 : 1 ≤ p.1) (h2 : 1 ≤ p.2) (h : p ≠ (1, 1)) :
    ∃ q r, Cut p q r := by
  obtain ⟨a, b⟩ := p
  simp only at h1 h2
  by_cases ha : a = 1
  · have hb : b ≠ 1 := by rintro rfl; exact h (by rw [ha])
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h2
    exact ⟨_, _, Cut.second a 1 c le_rfl (by omega)⟩
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h1
    exact ⟨_, _, Cut.first 1 c b le_rfl (by omega)⟩

/-- The two parts of a rectangle are rectangles with at least one square. -/
theorem cut_pos {p q r : ℕ × ℕ} (h : Cut p q r) (hp : 1 ≤ p.1 ∧ 1 ≤ p.2) :
    (1 ≤ q.1 ∧ 1 ≤ q.2) ∧ (1 ≤ r.1 ∧ 1 ≤ r.2) := by
  cases h <;> simp only at hp ⊢ <;> omega

/-- There are at least as many squares as pieces. -/
theorem card_le_squares {s : Multiset (ℕ × ℕ)} (h : ∀ p ∈ s, 1 ≤ p.1 ∧ 1 ≤ p.2) :
    s.card ≤ squares s := by
  induction s using Multiset.induction_on with
  | empty => exact Nat.zero_le _
  | cons p s ih =>
    have h1 := ih fun q hq => h q (Multiset.mem_cons_of_mem hq)
    have h2 := h p (Multiset.mem_cons_self p s)
    have h3 : 1 ≤ p.1 * p.2 := Nat.mul_pos h2.1 h2.2
    simp only [squares, Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons] at h1 ⊢
    omega

/-- As long as not all pieces are single squares, one can go on. -/
theorem go_on {s : Multiset (ℕ × ℕ)} (hs : ∀ p ∈ s, 1 ≤ p.1 ∧ 1 ≤ p.2)
    (h : ¬ ∀ p ∈ s, p = (1, 1)) : ∃ t, Break s t ∧ ∀ p ∈ t, 1 ≤ p.1 ∧ 1 ≤ p.2 := by
  push Not at h
  obtain ⟨p, hp, hne⟩ := h
  obtain ⟨u, rfl⟩ := Multiset.exists_cons_of_mem hp
  obtain ⟨q, r, hc⟩ := exists_cut (hs p hp).1 (hs p hp).2 hne
  refine ⟨q ::ₘ r ::ₘ u, ⟨p, q, r, u, hc, rfl, rfl⟩, fun x hx => ?_⟩
  rcases Multiset.mem_cons.1 hx with rfl | hx
  · exact (cut_pos hc (hs p hp)).1
  rcases Multiset.mem_cons.1 hx with rfl | hx
  · exact (cut_pos hc (hs p hp)).2
  · exact hs x (Multiset.mem_cons_of_mem hx)

/-- Every breaking can be carried on until only single squares are left. -/
theorem complete (k : ℕ) : ∀ s : Multiset (ℕ × ℕ), (∀ p ∈ s, 1 ≤ p.1 ∧ 1 ≤ p.2) →
    squares s = s.card + k → ∃ n t, Breaks n s t ∧ ∀ p ∈ t, p = (1, 1) := by
  induction k with
  | zero =>
    intro s hs hk
    refine ⟨0, s, Breaks.none s, by_contra fun h => ?_⟩
    obtain ⟨t, hb, ht⟩ := go_on hs h
    have h1 := card_le_squares ht
    rw [break_squares hb, break_card hb] at h1
    omega
  | succ k ih =>
    intro s hs hk
    by_cases h : ∀ p ∈ s, p = (1, 1)
    · exact ⟨0, s, Breaks.none s, h⟩
    · obtain ⟨t, hb, ht⟩ := go_on hs h
      obtain ⟨n, u, hu, h1⟩ := ih t ht (by rw [break_squares hb, break_card hb]; omega)
      exact ⟨n + 1, u, Breaks.more hb hu, h1⟩

/-- The claim `m5`. -/
theorem certificate :
    -- each break makes one piece more, whatever pieces are on the table
    (∀ s t, Break s t → t.card = s.card + 1) ∧
    (∀ n s t, Breaks n s t → t.card = s.card + n) ∧
    ∀ a b, 1 ≤ a → 1 ≤ b →
      -- every complete breaking of the bar has exactly `ab - 1` breaks
      (∀ n t, Breaks n {(a, b)} t → (∀ p ∈ t, p = (1, 1)) → n = a * b - 1) ∧
      -- and there is a complete breaking
      ∃ t, Breaks (a * b - 1) {(a, b)} t ∧ ∀ p ∈ t, p = (1, 1) := by
  refine ⟨fun _ _ => break_card, fun _ _ _ => breaks_card, fun a b ha hb => ?_⟩
  have sq : squares {(a, b)} = a * b := by simp [squares]
  have count : ∀ n t, Breaks n {(a, b)} t → (∀ p ∈ t, p = (1, 1)) → n = a * b - 1 := by
    intro n t h h1
    have e1 := breaks_card h
    have e2 := breaks_squares h
    rw [squares_single h1, sq] at e2
    rw [Multiset.card_singleton] at e1
    omega
  refine ⟨count, ?_⟩
  have pos : 1 ≤ a * b := Nat.mul_pos ha hb
  obtain ⟨n, t, h, h1⟩ := complete (a * b - 1) {(a, b)}
    (fun p hp => by rw [Multiset.mem_singleton.1 hp]; exact ⟨ha, hb⟩)
    (by rw [sq, Multiset.card_singleton]; omega)
  exact ⟨t, count n t h h1 ▸ h, h1⟩

end Arche.Developments.NobodyInTheMiddle.Claim5
