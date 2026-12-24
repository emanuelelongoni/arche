import Arche.Lessons.GeoBlowUps.Points

/-! The curve `y ^ a = x ^ b`: blowing up is the Euclidean algorithm with subtraction. -/

open Filter Topology Polynomial
namespace Arche.Lessons.GeoBlowUps.Euclid
open Shared Points
noncomputable section

/-- An equation `y - x`, up to a sign. -/
def Last (F : ℂ × ℂ → ℂ) : Prop := ∃ u : ℂ, (u = 1 ∨ u = -1) ∧ F = two u 1 1

/-- `Follows F l`: the orders of the strict transforms at the successive points over `0` are `l`. In
each step the strict transform has exactly one point `e` on the exceptional curve, and one goes on
there; the end is reached with an equation `y - x`, whose order `1` is the last member of `l`. -/
inductive Follows : (ℂ × ℂ → ℂ) → List ℕ → Prop
  | last {F} : Last F → Follows F [1]
  | step {F m e l} : ¬ Last F → HasOrder F 0 m → (∀ e', chart F m e' (base e') = 0 ↔ e' = e) →
      Follows (next F m e) l → Follows F (m :: l)

/-- The orders are determined by the curve. -/
lemma Follows.unique {F : ℂ × ℂ → ℂ} {l l' : List ℕ} (h : Follows F l) (h' : Follows F l') : l = l' := by
  induction h generalizing l' with
  | last n => cases h' with
    | last => rfl
    | step k => exact absurd n k
  | @step F m e l n o p _ ih => cases h' with
    | last k => exact absurd k n
    | @step _ m' e' l' _ o' p' f =>
      obtain rfl := o.unique o'
      obtain rfl := (p' e).mp ((p e).mpr rfl)
      rw [ih f]

/-- `Squares a b l`: from a rectangle with the sides `a`, `b` one cuts again and again a square whose
side is the smaller side, until nothing is left; `l` are the sides of the squares. -/
inductive Squares : ℕ → ℕ → List ℕ → Prop
  | nothing (a) : Squares a 0 []
  | nothing' (b) : Squares 0 b []
  | cut {a b l} : 0 < a → a ≤ b → Squares a (b - a) l → Squares a b (a :: l)
  | cut' {a b l} : 0 < b → b ≤ a → Squares (a - b) b l → Squares a b (b :: l)

lemma Squares.symm {a b : ℕ} {l : List ℕ} (h : Squares a b l) : Squares b a l := by
  induction h with
  | nothing a => exact .nothing' a
  | nothing' b => exact .nothing b
  | cut a0 h _ ih => exact .cut' a0 h ih
  | cut' b0 h _ ih => exact .cut b0 h ih

lemma Squares.exists (a b : ℕ) : ∃ l, Squares a b l := by
  induction n : a + b using Nat.strong_induction_on generalizing a b with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos a with rfl | a0
    · exact ⟨_, .nothing' b⟩
    rcases Nat.eq_zero_or_pos b with rfl | b0
    · exact ⟨_, .nothing a⟩
    rcases le_total a b with h | h
    · obtain ⟨l, hl⟩ := ih (a + (b - a)) (by omega) a (b - a) rfl
      exact ⟨_, .cut a0 h hl⟩
    · obtain ⟨l, hl⟩ := ih (a - b + b) (by omega) (a - b) b rfl
      exact ⟨_, .cut' b0 h hl⟩

/-- The areas of the squares add up to the area of the rectangle. -/
lemma Squares.area {a b : ℕ} {l : List ℕ} (h : Squares a b l) : (l.map (· ^ 2)).sum = a * b := by
  induction h with
  | nothing | nothing' => simp
  | @cut a b l a0 h _ ih =>
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.add_sub_cancel_left] at ih
    simp [ih]; ring
  | @cut' a b l a0 h _ ih =>
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.add_sub_cancel_left] at ih
    simp [ih]; ring

/-- Step 1. -/
lemma blow {u : ℂ} (hu : u ≠ 0) {a b : ℕ} (a0 : 0 < a) (h : a < b) :
    HasOrder (two u a b) 0 a ∧ (∀ s t, form (two u a b) 0 a (s, t) = u * t ^ a) ∧
      (∀ e, chart (two u a b) a e (base e) = 0 ↔ e = some 0) ∧
      chart (two u a b) a (some 0) = two u a (b - a) := by
  refine ⟨?_, fun s t => by rw [two_form]; simp [h.ne], two_points hu a0 h, two_strict hu a0 h.le⟩
  have := two_order hu a0 (a0.trans h)
  rwa [min_eq_left h.le] at this

lemma not_last {u : ℂ} {a b : ℕ} (hu : u ≠ 0) (a0 : 0 < a) (b0 : 0 < b) (h : a ≠ b) :
    ¬ Last (two u a b) := by
  rintro ⟨v, -, e⟩
  have h1 := congrArg (fun F => form F 0 a (0, 1)) e
  have h2 := congrArg (fun F => form F 0 b (1, 0)) e
  simp only [two_form] at h1 h2
  have ha : a = 1 := by by_contra n; simp [n, hu, b0.ne'] at h1
  have hb : b = 1 := by by_contra n; simp [n, hu, a0.ne'] at h2
  exact h (ha.trans hb.symm)

/-- Step 2: both processes produce the same numbers. -/
lemma follows {a b : ℕ} (a0 : 0 < a) (b0 : 0 < b) (co : a.Coprime b) :
    ∀ u : ℂ, (u = 1 ∨ u = -1) → ∀ l, Squares a b l → Follows (two u a b) l := by
  induction hn : a + b using Nat.strong_induction_on generalizing a b with
  | _ n ih =>
    have less {a b : ℕ} (a0 : 0 < a) (h : a < b) (co : a.Coprime b) (e : a + b = n) (u : ℂ)
        (hu : u = 1 ∨ u = -1) (l : List ℕ) (s : Squares a (b - a) l) : Follows (two u a b) (a :: l) := by
      have u0 : u ≠ 0 := by rcases hu with rfl | rfl <;> simp
      obtain ⟨o, -, p, c⟩ := blow u0 a0 h
      refine .step (not_last u0 a0 (a0.trans h) h.ne) o p ?_
      have : next (two u a b) a (some 0) = two u a (b - a) := by
        funext w
        simp only [next, c, base]
        rw [show ((0 : ℂ), (0 : ℂ)) + w = w from zero_add w]
      rw [this]
      exact ih _ (by omega) a0 (by omega) ((Nat.coprime_sub_self_right h.le).mpr co) rfl u hu l s
    intro u hu l s
    have u0 : u ≠ 0 := by rcases hu with rfl | rfl <;> simp
    rcases lt_trichotomy a b with h | rfl | h
    · cases s with
      | nothing => omega
      | nothing' => omega
      | cut _ _ s => exact less a0 h co hn u hu _ s
      | cut' _ _ s => omega
    · obtain rfl : a = 1 := by simpa using co
      have : l = [1] := by
        cases s with
        | cut _ _ s => cases s with
          | nothing => rfl
          | cut => omega
          | cut' => omega
        | cut' _ _ s => cases s with
          | nothing' => rfl
          | cut => omega
          | cut' => omega
      rw [this]; exact .last ⟨u, hu, rfl⟩
    · obtain ⟨l, rfl, s'⟩ : ∃ l', l = b :: l' ∧ Squares b (a - b) l' := by
        cases s with
        | nothing => omega
        | nothing' => omega
        | cut _ _ s => omega
        | cut' _ _ s => exact ⟨_, rfl, Squares.symm s⟩
      -- exchange the coordinates
      have hv : -u = 1 ∨ -u = -1 := by rcases hu with rfl | rfl <;> simp
      have v0 : -u ≠ 0 := neg_ne_zero.mpr u0
      have o := two_order u0 a0 b0
      rw [min_eq_right h.le] at o
      refine .step (not_last u0 a0 b0 h.ne') o (two_points' u0 b0 h) ?_
      have : next (two u a b) b none = two (-u) b (a - b) := by
        funext w
        simp only [next, chart, two_swap, two_strict v0 b0 h.le, base]
        rw [show ((0 : ℂ), (0 : ℂ)) + w = w from zero_add w]
      rw [this]
      exact ih _ (by omega) b0 (by omega) ((Nat.coprime_sub_self_right h.le).mpr co.symm) rfl _ hv l s'

/-- x.geo.blow-ups.euclid.solution. (a) For `a < b` the strict transform of `y ^ a - x ^ b` has only the
point `(1 : 0)` on the exceptional curve, and it is `t ^ a - x ^ (b - a)`. (b) The successive orders are
exactly the sides of the squares that one cuts from the rectangle with the sides `a`, `b`; there is one
such list, and the sum of the squares of its members is `a b`. (c) The list for `y ^ 5 = x ^ 13`. -/
theorem euclid :
    (∀ a b : ℕ, 0 < a → a < b → HasOrder (two 1 a b) 0 a ∧
      (∀ e, chart (two 1 a b) a e (base e) = 0 ↔ e = some 0) ∧
      ∀ x t, chart (two 1 a b) a (some 0) (x, t) = t ^ a - x ^ (b - a)) ∧
    (∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b → ∃ l, (∀ l', Follows (two 1 a b) l' ↔ l' = l) ∧
      (∀ l', Squares a b l' ↔ l' = l) ∧ (l.map (· ^ 2)).sum = a * b) ∧
    ∀ l, Follows (two 1 5 13) l ↔ l = [5, 5, 3, 2, 1, 1] := by
  have key (a b : ℕ) (a0 : 0 < a) (b0 : 0 < b) (co : a.Coprime b) (l : List ℕ) (s : Squares a b l) (l') :
      Follows (two 1 a b) l' ↔ l' = l := by
    have f := follows a0 b0 co 1 (Or.inl rfl) l s
    exact ⟨fun h => h.unique f, fun h => h ▸ f⟩
  refine ⟨fun a b a0 h => ?_, fun a b a0 b0 co => ?_, ?_⟩
  · obtain ⟨o, -, p, c⟩ := blow one_ne_zero a0 h
    exact ⟨o, p, fun x t => by rw [c]; simp [two]⟩
  · obtain ⟨l, s⟩ := Squares.exists a b
    refine ⟨l, key a b a0 b0 co l s, fun l' => ⟨fun s' => ?_, fun h => h ▸ s⟩, s.area⟩
    exact (key a b a0 b0 co l s l').mp (follows a0 b0 co 1 (Or.inl rfl) l' s')
  · refine key 5 13 (by norm_num) (by norm_num) (by norm_num) _ ?_
    exact .cut (by norm_num) (by norm_num) <| .cut (by norm_num) (by norm_num) <|
      .cut' (by norm_num) (by norm_num) <| .cut (by norm_num) (by norm_num) <|
      .cut' (by norm_num) (by norm_num) <| .cut (by norm_num) (by norm_num) <| .nothing 1
end
end Arche.Lessons.GeoBlowUps.Euclid
