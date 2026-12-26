import Arche.Lessons.GroupProofs.FreeWords1.JunctionCancellation
import Arche.Lessons.GroupProofs.FreeWords1.ReducedProduct

/-! Removal steps, the statement of the uniqueness of the reduced form, and the action of letters on
reduced words from the left; several files of this folder use them. A letter is a pair `(x, b)`,
which stands for `x` if `b` is true and for the formal inverse of `x` if `b` is false; `bar` is the
formal inverse of a letter. -/

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.FreeWords2.Shared

open FreeGroup FreeWords1.Shared FreeWords1.JunctionCancellation FreeWords1.ReducedProduct

variable {X : Type*}

/-- A removal step replaces `p y y⁻¹ q` by `p q`. -/
theorem step_iff {u v : List (X × Bool)} :
    Red.Step u v ↔ ∃ p y q, u = p ++ y :: bar y :: q ∧ v = p ++ q := by
  constructor
  · rintro ⟨⟩
    exact ⟨_, _, _, rfl, rfl⟩
  · rintro ⟨p, y, q, rfl, rfl⟩
    exact .not

theorem step_mk (p : List (X × Bool)) (y : X × Bool) (q : List (X × Bool)) :
    Red.Step (p ++ y :: bar y :: q) (p ++ q) := step_iff.mpr ⟨p, y, q, rfl, rfl⟩

/-- A removal step on `P y y⁻¹ Q` deletes a pair inside `P`, or a pair inside `Q`, or a pair that
contains one of the two marked letters; in the last case the result is `P Q`. -/
theorem step_cases {P Q W : List (X × Bool)} {y : X × Bool}
    (h : Red.Step (P ++ y :: bar y :: Q) W) :
    (∃ P', Red.Step P P' ∧ W = P' ++ y :: bar y :: Q) ∨
    (∃ Q', Red.Step Q Q' ∧ W = P ++ y :: bar y :: Q') ∨ W = P ++ Q := by
  obtain ⟨p, z, q, e, rfl⟩ := step_iff.mp h
  rcases List.append_eq_append_iff.mp e with ⟨m, rfl, h₂⟩ | ⟨m, rfl, h₂⟩
  · -- the deleted pair starts at the place of `y` or later
    rcases m with _ | ⟨a, _ | ⟨b, m⟩⟩
    · simp only [List.nil_append, List.cons.injEq] at h₂
      obtain ⟨rfl, -, rfl⟩ := h₂
      simp
    · -- the pair is `y⁻¹` and the first letter of `Q`
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h₂
      obtain ⟨rfl, rfl, rfl⟩ := h₂
      simp
    · simp only [List.cons_append, List.cons.injEq] at h₂
      obtain ⟨rfl, rfl, rfl⟩ := h₂
      exact .inr (.inl ⟨m ++ q, step_mk m z q, by simp⟩)
  · -- the deleted pair starts inside `P`
    rcases m with _ | ⟨a, _ | ⟨b, m⟩⟩
    · simp only [List.nil_append, List.cons.injEq] at h₂
      obtain ⟨rfl, -, rfl⟩ := h₂
      simp
    · -- the pair is the last letter of `P` and `y`
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h₂
      obtain ⟨rfl, rfl, rfl⟩ := h₂
      simp
    · simp only [List.cons_append, List.cons.injEq] at h₂
      obtain ⟨rfl, rfl, rfl⟩ := h₂
      exact .inl ⟨p ++ m, step_mk p z m, by simp⟩

/-- The theorem on the uniqueness of the reduced form, for words in `X`. -/
structure UniqueReducedForm (X : Type*) : Prop where
  /-- Every word reduces to exactly one reduced word. -/
  existsUnique : ∀ w : List (X × Bool), ∃! μ, Red w μ ∧ IsReduced μ
  /-- Two removal sequences from `w` that end at reduced words end at the same word. -/
  sequences : ∀ (w μ₁ μ₂ : List (X × Bool)) (m n : ℕ), Steps m w μ₁ → Steps n w μ₂ →
    IsReduced μ₁ → IsReduced μ₂ → μ₁ = μ₂
  /-- The reduced form of `w` is `w` exactly when `w` is reduced. -/
  eq_self_iff : ∀ w μ : List (X × Bool), Red w μ → IsReduced μ → (μ = w ↔ IsReduced w)

/-- The theorem follows from "at least one" and "at most one". -/
theorem UniqueReducedForm.of_atMostOne
    (ex : ∀ w : List (X × Bool), ∃ μ, Red w μ ∧ IsReduced μ)
    (one : ∀ w μ₁ μ₂ : List (X × Bool), Red w μ₁ → Red w μ₂ → IsReduced μ₁ → IsReduced μ₂ →
      μ₁ = μ₂) : UniqueReducedForm X where
  existsUnique w := by
    obtain ⟨μ, h, r⟩ := ex w
    exact ⟨μ, ⟨h, r⟩, fun ν hν => one w ν μ hν.1 h hν.2 r⟩
  sequences w μ₁ μ₂ _ _ h₁ h₂ r₁ r₂ := one w μ₁ μ₂ h₁.red h₂.red r₁ r₂
  eq_self_iff w μ h r := ⟨fun e => e ▸ r, fun hw => one w μ w h .refl r hw⟩

/-- The empty word as a reduced word. -/
def eps : ReducedWord X := ⟨[], .nil⟩

theorem isReduced_cons {y : X × Bool} {r : List (X × Bool)} :
    IsReduced (y :: r) ↔ IsReduced r ∧ r.head? ≠ some (bar y) := by
  have := isReduced_append (u := [y]) (v := r)
  simp only [List.singleton_append] at this
  rw [this]
  cases r <;> simp

open Classical in
/-- The letter `y` acts on a reduced word: it cancels a first letter `y⁻¹`, and is put in front
otherwise. -/
noncomputable def act (y : X × Bool) (r : ReducedWord X) : ReducedWord X :=
  if h : r.1.head? = some (bar y) then ⟨r.1.tail, r.2.infix (List.tail_suffix _).isInfix⟩
  else ⟨y :: r.1, isReduced_cons.mpr ⟨r.2, h⟩⟩

theorem act_cancel {y : X × Bool} {r r' : ReducedWord X} (h : r.1 = bar y :: r'.1) :
    act y r = r' := by
  have h' : r.1.head? = some (bar y) := by rw [h]; rfl
  exact (dite_eq_left h').trans (Subtype.ext (by simp [h]))

theorem act_put {y : X × Bool} {r : ReducedWord X} (h : r.1.head? ≠ some (bar y)) :
    (act y r).1 = y :: r.1 :=
  congrArg Subtype.val (dite_eq_right h)

/-- A letter and its inverse act inversely. -/
theorem act_bar_act (y : X × Bool) (r : ReducedWord X) : act (bar y) (act y r) = r := by
  by_cases h : r.1.head? = some (bar y)
  · obtain ⟨t, ht⟩ := List.head?_eq_some_iff.mp h
    have red := r.2
    rw [ht, isReduced_cons] at red
    rw [act_cancel (r' := ⟨t, red.1⟩) ht]
    exact Subtype.ext ((act_put red.2).trans ht.symm)
  · exact act_cancel (by rw [act_put h, bar_bar])

/-- The permutation of the set of reduced words given by a letter. -/
noncomputable def perm (y : X × Bool) : Equiv.Perm (ReducedWord X) where
  toFun := act y
  invFun := act (bar y)
  left_inv := act_bar_act y
  right_inv r := by simpa using act_bar_act (bar y) r

theorem perm_bar (y : X × Bool) : perm (bar y) = (perm y)⁻¹ := by
  ext r
  rfl

/-- The permutation of a word `y₁ ⋯ yₙ` is the composite of those of its letters. -/
noncomputable def permWord (w : List (X × Bool)) : Equiv.Perm (ReducedWord X) :=
  (w.map perm).prod

theorem permWord_append (u v : List (X × Bool)) :
    permWord (u ++ v) = permWord u * permWord v := by simp [permWord]

theorem permWord_cons (y : X × Bool) (v : List (X × Bool)) :
    permWord (y :: v) = perm y * permWord v := by simp [permWord]

/-- Deleting inverse pairs does not change the permutation of a word. -/
theorem permWord_red {w v : List (X × Bool)} (h : Red w v) : permWord w = permWord v := by
  induction h with
  | refl => rfl
  | tail _ s ih =>
    obtain ⟨p, y, q, rfl, rfl⟩ := step_iff.mp s
    rw [ih, permWord_append, permWord_cons, permWord_cons, perm_bar, mul_inv_cancel_left,
      permWord_append]

/-- A reduced word carries the empty word to itself. -/
theorem permWord_eps (r : ReducedWord X) : permWord r.1 eps = r := by
  obtain ⟨r, hr⟩ := r
  induction r with
  | nil => rfl
  | cons y t ih =>
    have red := isReduced_cons.mp hr
    rw [permWord_cons, Equiv.Perm.mul_apply, ih red.1]
    exact Subtype.ext (act_put red.2)

end Arche.Lessons.GroupProofs.FreeWords2.Shared
