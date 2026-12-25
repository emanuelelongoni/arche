import Mathlib.Basic.Finite.Prod
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.OneEqualsTwo.Claim2

/-!
Certificate for the claim `m2` of `dev.alg.laws.rank.one-equals-two`, "The pause on the three laws".
-/

/-- The three laws for a packing `m` and the two maps `l`, `r` that unpack. -/
def Laws {A : Type*} (m : A → A → A) (l r : A → A) : Prop :=
  (∀ x y, l (m x y) = x) ∧ (∀ x y, r (m x y) = y) ∧ ∀ x, m (l x) (r x) = x

/-- With the three laws `m` is a bijection from the pairs of elements to the elements. -/
theorem bijective {A : Type*} {m : A → A → A} {l r : A → A} (h : Laws m l r) :
    Function.Bijective fun p : A × A => m p.1 p.2 :=
  Function.bijective_iff_has_inverse.2
    ⟨fun z => (l z, r z), fun _ => Prod.ext (h.1 _ _) (h.2.1 _ _), h.2.2⟩

/-- The number of the point `(x, y)` on the walk through the grid. -/
def number (x y : ℕ) : ℕ := (x + y) * (x + y + 1) / 2 + y

/-- The diagonal `x + y = s` begins at the number `s (s + 1) / 2`, and the next one `s + 1` later. -/
theorem next_diagonal (s : ℕ) : (s + 1) * (s + 1 + 1) / 2 = s * (s + 1) / 2 + (s + 1) := by
  rw [show (s + 1) * (s + 1 + 1) = s * (s + 1) + (s + 1) * 2 by ring,
    Nat.add_mul_div_right _ _ (by norm_num)]

/-- On a diagonal the walk goes from `(x + 1, y)` to `(x, y + 1)`. -/
theorem step (x y : ℕ) : number x (y + 1) = number (x + 1) y + 1 := by
  unfold number
  rw [show x + (y + 1) = x + 1 + y by ring]
  ring

/-- At the end `(0, y)` of a diagonal it goes to the beginning `(y + 1, 0)` of the next one. -/
theorem turn (y : ℕ) : number (y + 1) 0 = number 0 y + 1 := by
  unfold number
  rw [Nat.add_zero, Nat.zero_add, next_diagonal]
  ring

theorem start_mono : Monotone fun s : ℕ => s * (s + 1) / 2 :=
  monotone_nat_of_le_succ fun s => by rw [next_diagonal]; omega

/-- Points on an earlier diagonal have smaller numbers. -/
theorem lt_of_lt {x y x' y' : ℕ} (h : x + y < x' + y') : number x y < number x' y' := by
  have h1 := start_mono (show x + y + 1 ≤ x' + y' from h)
  have h2 := next_diagonal (x + y)
  simp only at h1
  unfold number
  omega

/-- The walk meets every point exactly once, and every number is used. -/
theorem number_bijective : Function.Bijective fun p : ℕ × ℕ => number p.1 p.2 := by
  constructor
  · rintro ⟨x, y⟩ ⟨x', y'⟩ h
    simp only at h
    have e : x + y = x' + y' := by
      rcases lt_trichotomy (x + y) (x' + y') with c | c | c
      · exact absurd h (lt_of_lt c).ne
      · exact c
      · exact absurd h (lt_of_lt c).ne'
    unfold number at h
    rw [e] at h
    rw [Prod.mk.injEq]
    omega
  · intro z
    induction z with
    | zero => exact ⟨(0, 0), rfl⟩
    | succ z ih =>
      obtain ⟨⟨x, y⟩, h⟩ := ih
      simp only at h
      cases x with
      | zero => exact ⟨(y + 1, 0), by simp only [turn, h]⟩
      | succ x => exact ⟨(x, y + 1), by simp only [step, h]⟩

/-- The claim `m2`. -/
theorem certificate :
    -- a finite set with such `m`, `l`, `r` has at most one element, for with `c` elements there are
    -- `c * c` pairs and as many elements as pairs
    (∀ (A : Type*) (m : A → A → A) (l r : A → A), Laws m l r →
      (Function.Bijective fun p : A × A => m p.1 p.2) ∧
      (Finite A → Nat.card A * Nat.card A = Nat.card A ∧ Nat.card A ≤ 1 ∧ ∀ a b : A, a = b)) ∧
    -- the numbers `0, 1, 2, …`: the walk begins at `(0, 0)`, goes from each point to the next one,
    -- and is a bijection from the pairs to the numbers
    number 0 0 = 0 ∧
    (∀ x y, number x (y + 1) = number (x + 1) y + 1) ∧
    (∀ y, number (y + 1) 0 = number 0 y + 1) ∧
    (Function.Bijective fun p : ℕ × ℕ => number p.1 p.2) ∧
    -- if `l(z)` and `r(z)` are the coordinates of the point with the number `z`, the laws hold
    (∃ l r : ℕ → ℕ, (∀ z, number (l z) (r z) = z) ∧ Laws number l r) ∧
    -- the point `(1, 1)` has the number `4`, so `l(4) = 1` and `r(4) = 1`
    number 1 1 = 4 ∧ ∀ l r : ℕ → ℕ, Laws number l r → l 4 = 1 ∧ r 4 = 1 := by
  refine ⟨fun A m l r h => ⟨bijective h, fun _ => ?_⟩, rfl, step, turn, number_bijective, ?_, rfl,
    fun l r h => ⟨h.1 1 1, h.2.1 1 1⟩⟩
  · have e : Nat.card A * Nat.card A = Nat.card A := by
      rw [← Nat.card_prod]
      exact Nat.card_congr (Equiv.ofBijective _ (bijective h))
    have le : Nat.card A ≤ 1 := by
      by_contra! c
      nlinarith
    have := Finite.card_le_one_iff_subsingleton.1 le
    exact ⟨e, le, fun a b => Subsingleton.elim a b⟩
  · obtain ⟨g, hg, hg'⟩ := Function.bijective_iff_has_inverse.1 number_bijective
    exact ⟨fun z => (g z).1, fun z => (g z).2, hg', fun x y => congrArg Prod.fst (hg (x, y)),
      fun x y => congrArg Prod.snd (hg (x, y)), hg'⟩

end Arche.Developments.OneEqualsTwo.Claim2
