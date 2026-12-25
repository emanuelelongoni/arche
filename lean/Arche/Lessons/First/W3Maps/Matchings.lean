import Mathlib.Algebra.Group.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-!
Matchings that respect composition, in an ordered set and in a group. The proofs are direct, as in
the prose: evaluate at `a` and `b` in the ordered set, and at the identity in the group.
-/

set_option autoImplicit false

namespace Arche.Lessons.First.W3Maps.Matchings

universe u v

/-! ### Step 1: the ordered set -/

/-- Step 1. Only the two choices `x = a` and `x = b` are used. -/
theorem eq_of_two_choices {P : Type u} [PartialOrder P] {a b : P}
    (at_a : a ≤ a ↔ a ≤ b) (at_b : b ≤ a ↔ b ≤ b) : a = b := by
  have ab : a ≤ b := at_a.mp (le_refl a)
  have ba : b ≤ a := at_b.mpr (le_refl b)
  exact le_antisymm ab ba

section Group

variable {G : Type v} [Group G]

/-- The condition in (b): `τ(gh) = τ(g)h`. -/
def Respects (τ : G → G) : Prop := ∀ g h : G, τ (g * h) = τ g * h

/-! ### Step 2: the group -/

/-- Step 2, existence: `τ(g) = τ(eg) = τ(e)g`. -/
theorem eq_mul {τ : G → G} (hτ : Respects τ) (g : G) : τ g = τ 1 * g := by
  calc
    τ g = τ (1 * g) := by rw [one_mul]
    _ = τ 1 * g := hτ 1 g

/-- Step 2, uniqueness: put `g = e`. -/
theorem eq_value_at_one {τ : G → G} {c' : G} (h : ∀ g, τ g = c' * g) : c' = τ 1 := by
  have at_one : τ 1 = c' * 1 := h 1
  rw [at_one, mul_one]

/-! ### Step 3: the count -/

/-- Step 3: `g ↦ cg` is a bijection, with inverse `g ↦ c⁻¹g`. -/
theorem mul_bijective (c : G) : Function.Bijective fun g : G => c * g :=
  Function.bijective_iff_has_inverse.mpr
    ⟨fun g => c⁻¹ * g, fun g => inv_mul_cancel_left c g, fun g => mul_inv_cancel_left c g⟩

/-- Step 3: `c(gh) = (cg)h`. -/
theorem mul_respects (c : G) : Respects fun g : G => c * g := fun g h => (mul_assoc c g h).symm

/-- Step 3: the elements `c` correspond to the bijections with the condition. By Step 2 there are no
others, and different elements give different maps. -/
def elementsEquiv : G ≃ {τ : G → G // Function.Bijective τ ∧ Respects τ} where
  toFun c := ⟨fun g => c * g, mul_bijective c, mul_respects c⟩
  invFun τ := τ.1 1
  left_inv c := (eq_value_at_one (τ := fun g => c * g) fun _ => rfl).symm
  right_inv τ := Subtype.ext (funext fun g => (eq_mul τ.2.2 g).symm)

/-- The bijective functions are the permutations. -/
noncomputable def bijectionsEquiv (S : Type v) :
    {τ : S → S // Function.Bijective τ} ≃ Equiv.Perm S where
  toFun τ := Equiv.ofBijective τ.1 τ.2
  invFun σ := ⟨σ, σ.bijective⟩
  left_inv _ := rfl
  right_inv _ := Equiv.ext fun _ => rfl

/-- Step 3: a set with three elements has `3! = 6` bijections to itself. -/
theorem card_bijections {S : Type v} (three : Nat.card S = 3) :
    Nat.card {τ : S → S // Function.Bijective τ} = 6 := by
  have : Finite S := Nat.finite_of_card_ne_zero (by rw [three]; decide)
  rw [Nat.card_congr (bijectionsEquiv S), Nat.card_perm, three]
  rfl

/-- Step 3: three of them satisfy the condition. -/
theorem card_respecting (three : Nat.card G = 3) :
    Nat.card {τ : G → G // Function.Bijective τ ∧ Respects τ} = 3 := by
  rw [← Nat.card_congr elementsEquiv, three]

end Group

/-- Certifies `x.cat.maps.matchings.solution`.
* (a) In a partial order, elements with the same lower elements are equal; the second clause says
  that the choices `x = a` and `x = b` are enough.
* (b) For a bijection `τ` with `τ(gh) = τ(g)h` there is exactly one `c` with `τ(g) = cg` for all `g`.
  The second clause names it, `c = τ(e)`, and does not assume that `τ` is a bijection.
* (c) If `G` has three elements, there are `6` bijections `G → G`, and `3` satisfy the condition. -/
theorem matchings :
    (∀ (P : Type u) [PartialOrder P] (a b : P),
      ((∀ x, x ≤ a ↔ x ≤ b) → a = b) ∧
      ((a ≤ a ↔ a ≤ b) → (b ≤ a ↔ b ≤ b) → a = b)) ∧
    (∀ (G : Type v) [Group G] (τ : G → G), (∀ g h, τ (g * h) = τ g * h) →
      (Function.Bijective τ → ∃! c : G, ∀ g, τ g = c * g) ∧
      ∀ c : G, (∀ g, τ g = c * g) ↔ c = τ 1) ∧
    (∀ (G : Type v) [Group G], Nat.card G = 3 →
      Nat.card {τ : G → G // Function.Bijective τ} = 6 ∧
      Nat.card {τ : G → G // Function.Bijective τ ∧ ∀ g h, τ (g * h) = τ g * h} = 3) := by
  refine ⟨fun P _ a b => ⟨fun h => eq_of_two_choices (h a) (h b), eq_of_two_choices⟩,
    fun G _ τ hτ => ⟨fun _ => ⟨τ 1, eq_mul hτ, fun c' h => eq_value_at_one h⟩, fun c => ?_⟩,
    fun G _ three => ⟨card_bijections three, card_respecting three⟩⟩
  refine ⟨eq_value_at_one, ?_⟩
  rintro rfl
  exact eq_mul hτ

end Arche.Lessons.First.W3Maps.Matchings
