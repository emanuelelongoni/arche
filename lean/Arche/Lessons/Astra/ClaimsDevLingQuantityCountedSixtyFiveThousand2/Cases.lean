import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLingQuantityCountedSixtyFiveThousand2.Cases

open Set

abbrev Word (α : Type*) := Set α → Set α → Bool

/-- The statistic can be recovered on the diagonal, so distinct tables give
distinct relations. -/
private theorem tables {α : Type*} (s : Set α → Set α → Set α)
    (hs : ∀ A, s A A = A) :
    {Q : Word α | ∃ g : Set α → Bool, ∀ A B, Q A B = g (s A B)}.ncard =
      Nat.card (Set α → Bool) := by
  let f : (Set α → Bool) → Word α := fun g A B => g (s A B)
  have hin : Function.Injective f := by
    intro g h e
    funext A
    simpa [f, hs] using congrFun (congrFun e A) A
  have eq : {Q : Word α | ∃ g : Set α → Bool, ∀ A B, Q A B = g (s A B)} = range f := by
    ext Q
    constructor
    · rintro ⟨g, hg⟩
      exact ⟨g, (funext fun A => funext (hg A)).symm⟩
    · rintro ⟨g, rfl⟩
      exact ⟨g, fun _ _ => rfl⟩
  rw [eq, ← Nat.card_coe_set_eq, Nat.card_congr (Equiv.ofInjective f hin).symm]

theorem ignore_the_first (α : Type*) [Fintype α] (n : Fintype.card α = 2) :
    Nat.card (Set α) = 4 ∧ Nat.card (Set α × Set α) = 16 ∧
    {Q : Word α | ∃ g : Set α → Bool, ∀ A B, Q A B = g B}.ncard = 16 ∧
    {Q : Word α | ∃ g : Set α → Bool, ∀ A B, Q A B = g (A ∩ B)}.ncard = 16 := by
  classical
  rw [tables (fun _ B => B) (fun _ => rfl), tables (fun A B => A ∩ B) inter_self]
  simp [Nat.card_eq_fintype_card, n]

def count (n : ℕ) := 2 ^ (3 ^ n)

theorem one_more_thing (n : ℕ) :
    3 ^ (n+1) = 3 * 3 ^ n ∧ count (n+1) = count n ^ 3 ∧
    count (n+1) ≠ count n * 3 ∧ count (n+1) ≠ count n * 8 ∧
    count (n+1) ≠ count n ^ 2 ∧
    2 ^ (3 ^ n + 3) = count n * 8 ∧
    count 1 = 8 ∧ count 2 = 512 ∧ count 3 = 134217728 := by
  have e : count (n+1) = count n ^ 3 := by rw [count, count, pow_succ 3, pow_mul]
  have h : 1 < count n := one_lt_pow₀ (by decide : 1 < (2 : ℕ)) (by positivity)
  have t : count n ^ 2 ≠ 8 := by
    by_cases a : count n ≤ 2
    · have := Nat.pow_le_pow_left a 2
      omega
    · have := Nat.pow_le_pow_left (show 3 ≤ count n by omega) 2
      omega
  have p : 3 < count n ^ 2 := by
    have := Nat.pow_le_pow_left (show 2 ≤ count n by omega) 2
    omega
  refine ⟨pow_succ' 3 n, e, ?_, ?_, ?_, by rw [pow_add, count]; rfl, by decide, by decide, by decide⟩
  · rw [e, pow_succ']
    exact ne_of_gt (Nat.mul_lt_mul_of_pos_left p (by omega))
  · rw [e, pow_succ']
    exact fun a => t (Nat.eq_of_mul_eq_mul_left (by omega) a)
  · rw [e]
    exact ne_of_gt (pow_lt_pow_right₀ h (by decide))

end Arche.Lessons.Astra.ClaimsDevLingQuantityCountedSixtyFiveThousand2.Cases
