import Arche.Lessons.Next.N1Cancel.Addition

set_option autoImplicit false

namespace Arche.Developments.TheHalfTurn.Claim2

/-!
A divisible group with an element of finite order is not the addition of a ring. The group of angles
is `ℝ/ℤ`, here `AddCircle (1 : ℝ)`.
-/

open Arche.Lessons.Next.N1Cancel

/-- Let `A` be an abelian group and `n ≥ 1`, let every element of `A` be `n a'` for some `a'`, and let
`t ≠ 0` have `n t = 0`. Then no ring with identity has the additive group `A`. For the angles the
conditions hold for every `n ≥ 2`, so also for `n = 2`; hence the angles are not the addition of a
ring. For `n = 1` the second condition fails in every group. -/
theorem certificate :
    (∀ (A : Type*) [inst : AddCommGroup A] (n : ℕ), 1 ≤ n → (∀ a : A, ∃ a' : A, a = n • a') →
      (∃ t : A, t ≠ 0 ∧ n • t = 0) → ¬ ∃ r : Ring A, r.toAddCommGroup = inst) ∧
    (∀ n : ℕ, 2 ≤ n → (∀ a : AddCircle (1 : ℝ), ∃ a' : AddCircle (1 : ℝ), a = n • a') ∧
      ∃ t : AddCircle (1 : ℝ), t ≠ 0 ∧ n • t = 0) ∧
    (¬ ∃ r : Ring (AddCircle (1 : ℝ)),
      r.toAddCommGroup = (inferInstance : AddCommGroup (AddCircle (1 : ℝ)))) ∧
    ∀ (A : Type*) [AddCommGroup A], ¬ ∃ t : A, t ≠ 0 ∧ 1 • t = 0 := by
  refine ⟨?_, ?_, Addition.divisible.{0}.2.2.2.2, ?_⟩
  · rintro A inst n - div ⟨t, ht, hnt⟩
    exact Addition.no_ring div ht hnt
  · intro n hn
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    refine ⟨fun a => ?_, ((1 / n : ℝ) : AddCircle (1 : ℝ)), fun h => ?_, ?_⟩
    · obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective a
      refine ⟨((x / n : ℝ) : AddCircle (1 : ℝ)), ?_⟩
      rw [← AddCircle.coe_nsmul]
      congr 1
      rw [nsmul_eq_mul]; field_simp
    · obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h
      rw [zsmul_eq_mul, mul_one, eq_div_iff hn0] at hk
      have hk' : k * (n : ℤ) = 1 := by exact_mod_cast hk
      have hu := Int.isUnit_iff.mp (IsUnit.of_mul_eq_one_right k hk')
      omega
    · rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff]
      exact ⟨1, by rw [nsmul_eq_mul, one_zsmul]; field_simp⟩
  · rintro A _ ⟨t, ht, h⟩
    exact ht (by rwa [one_nsmul] at h)

end Arche.Developments.TheHalfTurn.Claim2
