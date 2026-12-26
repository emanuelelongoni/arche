import Arche.Lessons.Next.N1Circle.Cut
import Arche.Lessons.Next.N1Circle.FiveHalf

namespace Arche.Lessons.Astra.ClaimsDevRingCircleCutOnePointRemoved2.General

open Arche.Lessons.Next.N1Circle
open Arche.Lessons.Next.N1Circle.FiveHalf

/-- A nonzero nonunit in ℤ[√-5] has norm at least four. -/
private theorem large (a b : ℤ) (hn : el a b ≠ 0) (hu : ¬ IsUnit (el a b)) :
    4 ≤ a ^ 2 + 5 * b ^ 2 := by
  by_cases hb : b = 0
  · subst b
    have h₀ : a ≠ 0 := by
      rintro rfl
      exact hn (Subtype.ext (by simp [el]))
    have h₁ : a ≠ 1 := by
      rintro rfl
      exact hu ((show el 1 0 = 1 by apply Subtype.ext; simp [el]).symm ▸ isUnit_one)
    have h₂ : a ≠ -1 := by
      rintro rfl
      apply hu
      rw [show el (-1) 0 = -1 by apply Subtype.ext; simp [el]]
      exact isUnit_one.neg
    have ha : a ≤ -2 ∨ 2 ≤ a := by omega
    rcases ha with ha | ha <;> nlinarith
  · have hb' : b ≤ -1 ∨ 1 ≤ b := by omega
    rcases hb' with hb' | hb' <;> nlinarith [sq_nonneg a]

private theorem three : Irreducible (3 : R) := by
  have hn : (3 : R) ≠ 0 := by
    intro h
    have he := congrArg (fun z : R => (z : ℂ)) h
    change (3 : ℂ) = 0 at he
    norm_num at he
  constructor
  · intro hu
    have h := hu.map inc
    rw [map_ofNat, fiveHalf.2.2.2.1.2.1] at h
    exact fiveHalf.2.2.1.2.1.not_isUnit (isUnit_of_mul_isUnit_right h)
  · intro x y he
    obtain ⟨a, b, rfl⟩ := exists_el x
    obtain ⟨c, d, rfl⟩ := exists_el y
    by_contra! h
    have h₁ := large a b (left_ne_zero_of_mul (he ▸ hn)) h.1
    have h₂ := large c d (right_ne_zero_of_mul (he ▸ hn)) h.2
    rw [el_mul, show (3 : R) = el 3 0 by apply Subtype.ext; simp [el]; rfl] at he
    have e := coords_unique (a := 3) (b := 0) (c := a*c - 5*(b*d)) (d := a*d + b*c)
      (congrArg (fun z : R => (z : ℂ)) he)
    have h₃ : (a ^ 2 + 5 * b ^ 2) * (c ^ 2 + 5 * d ^ 2) = 9 := by
      calc
        _ = (a*c - 5*(b*d))^2 + 5*(a*d + b*c)^2 := by ring
        _ = 9 := by rw [← e.1, ← e.2]; norm_num
    nlinarith

/-- The two universal implications and counterexamples to the other two options. -/
theorem general :
    (∀ (A : Type*) [CommRing A] [IsDomain A] (f : A), f ≠ 0 →
      IsPrincipalIdealRing A → IsPrincipalIdealRing (Localization.Away f)) ∧
    (∀ (A : Type*) [CommRing A] [IsDomain A] (f : A), IsUnit f →
      Function.Bijective (algebraMap A (Localization.Away f))) ∧
    (Irreducible (2 : ℤ) ∧ IsUnit (algebraMap ℤ (Localization.Away (2 : ℤ)) 2)) ∧
    (Irreducible (3 : R) ∧ inc 3 = half * (1 + wH) * (1 - wH) ∧
      ¬ IsUnit (half * (1 + wH)) ∧ ¬ IsUnit (1 - wH) ∧ ¬ Irreducible (inc 3)) ∧
    ¬ UniqueFactorizationMonoid (Localization.Away (1 : Trig)) := by
  have h₁ : ¬ IsUnit (half * (1 + wH)) := fun h =>
    fiveHalf.2.2.1.1.not_isUnit (isUnit_of_mul_isUnit_right h)
  have h₂ := fiveHalf.2.2.1.2.1.not_isUnit
  have he : inc 3 = half * (1 + wH) * (1 - wH) := by
    rw [map_ofNat]
    exact fiveHalf.2.2.2.1.2.1
  refine ⟨?_, ?_, ⟨(by norm_num : Prime (2 : ℤ)).irreducible, ?_⟩,
    ⟨three, he, h₁, h₂, fun h => (h.isUnit_or_isUnit he).elim h₁ h₂⟩, ?_⟩
  · intro A _ _ f hf hA
    refine (Localisation.fractions_pid (Submonoid.powers f) (Localization.Away f) ?_).2
    rintro ⟨k, hk⟩
    exact pow_ne_zero k hf hk
  · intro A _ _ f hf
    exact (IsLocalization.atUnit A (Localization.Away f) f hf).bijective
  · exact IsLocalization.Away.algebraMap_isUnit _
  · exact Cut.not_unique one_ne_zero (fun t => by simp)

end Arche.Lessons.Astra.ClaimsDevRingCircleCutOnePointRemoved2.General
