import Arche.Drills.Items.HiddenSix

namespace Arche.Lessons.Astra.ClaimsDevRingGaussWorldsThreeTables2.Fault
open Arche.Drills.Items.HiddenSix

/-- The inference in the last line uses only arithmetic on the norms. -/
private lemma factors (a b : ℤ) (ha : 0 ≤ a) (h₁ : a ≠ 1) (h₂ : b ≠ 1)
    (e : a*b = 9) : a = 3 ∧ b = 3 := by
  have h : a ≤ 9 := Int.le_of_dvd (by norm_num) ⟨b,e.symm⟩
  interval_cases a <;> omega

theorem which_line_fails :
    (3 : D) ∣ (1+w)*(1-w) ∧ (1+w)*(1-w) = 6 ∧
    ¬ (3 : D) ∣ 1+w ∧ ¬ (3 : D) ∣ 1-w ∧ ¬ Prime (3 : D) ∧
    (¬ ∃ a b : D, 3 = a*b ∧ ¬ IsUnit a ∧ ¬ IsUnit b) ∧
    (∀ a b : D, 3 = a*b → ¬ IsUnit a → ¬ IsUnit b → a.norm = 3 ∧ b.norm = 3) ∧
    (∀ x y : ℤ, x^2 + 5*y^2 ≠ 3) ∧
    (∀ z : D, z.norm = z.re^2 + 5*z.im^2) ∧
    (∀ a b : D, (a*b).norm = a.norm * b.norm) ∧
    (∀ z : D, IsUnit z ↔ z = 1 ∨ z = -1) := by
  obtain ⟨_,_,_,_,_,neither,_,⟨div,prod⟩,no⟩ := three_fails_too
  have last (a b : D) (e : 3 = a*b) (ha : ¬ IsUnit a) (hb : ¬ IsUnit b) :
      a.norm = 3 ∧ b.norm = 3 := by
    apply factors _ _ (size_nonneg a)
    · exact fun h => ha ((unit_iff a).mpr (size_one h))
    · exact fun h => hb ((unit_iff b).mpr (size_one h))
    rw [← Zsqrtd.norm_mul, ← e]
    decide
  refine ⟨div,prod,fun h => neither (.inl h),fun h => neither (.inr h),
    fun hp => neither (hp.dvd_or_dvd div),?_,last,fun x y => no ⟨x,y⟩,
    size,Zsqrtd.norm_mul,unit_iff⟩
  rintro ⟨a,b,e,ha,hb⟩
  exact no a ((size a).symm.trans (last a b e ha hb).1)

end Arche.Lessons.Astra.ClaimsDevRingGaussWorldsThreeTables2.Fault
