import Arche.Lessons.CommutativeRings.FalseNakayama

namespace Arche.Lessons.Astra.ClaimsDevRingNearFewestHundredColumns2.Columns

open Arche.Lessons.CommutativeRings.FalseNakayama IsLocalRing IsLocalization

private lemma unit (n : ℤ) (h : Odd n) : IsUnit (algebraMap ℤ A n) :=
  map_units A (show two.primeCompl from ⟨n, (witness.1 n).mpr h⟩)

private lemma noHalf : ¬ (2 : A) ∣ 1 := by
  intro h
  have e := (witness.2.2.1 (maximalIdeal A)).mp inferInstance
  exact (inferInstance : (maximalIdeal A).IsMaximal).ne_top
    (e.trans (Ideal.span_singleton_eq_top.mpr (isUnit_of_dvd_one h)))

/-- The two row equations express the columns spanning every target. -/
theorem which_columns_span :
    (∀ n : ℤ, n ∈ two.primeCompl ↔ Odd n) ∧
    (∀ x y : A, ∃ a b : A, 3*a + 2*b = x ∧ 4*a + 5*b = y) ∧
    (∀ x y : A, ∃ a b : A, 2*a + b = x ∧ a + 2*b = y) ∧
    (¬ ∀ x y : A, ∃ a b : A, a + b = x ∧ a + b = y) ∧
    (¬ ∀ x y : A, ∃ a b : A, a + 3*b = x ∧ 3*a + b = y) ∧
    (∀ x y : A, ∃ a b c : A, 2*a + b = x ∧ 4*a + b + c = y) ∧
    (∀ x y : ℚ, ∃ a b : ℚ, a + 3*b = x ∧ 3*a + b = y) ∧
    (!![3,2;4,5] : Matrix (Fin 2) (Fin 2) ℤ).det = 7 ∧
    (!![2,1;1,2] : Matrix (Fin 2) (Fin 2) ℤ).det = 3 ∧
    (!![1,1;1,1] : Matrix (Fin 2) (Fin 2) ℤ).det = 0 ∧
    (!![1,3;3,1] : Matrix (Fin 2) (Fin 2) ℤ).det = -8 := by
  refine ⟨witness.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    have hu : IsUnit (7 : A) := by simpa using unit 7 (by decide)
    obtain ⟨r, hr⟩ := (show (7 : A) ∣ 1 from hu.dvd)
    refine ⟨r*(5*x-2*y),r*(3*y-4*x), ?_, ?_⟩
    · linear_combination -x * hr
    · linear_combination -y * hr
  · intro x y
    have hu : IsUnit (3 : A) := by simpa using unit 3 (by decide)
    obtain ⟨r, hr⟩ := (show (3 : A) ∣ 1 from hu.dvd)
    refine ⟨r*(2*x-y),r*(2*y-x), ?_, ?_⟩
    · linear_combination -x * hr
    · linear_combination -y * hr
  · intro h
    obtain ⟨a,b,e,f⟩ := h 1 0
    exact one_ne_zero (e.symm.trans f)
  · intro h
    obtain ⟨a,b,e,f⟩ := h 1 0
    exact noHalf ⟨b-a, by linear_combination f - e⟩
  · intro x y
    exact ⟨0,x,y-x, by ring, by ring⟩
  · intro x y
    exact ⟨(3*y-x)/8, (3*x-y)/8, by ring, by ring⟩
  all_goals norm_num [Matrix.det_fin_two]

end Arche.Lessons.Astra.ClaimsDevRingNearFewestHundredColumns2.Columns
