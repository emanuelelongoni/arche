import Arche.Lessons.Rings.GaussianQuotients

namespace Arche.Lessons.Astra.ClaimsDevRingGaussWorldsThreeTables2.Euclid
open Arche.Gauss

/-- Universal property, allowing all unit multiples of a gcd. -/
def IsGCD (d : GaussianInt) : Prop :=
  ∀ z : GaussianInt, z ∣ d ↔ z ∣ (89 : G) ∧ z ∣ 34+i

theorem euclid_with_i :
    (34:ℕ)^2 + 1 = 13 * 89 ∧
    (89:G) = 3 * (34+i) - (13+3*i) ∧
    34+i = 3 * (13+3*i) - (5+8*i) ∧
    13+3*i = (1-i) * (5+8*i) ∧
    N (13+3*i) < N (34+i) ∧ N (5+8*i) < N (13+3*i) ∧
    IsGCD (5+8*i) ∧
    (89:ℕ) = 5^2 + 8^2 ∧
    5-8*i ∣ (89:G) ∧ ¬ 5-8*i ∣ 34+i ∧
    ¬ IsGCD (5-8*i) ∧ ¬ IsGCD 1 ∧ ¬ IsGCD (34+i) := by
  have first : (89:G) = 3 * (34+i) - (13+3*i) := rfl
  have second : 34+i = 3 * (13+3*i) - (5+8*i) := rfl
  have last : 13+3*i = (1-i) * (5+8*i) := rfl
  have h : IsGCD (5+8*i) := by
    intro z
    constructor
    · intro hd
      have hr : z ∣ 13+3*i := last.symm ▸ dvd_mul_of_dvd_right hd (1-i)
      have hb : z ∣ 34+i := second.symm ▸ dvd_sub (dvd_mul_of_dvd_right hr 3) hd
      exact ⟨first.symm ▸ dvd_sub (dvd_mul_of_dvd_right hb 3) hr,hb⟩
    · rintro ⟨ha,hb⟩
      have hr : z ∣ 13+3*i := by
        have t := dvd_sub (dvd_mul_of_dvd_right hb 3) ha
        rw [first,sub_sub_cancel] at t
        exact t
      have t := dvd_sub (dvd_mul_of_dvd_right hr 3) hb
      rw [second,sub_sub_cancel] at t
      exact t
  have notdiv : ¬ 5-8*i ∣ 34+i := by
    intro hd
    have t := mul_dvd_mul_left (5+8*i) hd
    change (((89 : ℤ) : G) ∣ (⟨162,277⟩ : G)) at t
    exact (by decide : ¬ (89:ℤ) ∣ 277) ((Zsqrtd.intCast_dvd _ _).mp t).2
  refine ⟨rfl,first,second,last,by decide,by decide,h,rfl,⟨5+8*i,rfl⟩,notdiv,
    fun g => notdiv (((g _).mp (dvd_refl _)).2),?_,?_⟩
  · intro g
    have u := isUnit_of_dvd_one ((g _).mpr ((h _).mp (dvd_refl _)))
    exact (by decide : N (5+8*i) ≠ 1) (unit.mpr u)
  · intro g
    obtain ⟨q,hq⟩ := ((g _).mp (dvd_refl _)).1
    have t : N (34+i) ∣ N 89 := ⟨q |> N, by rw [hq,normMul]⟩
    exact (by decide : ¬ (13*89:ℕ) ∣ 89^2) t

end Arche.Lessons.Astra.ClaimsDevRingGaussWorldsThreeTables2.Euclid
