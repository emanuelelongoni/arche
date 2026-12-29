import Arche.Lessons.Astra.NtPlacesNumbers2.Basis

/-! The explicit unit is not a cube. Substitution t = 3 is valid modulo t − 3, whose norm is divisible by 7. -/

noncomputable section
namespace Arche.Lessons.Astra.NtPlacesNumbers2.Epsilon

open Function Module NumberField
open scoped Classical NumberField
open Arche.Lessons.Astra.NtPlacesNumbers2 Arche.Lessons.Astra.NtPlacesNumbers2.Shared

variable {K : Type*} [Field K] [NumberField K] (m : Model K)

def eps := elem m 1 (-6) 3

theorem unit : IsUnit (eps m) := by
  rw [← Ideal.span_singleton_eq_top,← Ideal.absNorm_eq_one_iff,
    Ideal.absNorm_span_singleton,eps,Norm.normZ]
  decide

theorem not_cube (x : 𝓞 K) : x^3 ≠ eps m := by
  intro e
  obtain ⟨a,b,c,h⟩ := Basis.spanZ m x
  let k := a + 3*b + 9*c
  have div : m.t - 3 ∣ x - (k:𝓞 K) := by
    refine ⟨b + c*(m.t+3),?_⟩
    rw [h]; unfold elem k; push_cast; ring
  have sub := div.trans (sub_dvd_pow_sub_pow x (k : 𝓞 K) 3)
  rw [e] at sub
  have ev : m.t - 3 ∣ eps m - 10 := by
    exact ⟨3*m.t+3,by unfold eps elem; push_cast; ring⟩
  have d : m.t - 3 ∣ ((10-k^3 : ℤ) : 𝓞 K) := by
    push_cast
    convert dvd_sub sub ev using 1
    ring
  have n := map_dvd (Algebra.norm ℤ) d
  have norm : Algebra.norm ℤ (m.t - 3) = -21 := by
    rw [show m.t - 3 = elem m (-3) 1 0 by unfold elem; push_cast; ring,Norm.normZ]
    decide
  have cast (u : ℤ) : Algebra.norm ℤ (u : 𝓞 K) = u^3 := by
    simpa [RingOfIntegers.rank,degree m] using Algebra.norm_algebraMap (S := 𝓞 K) u
  rw [norm,cast] at n
  have p : Prime (7:ℤ) := by decide
  have dv := p.dvd_of_dvd_pow ((by decide : (7:ℤ) ∣ -21).trans n)
  have imp : ((10-k^3 : ℤ) : ZMod 7) = 0 := (CharP.intCast_eq_zero_iff _ 7 _).mpr dv
  push_cast at imp
  exact (by decide : ∀ a : ZMod 7, 10 - a^3 ≠ 0) k imp

end Arche.Lessons.Astra.NtPlacesNumbers2.Epsilon
