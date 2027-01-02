import Arche.Lessons.Astra.NtPlacesNumbers2.Norm

/-! Divide the linear factor by (2 − t)(t − 1) before taking cube roots of ideals. Its quotient has cube norm. -/

noncomputable section
namespace Arche.Lessons.Astra.NtPlacesNumbers2.Delta

open Function Module NumberField
open scoped Classical NumberField
open Arche.Lessons.Astra.NtPlacesNumbers2 Arche.Lessons.Astra.NtPlacesNumbers2.Shared

variable {K : Type*} [Field K] [NumberField K] (m : Model K)

def lin (x y : ℤ) := (x : 𝓞 K) + y*m.t

def delta := (2-m.t)*(m.t-1)

theorem norm_delta : Algebra.norm ℤ (delta m) = 10 := by
  rw [show delta m = elem m (-2) 3 (-1) by unfold delta elem; push_cast; ring,Norm.normZ]
  decide

theorem norm_lin (x y : ℤ) : Algebra.norm ℤ (lin m x y) = x^3+6*y^3 := by
  simpa [elem,lin] using Norm.normZ m x y 0

theorem residues {x y z : ℤ} (e : x^3+6*y^3=10*z^3) : (2:ℤ) ∣ x ∧ (5:ℤ) ∣ x+y := by
  have two : (x:ZMod 2)^3+6*(y:ZMod 2)^3=10*(z:ZMod 2)^3 := by
    simpa using congrArg (Int.castRingHom (ZMod 2)) e
  have five : (x:ZMod 5)^3+6*(y:ZMod 5)^3=10*(z:ZMod 5)^3 := by
    simpa using congrArg (Int.castRingHom (ZMod 5)) e
  have h2 : (x:ZMod 2) = 0 := (by decide : ∀ a b c : ZMod 2, a^3+6*b^3=10*c^3 → a=0) _ _ _ two
  have h5 : (x:ZMod 5)+(y:ZMod 5) = 0 :=
    (by decide : ∀ a b c : ZMod 5, a^3+6*b^3=10*c^3 → a+b=0) _ _ _ five
  rw [← Int.cast_add] at h5
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd x 2).mp h2,
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp h5⟩

theorem divides {x y z : ℤ} (e : x^3+6*y^3=10*z^3) : delta m ∣ lin m x y := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := residues e
  have cop : IsCoprime (2-m.t) (m.t-1) := ⟨1,1,by ring⟩
  apply cop.mul_dvd
  · have d : 2-m.t ∣ 2 := ⟨4+2*m.t+m.t^2,by linear_combination m.cube⟩
    have dt : 2-m.t ∣ m.t := by simpa using dvd_sub d (dvd_refl (2-m.t))
    rw [lin,ha]; push_cast
    exact dvd_add (d.trans (dvd_mul_right _ _)) (dt.trans (dvd_mul_left _ _))
  · have d : m.t-1 ∣ 5 := ⟨m.t^2+m.t+1,by linear_combination -m.cube⟩
    have h : m.t-1 ∣ (x:𝓞 K)+y := by
      rw [← Int.cast_add,hb]; push_cast; exact d.trans (dvd_mul_right _ _)
    convert dvd_add h (dvd_mul_left (m.t-1) (y:𝓞 K)) using 1
    unfold lin; ring

theorem quotient {x y z : ℤ} (e : x^3+6*y^3=10*z^3) :
    ∃ b : 𝓞 K, lin m x y = delta m*b ∧ Algebra.norm ℤ b = z^3 := by
  obtain ⟨b,h⟩ := divides m e
  have eq := congrArg (Algebra.norm ℤ) h
  rw [map_mul,norm_delta,norm_lin,e] at eq
  exact ⟨b,h,mul_left_cancel₀ (by decide : (10:ℤ) ≠ 0) eq.symm⟩

end Arche.Lessons.Astra.NtPlacesNumbers2.Delta
