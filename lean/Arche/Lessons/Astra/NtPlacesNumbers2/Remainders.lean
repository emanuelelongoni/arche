import Arche.Lessons.Astra.NtPlacesNumbers2.Delta
import Arche.Lessons.Astra.NtPlacesNumbers2.Epsilon
import Arche.Lessons.Astra.NtPlacesNumbers2.Primitive

/-! Modulo three, the unit disappears and the cube becomes a scalar. Its missing t² coefficient forces both original integers to vanish modulo three. -/

noncomputable section
namespace Arche.Lessons.Astra.NtPlacesNumbers2.Remainders

open Function Module NumberField
open scoped Classical NumberField
open Arche.Lessons.Astra.NtPlacesNumbers2 Arche.Lessons.Astra.NtPlacesNumbers2.Shared


open Epsilon Delta
variable {K : Type*} [Field K] [NumberField K] (m : Model K)

include m in
theorem number (b : 𝓞 K) : ∃ a : ℤ, ∃ d : 𝓞 K, b^3 = a + 3*d := by
  obtain ⟨x,y,z,rfl⟩ := Basis.spanZ m b
  let w := (y:𝓞 K) + z*m.t
  have eq : elem m x y z = (x:𝓞 K) + m.t*w := by unfold elem w; ring
  refine ⟨x^3,x^2*m.t*w + x*(m.t*w)^2 + 2*w^3,?_⟩
  rw [eq]; push_cast
  linear_combination w^3*m.cube

theorem unit (i : ℕ) : ∃ u : 𝓞 K, eps m^i = 1+3*u := by
  have d : 3 ∣ eps m - 1 :=
    ⟨m.t^2-2*m.t,by unfold eps elem; push_cast; ring⟩
  have e := d.trans (sub_dvd_pow_sub_pow (eps m) 1 i)
  rw [one_pow] at e
  obtain ⟨u,h⟩ := e
  exact ⟨u,by linear_combination h⟩

theorem impossible {x y : ℤ} (cop : Primitive.cop x y) (i : ℕ) (b : 𝓞 K)
    (e : lin m x y = eps m^i*delta m*b^3) : False := by
  obtain ⟨a,d,ed⟩ := number m b
  obtain ⟨u,eu⟩ := unit m i
  have eq : lin m x y - (a:𝓞 K)*delta m =
      3 * (delta m*(d + u*b^3)) := by
    rw [e,eu,ed]
    ring
  obtain ⟨r,s,t,h⟩ := Basis.spanZ m (delta m*(d+u*b^3))
  rw [h] at eq
  have c : elem m (x+2*a) (y-3*a) a = elem m (3*r) (3*s) (3*t) := by
    unfold elem
    push_cast
    unfold lin delta elem at eq
    linear_combination eq
  obtain ⟨ca,cb,cc⟩ := coeffs m c
  apply cop 3 (by decide)
  push_cast
  omega

end Arche.Lessons.Astra.NtPlacesNumbers2.Remainders
