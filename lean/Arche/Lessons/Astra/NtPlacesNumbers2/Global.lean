import Arche.Lessons.Astra.NtPlacesNumbers2.Residue
import Arche.Lessons.Astra.NtPlacesNumbers2.Units
import Arche.Lessons.Astra.NtPlacesNumbers2.Small
import Arche.Lessons.Astra.NtPlacesNumbers2.Remainders

/-! Nonexistence for the rational affine chart needed in part (c), with the ideal and unit steps discharged in the cubic field. -/

noncomputable section
namespace Arche.Lessons.Astra.NtPlacesNumbers2.Global

open Function Module NumberField
open scoped Classical NumberField
open Arche.Lessons.Astra.NtPlacesNumbers2 Arche.Lessons.Astra.NtPlacesNumbers2.Shared


open Ideal Delta
variable {K : Type*} [Field K] [NumberField K] (m : Model K)

theorem factor {x y z : ℤ} (e : x^3+6*y^3=10*z^3) (nz : z ≠ 0) (cop : Primitive.cop x y) :
    ∃ (i : ℕ) (b : 𝓞 K), lin m x y = Epsilon.eps m^i*delta m*b^3 := by
  obtain ⟨b,h,n⟩ := Delta.quotient m e
  have div : Ideal.span {b} ∣ Ideal.span {lin m x y} := by
    rw [h,← Ideal.span_singleton_mul_span_singleton]
    exact dvd_mul_left _ _
  have norm : absNorm (Ideal.span {b}) = z.natAbs^3 := by
    rw [absNorm_span_singleton,n,Int.natAbs_pow]
  obtain ⟨J,r⟩ := IdealCube.cube (IdealCube.sub (Residue.regular m cop) div)
    (Int.natAbs_pos.mpr nz).ne' norm
  have : IsPrincipalIdealRing (𝓞 K) := Small.principal m
  obtain ⟨a,ha⟩ := Submodule.IsPrincipal.principal J
  rw [ha,← Ideal.submodule_span_eq,Ideal.span_singleton_pow] at r
  obtain ⟨u,eu⟩ := Ideal.span_singleton_eq_span_singleton.mp r.symm
  obtain ⟨i,v,_,ev⟩ := Units.modulo_cubes m u
  refine ⟨i,a*v,?_⟩
  rw [h,← eu,ev]
  ring

include m in
theorem no_reduced : ¬ Primitive.Reduced := by
  rintro ⟨x,y,z,e,nz,cop⟩
  obtain ⟨i,b,h⟩ := factor m e nz cop
  exact Remainders.impossible m cop i b h

theorem affine (x y : ℚ) : 3*x^3 + 4*y^3 ≠ 5 := by
  intro h
  obtain ⟨L,field,nf,⟨data⟩⟩ := exists_model
  apply no_reduced data
  apply Primitive.clear (x := 2*y) (y := x)
  linear_combination 2*h

end Arche.Lessons.Astra.NtPlacesNumbers2.Global
