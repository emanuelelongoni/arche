import Arche.Lessons.Astra.TreatisesHalvesZero.Shared
import Arche.Lessons.Surfaces.Legendre


namespace Arche.Lessons.Astra.TreatisesHalvesZero.Angles

open Shared Finset Real
open scoped EuclideanGeometry
variable {α : Type} [DecidableEq α] (M : Surface α)

/-- Each face may be laid out independently. The three angles are in degrees. -/
theorem halves_angle {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (w : Finset α → α → ℝ)
    (flat : ∀ t ∈ M.F, ∃ a b c : α, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ t = {a,b,c} ∧
      ∃ x y z : E, y ≠ x ∧
        w t a = (∠ x y z)*180/π ∧ w t b = (∠ y z x)*180/π ∧ w t c = (∠ z x y)*180/π) :
    (∑ v ∈ M.V, (360 - ∑ t ∈ M.star v, w t v)) = 360 * (M.chi : ℝ) := by
  have eq (t) (ht : t ∈ M.F) : ∑ v ∈ t, w t v = 180 := by
    obtain ⟨a,b,c,ab,ac,bc,rfl,x,y,z,yx,ha,hb,hc⟩ := flat t ht
    rw [sum_insert (by simp [ab,ac]),sum_insert (by simp [bc]),sum_singleton,ha,hb,hc]
    have h := EuclideanGeometry.angle_add_angle_add_angle_eq_pi z yx
    field_simp
    linarith
  have h : 2 * (M.chi : ℝ) = 2 * M.V.card - M.F.card := by exact_mod_cast M.twiceChi
  rw [sum_sub_distrib,M.exchange w,sum_congr (s₁ := M.F) rfl eq]
  simp only [sum_const,nsmul_eq_mul]
  linarith

open Arche.Lessons.Surfaces.Shared Arche.Lessons.Surfaces.Girard
open Arche.Lessons.Surfaces.Sphere Arche.Lessons.Surfaces.Legendre

theorem halves_girard :
    (∀ a b c : Vec, LinearIndependent ℝ ![a,b,c] →
      area 1 (triangle 1 a b c) = ang a b c + ang b c a + ang c a b - π) ∧
    (∀ φ : Fan M.V M.F, (∀ t : M.F, ∀ i, (φ.tri t i).val ∈ t.val) →
      M.chi = 2 ∧ (M.V.card : ℝ) - (M.F.card:ℝ)/2 = 2) := by
  constructor
  · intro a b c li
    simpa using (girard one_pos li).2.2.2.2.2.2
  · intro φ _
    have eq := φ.legendre
    simp only [Fintype.card_coe] at eq
    have h : 2 * (M.chi : ℝ) = 2 * M.V.card - M.F.card := by exact_mod_cast M.twiceChi
    exact ⟨by exact_mod_cast (show (M.chi : ℝ) = 2 by linarith),by linarith⟩

end Arche.Lessons.Astra.TreatisesHalvesZero.Angles
