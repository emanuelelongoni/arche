import Arche.Lessons.Astra.ClaimsDevGrpCrystalSeventeenFootprints2.Shared
import Arche.Lessons.Astra.GrpCrystalPatterns1.Affine

namespace Arche.Lessons.Astra.ClaimsDevGrpCrystalSeventeenFootprints2.Features
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.ClaimsDevGrpCrystalSeventeenFootprints2.Shared
open Arche.Lessons.Crystals Bieberbach PlaneGroups Rotations
open scoped ComplexConjugate Classical
open Complex (I I_mul_I I_ne_zero)
open Arche.Lessons.Astra.GrpCrystalPatterns1.Shared
open Arche.Lessons.Next.N11Centres TurningHalf


def turnsOver (Γ : Group2) := ∃ g : Γ, dt (lin (g:Motion)) = -1
def mirror (Γ : Group2) :=
  ∃ g : Γ, dt (lin (g:Motion)) = -1 ∧ ∃ x, (g:Motion) x = x

/-- Either sense of quarter turn. -/
def quarter (Γ : Group2) :=
  ∃ g : Γ, (∃ x, (g:Motion) x = x) ∧
    ((∀ z, lin (g:Motion) z = I*z) ∨ ∀ z, lin (g:Motion) z = -I*z)

/-- Fixed set of the reflection remaining when half the shift g² is removed. -/
def axis (g : Motion) : Set ℂ := {x | g x = x + g (g 0)/2}

def bareGlide (Γ : Group2) :=
  ∃ g : Γ, dt (lin (g:Motion)) = -1 ∧ (∀ x, (g:Motion) x ≠ x) ∧
    ¬ ∃ r : Γ, dt (lin (r:Motion)) = -1 ∧ (∃ x, (r:Motion) x = x) ∧
      ∀ x, (r:Motion) x = x ↔ x ∈ axis (g:Motion)

lemma midpoint {g : Motion} (h : dt (lin g) = -1) (x : ℂ) :
    x ∈ axis g ↔ g x + g x = x + g (g x) := by
  have sq : g (g x) = x + g (g 0) := by
    rw [apply_eq g (g x), apply_eq g x, map_add, refl_self h, apply_eq g (g 0), add_assoc]
  change g x = x + g (g 0)/2 ↔ _
  rw [sq]
  constructor
  · intro e; rw [e]; ring
  · intro e; linear_combination e/2

lemma quarter_linear (A : Orth) :
    ((∀ z, A z = I*z) ∨ ∀ z, A z = -I*z) ↔ ∀ z, A (A z) = -z := by
  constructor
  · rintro (e|e) z <;> simp only [e, ← mul_assoc, neg_mul_neg, I_mul_I, neg_one_mul]
  · intro sq
    rcases rot_or_refl A with ⟨-,a,rfl⟩|⟨d,-⟩
    · have h := sq 1
      simp only [rotation_apply,mul_one] at h
      have u : ((a:ℂ)-I)*((a:ℂ)+I) = 0 := by
        rw [show ((a:ℂ)-I)*((a:ℂ)+I) = a.val*a.val-I*I by ring,h,I_mul_I,sub_self]
      rcases mul_eq_zero.mp u with v|v
      · left; intro z; rw [rotation_apply,sub_eq_zero.mp v]
      · right; intro z; rw [rotation_apply,eq_neg_of_add_eq_zero_left v]
    · have h := sq 1
      rw [refl_self d] at h
      norm_num at h
end
end Arche.Lessons.Astra.ClaimsDevGrpCrystalSeventeenFootprints2.Features
