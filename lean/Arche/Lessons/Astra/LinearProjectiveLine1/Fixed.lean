import Arche.Lessons.CertFour.LinIwasawa.Line
namespace Arche.Lessons.Astra.LinearProjectiveLine1.Fixed
open Matrix OnePoint Arche.Lessons.CertFour.LinIwasawa.Line
open Matrix.ProjGenLinGroup (mk)
open scoped MatrixGroups

variable {F : Type*} [Field F] [DecidableEq F]

def Fix (A : GL (Fin 2) F) (x : OnePoint F) := mk A • x = x
def Two {X : Type*} (f : X → Prop) := ∃ x y, x ≠ y ∧ ∀ z, f z ↔ z = x ∨ z = y
def OneOnly {X : Type*} (f : X → Prop) := ∃! x, f x
def AtMostTwo {X : Type*} (f : X → Prop) := ∃ x y, ∀ z, f z → z = x ∨ z = y

theorem coord (A : GL (Fin 2) F) (z : F) :
    Fix A z ↔ A 1 0*z^2 + (A 1 1 - A 0 0)*z - A 0 1 = 0 := by
  rw [Fix, mk_smul, ← GeneralLinearGroup.fixpointPolynomial_aeval_eq_zero_iff]
  simp [GeneralLinearGroup.fixpointPolynomial]

def point (v : Fin 2 → F) (h : v ≠ 0) :=
  (equivProjectivization F).symm (Projectivization.mk F v h)

theorem eigen (A : GL (Fin 2) F) (v : Fin 2 → F) (h : v ≠ 0) :
    Fix A (point v h) ↔ ∃ t : F, t ≠ 0 ∧ A.val *ᵥ v = t • v := by
  rw [Fix, mk_smul, ← (equivProjectivization F).injective.eq_iff,
    equivProjectivization_smul, point, Equiv.apply_symm_apply, Projectivization.smul_mk,
    Projectivization.mk_eq_mk_iff]
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨u, u.ne_zero, hu.symm⟩
  · rintro ⟨t, ht, he⟩
    exact ⟨Units.mk0 t ht, he.symm⟩

#check quadratic_eq_zero_iff
#check discrim
#check Module.End.hasEigenvalue_iff_isRoot_charpoly
#check Matrix.hasEigenvalue_iff_isRoot_charpoly
#check Projectivization.independent_mk_iff_LinearIndependent
#check LinearIndependent.span_eq_top_of_card_eq_finrank
#check Module.End.HasEigenvalue.exists_hasEigenvector
#check Matrix.charpoly_toLin'
#check Module.End.HasEigenvector.apply_eq_smul
#check LinearIndependent.pair
