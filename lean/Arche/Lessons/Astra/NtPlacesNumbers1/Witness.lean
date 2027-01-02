import Arche.Lessons.QuadraticForms.HasseMinkowski
import Arche.Lessons.Places.Selmer
import Arche.Lessons.Astra.NtPlacesNumbers1.Primitive

namespace Arche.Lessons.Astra.NtPlacesNumbers1.Witness
noncomputable section

open Arche.Lessons.QuadraticForms Arche.Lessons.QuadraticForms.Shared
open Representing MvPolynomial

/-- An integral homogeneous cubic in three variables. -/
def f : MvPolynomial (Fin 3) ℤ := C 3 * X 0 ^ 3 + C 4 * X 1 ^ 3 + C 5 * X 2 ^ 3

lemma homogeneous : f.IsHomogeneous 3 :=
  ((IsHomogeneous.mul (isHomogeneous_C _ 3) ((isHomogeneous_X ℤ 0).pow 3)).add
    (IsHomogeneous.mul (isHomogeneous_C _ 4) ((isHomogeneous_X ℤ 1).pow 3))).add
      (IsHomogeneous.mul (isHomogeneous_C _ 5) ((isHomogeneous_X ℤ 2).pow 3))

lemma value {K : Type*} [Field K] (x y z : K) :
    eval₂Hom (Int.castRingHom K) ![x,y,z] f = 3*x^3+4*y^3+5*z^3 := by
  simp [f]

lemma degree : f.totalDegree = 3 := by
  apply homogeneous.totalDegree
  intro h
  have e := value (1:ℚ) 0 0
  rw [h,map_zero] at e
  norm_num at e

/-- Rational points give points at every place, in every degree. -/
def MapsToPlaces : Prop :=
  ∀ (n : ℕ) (g : MvPolynomial (Fin n) ℤ) (x : Fin n → ℚ), x ≠ 0 →
    eval₂Hom (Int.castRingHom ℚ) x g = 0 →
    ∀ v : Place, (fun i => (x i : v.Completion)) ≠ 0 ∧
      eval₂Hom (Int.castRingHom v.Completion) (fun i => (x i : v.Completion)) g = 0

lemma forward : MapsToPlaces := by
  intro n g x ne e v
  constructor
  · intro h
    apply ne
    funext i
    exact_mod_cast (show (x i : v.Completion) = 0 from congrFun h i)
  have z := map_eval₂Hom (Int.castRingHom ℚ) x (algebraMap ℚ v.Completion) g
  rw [e,map_zero,show (algebraMap ℚ v.Completion).comp (Int.castRingHom ℚ) =
    Int.castRingHom v.Completion from Subsingleton.elim _ _] at z
  exact z.symm

def Quadratics : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (q : QuadraticForm ℚ V),
    ((∀ v : Place, Isotropic (q.baseChange v.Completion)) → Isotropic q) ∧
    (¬q.Nondegenerate → ∃ x : V, x ≠ 0 ∧ q x = 0 ∧ ∀ y, q.polarBilin x y = 0)

lemma quadratic : Quadratics := by
  intro V _ _ _ q
  have degenerate : ¬q.Nondegenerate → ∃ x : V, x ≠ 0 ∧ q x = 0 ∧ ∀ y, q.polarBilin x y = 0 := by
    intro h
    have d : q.radical ≠ ⊥ := fun e => h (QuadraticMap.nondegenerate_iff_radical_eq_bot.mpr e)
    obtain ⟨x,hx,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot d
    have e := QuadraticMap.mem_radical_iff'.mp hx
    refine ⟨x,ne,e.1,fun y => ?_⟩
    simp [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar,e.1,e.2]
  refine ⟨fun h => ?_,degenerate⟩
  by_cases nd : q.Nondegenerate
  · exact (HasseMinkowski.isotropic_iff nd).mpr h
  obtain ⟨x,nx,hx,_⟩ := degenerate nd
  exact ⟨x,nx,hx⟩

theorem certificate :
    f.IsHomogeneous 3 ∧ f.totalDegree = 3 ∧
    (∀ (K : Type) [Field K] (x y z : K),
      eval₂Hom (Int.castRingHom K) ![x,y,z] f = 3*x^3+4*y^3+5*z^3) ∧
    (∀ v : Place, ∃ x y z : v.Completion, (x,y,z) ≠ (0,0,0) ∧ 3*x^3+4*y^3+5*z^3 = 0) ∧
    (∀ x y z : ℚ, 3*x^3+4*y^3+5*z^3 = 0 → (x,y,z) = (0,0,0)) ∧
    Quadratics ∧ MapsToPlaces :=
  ⟨homogeneous,degree,fun _ _ => value,Arche.Lessons.Places.Selmer.selmer,
    Arche.Lessons.Astra.NtPlacesNumbers1.Primitive.trivial,quadratic,forward⟩

end
end Arche.Lessons.Astra.NtPlacesNumbers1.Witness
