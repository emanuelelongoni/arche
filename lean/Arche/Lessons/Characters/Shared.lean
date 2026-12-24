import Mathlib

/-!
The characters of a finite group as class functions: class sums, `χ(x⁻¹) = conj χ(x)`, and the expansion
of a class function in irreducible characters that are as many as the conjugacy classes.
-/

noncomputable section
namespace Arche.Lessons.Characters.Shared
open Representation Finset Module
open scoped Classical

variable {G V : Type*} [Group G] [Fintype G] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) [IsIrreducible ρ]

/-- The elements of a conjugacy class. -/
def cl (C : ConjClasses G) := univ.filter fun g => ConjClasses.mk g = C
/-- A representative of a conjugacy class. -/
def rep (C : ConjClasses G) : G := (ConjClasses.mk_surjective C).choose
omit [Fintype G] in
lemma rep_eq (C : ConjClasses G) : ConjClasses.mk (rep C) = C :=
  (ConjClasses.mk_surjective C).choose_spec
omit [Fintype G] in
lemma conjMk (h x : G) : ConjClasses.mk (h*x*h⁻¹) = ConjClasses.mk x :=
  (ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨h,rfl⟩)).symm

omit [Fintype G] [FiniteDimensional ℂ V] [IsIrreducible ρ] in
lemma same (x y : G) (h : ConjClasses.mk x = ConjClasses.mk y) :
    ρ.character x = ρ.character y := by
  obtain ⟨g,rfl⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp h)
  exact (ρ.char_conj x g).symm

/-- The action of a class sum. -/
def z (C : ConjClasses G) := ∑ x ∈ cl C, ρ x
omit [Fintype G] in
lemma deg_ne : ρ.character 1 ≠ 0 := by
  have : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) ρ.asModule
  rw [char_one]
  exact_mod_cast finrank_pos.ne'

open scoped ComplexConjugate
open scoped ComplexOrder
omit [IsIrreducible ρ] in
open Matrix in
/-- `χ(x⁻¹)` is the complex conjugate of `χ(x)`. -/
lemma conjugate (x : G) : conj (ρ.character x) = ρ.character x⁻¹ := by
  let b := Module.finBasis ℂ V
  let A := (LinearMap.toMatrixAlgEquiv b).toMonoidHom.comp ρ
  let P := ∑ g : G, (A g)ᴴ * A g
  have unit : IsUnit P := by
    apply PosDef.isUnit
    apply posDef_sum Finset.univ_nonempty
    intro g _
    exact PosDef.conjTranspose_mul_self _ (mulVec_injective_iff_isUnit.mpr (Group.isUnit g |>.map A))
  have inv : (A x)ᴴ * P * A x = P := by
    unfold P
    rw [Finset.mul_sum, Finset.sum_mul]
    simpa [mul_assoc] using Equiv.sum_comp (Equiv.mulRight x) (fun g => (A g)ᴴ * A g)
  have commute : (A x)ᴴ * P = P * A x⁻¹ := by
    conv_rhs => rw [← inv]
    simp only [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
  unfold character
  rw [LinearMap.trace_eq_matrix_trace ℂ b, LinearMap.trace_eq_matrix_trace ℂ b]
  change conj (A x).trace = (A x⁻¹).trace
  change star (A x).trace = _
  rw [← trace_conjTranspose]
  obtain ⟨u,hu⟩ := unit
  rw [← hu] at commute
  calc
    _ = ((A x)ᴴ * u.val * (u⁻¹).val).trace := by simp [mul_assoc]
    _ = _ := by rw [commute, trace_mul_comm]; simp [← mul_assoc]

variable {W : (ConjClasses G) → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
  [∀ i, FiniteDimensional ℂ (W i)] (R : ∀ i, Representation ℂ G (W i))
  [∀ i, IsIrreducible (R i)]
  (sep : ∀ i j, Nonempty (Representation.Equiv (R i) (R j)) → i = j)

lemma size_ne : (Nat.card G : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'

/-- The coefficient of a class function at the `i`-th irreducible character. -/
def coeff (f : G → ℂ) (i : (ConjClasses G)) :=
  (Nat.card G : ℂ)⁻¹ * ∑ x, f x * (R i).character x⁻¹

omit [∀ i, FiniteDimensional ℂ (W i)] in
include sep in
/-- The coefficients of a combination of irreducible characters, by orthogonality. -/
lemma recover (a : (ConjClasses G) → ℂ) (i : (ConjClasses G)) :
    coeff R (fun x => ∑ j, a j * (R j).character x) i = a i := by
  let := invertibleOfNonzero (size_ne (G := G))
  unfold coeff
  simp_rw [sum_mul, mul_assoc]
  rw [sum_comm, mul_sum]
  simp_rw [← mul_sum _ _ (a _), mul_left_comm (Nat.card G : ℂ)⁻¹ (a _), char_orthonormal]
  have eq (j : (ConjClasses G)) : Nonempty (Representation.Equiv (R i) (R j)) ↔ i = j :=
    ⟨sep i j, by rintro rfl; exact ⟨.refl _⟩⟩
  simp [eq]

omit [∀ i, FiniteDimensional ℂ (W i)] in
include sep in
/-- A class function is the combination of the irreducible characters with its coefficients. -/
lemma expand (f : G → ℂ) (hf : ∀ x y, ConjClasses.mk x = ConjClasses.mk y → f x = f y)
    (g : G) : f g = ∑ i, coeff R f i * (R i).character g := by
  let L : ((ConjClasses G) → ℂ) →ₗ[ℂ] ((ConjClasses G) → ℂ) :=
    { toFun := fun a C => ∑ i, a i * (R i).character (rep C)
      map_add' := by intros; ext; simp [add_mul,sum_add_distrib]
      map_smul' := by intros; ext; simp [mul_sum,mul_assoc] }
  have val (a : (ConjClasses G) → ℂ) (x : G) :
      L a (ConjClasses.mk x) = ∑ i, a i * (R i).character x :=
    sum_congr rfl fun i _ => congrArg (a i * ·) (same (R i) _ _ (rep_eq _))
  have inj : Function.Injective L := by
    intro a b h
    funext i
    rw [← recover R sep a i, ← recover R sep b i]
    simp_rw [← val,h]
  obtain ⟨a,ha⟩ := LinearMap.surjective_of_injective inj (fun C => f (rep C))
  have e (x : G) : f x = ∑ i, a i * (R i).character x := by
    rw [← val,ha]
    exact hf _ _ (rep_eq _).symm
  have ea : f = _ := funext e
  rw [ea]
  simp_rw [recover R sep]
end Arche.Lessons.Characters.Shared
